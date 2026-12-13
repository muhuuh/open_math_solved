"""Replay both finite Erdős 967 proofs with the original Schanuel proof.

Run from the pinned Mathlib checkout, via lake env. See ../VERIFY.md.
This script requires a fresh work directory. All generated files stay there.
"""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SOURCES = HERE.parent / "lean"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
EXPORT = "b79c97f7d5e9717965b87f8d491e9661642ddad8f9949be8b7815ecffeb54556"
PARSER = "9a55bc77531f88c5a4f69459dc53fcac26a79fc97203e1d37edf94f9c3c5d37b"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def write(file, code):
    file.write_text(code, encoding="utf-8", newline="\n")

def reader(work, parser):
    # The only addition to Lean FRO's parser is read-only access to the name index.
    src = parser.read_text(encoding="utf-8").rstrip()
    require(hashlib.sha256(src.encode()).hexdigest() == PARSER, "Wrong LeanExport parser")
    src = src.removesuffix("end LeanExport") + """/-- Added for the Erdős 967 import. Resolve exact names before selecting the
    declarations that are absent from the pinned Mathlib. -/
public def readNameIndex (stream : IO.FS.Stream) : IO (Std.HashMap Nat Lean.Name) := do
  let (_, state) ← Parse.M.run Parse.parseItems stream
  return state.nameMap

end LeanExport
"""
    dest = work / "replay"
    (dest / "LeanExport").mkdir(parents=True)
    write(dest / "LeanExport" / "Parse.lean", src)
    for name in ("Main.lean", "lean-toolchain", "lakefile.toml"):
        shutil.copyfile(HERE / name, dest / name)
    return dest

def prepare(work, sources=SOURCES):
    # Keep one set of proof bodies in the repository. OpenAI's pinned Mathlib
    # uses AddMonoidAlgebra.coeff for multivariate polynomials.
    dest = work / "modular"
    (dest / "Erdos967Replay").mkdir(parents=True)
    imports = []
    for name in ("Proof", "ThreePrimes967", "Statement"):
        path = sources / (name + ".lean")
        lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
        end = max(i + 1 for i, line in enumerate(lines) if line.startswith("import "))
        for line in lines[:end]:
            if line.startswith("import ") and line not in imports:
                imports.append(line)
        header = "module\n" + re.sub("^import ", "public import ", "".join(lines[:end]), flags=re.M)
        body = "".join(lines[end:])
        if name == "Proof":
            edits = [
                ("(MvPolynomial.coeff (u a))", "(fun p : MvPolynomial σ S => p.coeff (u a))"),
                ("MvPolynomial.coeff_monomial, if_true] using hc",
                 "MvPolynomial.coeff_monomial, Finsupp.zero_apply, if_true] using hc"),
            ]
            for old, new in edits:
                require(body.count(old) == 1, "Review Mathlib compatibility edit")
                body = body.replace(old, new)
        write(dest / path.name, header + "\n@[expose] public section\n" + body)
    write(dest / "Base967.lean", "module\n" + "".join("public " + s for s in imports))
    return dest

def adapters(dest, group, sources=SOURCES):
    require(re.fullmatch(r"Erdos967Replay\.Block[0-9]+", group), "Unexpected module name")
    for n, target in (("Finite", "finite"), ("Three", "two_three_five")):
        code = (sources / (n + "FromOpenAI.lean")).read_text(encoding="utf-8")
        old = "import OAI.NumberTheory.Transcendence.Schanuel"
        require(code.count(old) == 1, "Missing source import")
        code = code.replace(old, "import Statement\nimport " + group)
        code = re.sub(r"/- Integration target.*?-/", """/- OpenAI's original theorem, reconstructed by Lean's kernel from
   Andrew Sutherland's pinned Schanuel solution export. -/
#check OAI.NumberTheory.Transcendence.schanuel
#print axioms OAI.NumberTheory.Transcendence.schanuel""", code, flags=re.S)
        code += f"\nexample : Erdos967Targets.{target} := ErdosIngham967.{target}\n"
        write(dest / (n + "Replay.lean"), code)

def check_report(output, name):
    hits = re.findall(r"^'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", output, re.M)
    require(len(hits) == 1 and {s.strip() for s in hits[0].split(",")} == AXIOMS,
            "Unexpected axioms for " + name)

def main():
    import zstandard
    require(len(sys.argv) == 4, "Expected WORKDIR SOLUTION.ndjson.zst Parse.lean")
    require(__debug__ and not os.getenv("PYTHONOPTIMIZE"), "Keep Python assertions enabled")
    work, archive, parser = (Path(arg).resolve() for arg in sys.argv[1:])
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() == MATHLIB,
            "Run in the specified Mathlib checkout")
    require(subprocess.check_output(["lean", "--githash"], text=True).strip() == LEAN, "Wrong Lean")
    work.mkdir(parents=True, exist_ok=False)
    export = work / "Schanuel.solution.ndjson"
    with archive.open("rb") as src, export.open("wb") as out:
        zstandard.ZstdDecompressor().copy_stream(src, out)
    require(sha(export) == EXPORT, "Wrong solution export")
    repo = reader(work, parser)
    dest = prepare(work)
    build_env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        build_env.pop(key, None)
    subprocess.run(["lake", "build", "replay967"], cwd=repo, env=build_env, check=True)
    exe = repo / ".lake/build/bin" / ("replay967.exe" if os.name == "nt" else "replay967")
    os.environ["LEAN_PATH"] = str(dest) + os.pathsep + os.environ["LEAN_PATH"]

    def compile_file(name):
        log = dest / (name + ".log")
        cmd = ["lean", "-j", "1", "-R", dest, "-o", dest / (name + ".olean"), dest / (name + ".lean")]
        result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log.write_bytes(result.stdout)
        output = result.stdout.decode("utf-8")
        print(output, flush=True)
        result.check_returncode()
        require("sorryAx" not in output and "declaration uses 'sorry'" not in output, "Incomplete proof")
        return output

    compile_file("Base967")
    check_report(compile_file("Proof"), "Arith967.all_sums")
    check_report(compile_file("ThreePrimes967"), "Rank967.three_primes")
    compile_file("Statement")

    def run_script(name):
        shutil.copyfile(HERE / name, work / name)
        subprocess.run([sys.executable, "-B", work / name], check=True)

    run_script("index967.py")
    subprocess.run([exe, "names", work / "names.ndjson", work / "known.txt"], check=True)
    run_script("pack967.py")
    parts = work / "parts"
    last = "Base967"
    for line in (parts / "groups.tsv").read_text(encoding="utf-8").splitlines():
        base, group, part, count, _, _, digest = line.split("\t")
        require(base == last and sha(parts / part) == digest, "Broken replay chain")
        out = dest / (group.replace(".", "/") + ".olean")
        print("Checking", group, count, "declarations", flush=True)
        subprocess.run([exe, "replay", base, group, parts / part, out], check=True)
        last = group
    adapters(dest, last)
    for file, target in (("FiniteReplay", "finite"), ("ThreeReplay", "two_three_five")):
        output = compile_file(file)
        check_report(output, "OAI.NumberTheory.Transcendence.schanuel")
        check_report(output, "ErdosIngham967." + target)
    print("Both Erdős 967 applications passed.")

if __name__ == "__main__":
    main()
