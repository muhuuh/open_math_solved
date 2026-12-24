"""Build the Lean proofs and check what they prove. Run in this folder after `lake exe cache get`:  python verify.py

1. `Final.lean` starts with the text of `Statement.lean`.
2. `lake build` compiles all five files.
3. Every theorem has exactly the type of the statement with its name.
4. Every theorem uses only the axioms propext, Classical.choice and Quot.sound.
5. `leanchecker` checks every declaration of the compiled files again in the kernel.
"""
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = {
    "Final": {"boundIsAttained": "BoundIsAttained", "coordinatePlanes": "CoordinatePlanes", "productCone": "ProductCone",
              "theorem5": "Theorem5", "nonnegativeCoordinates": "NonnegativeCoordinates", "orthogonalParts": "OrthogonalParts",
              "oneCommonPart": "OneCommonPart", "planesAndOneLine": "PlanesAndOneLine", "blocksTheorem": "Blocks",
              "aroundAnAxis": "AroundAnAxis"},
    "Theorem4": {"addBases": "AddBases", "basesAndFewLines": "BasesAndFewLines",
                 "basesOfPartsAndFurtherLines": "BasesOfPartsAndFurtherLines",
                 "multipleAxesAndFurtherLines": "MultipleAxesAndFurtherLines",
                 "planesLinesAndFurtherLines": "PlanesLinesAndFurtherLines"},
}


def run(*args, text=None):
    p = subprocess.run(args, cwd=HERE, input=text and text.encode("utf-8"), stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = p.stdout.decode("utf-8", errors="replace")
    if p.returncode:
        raise SystemExit(f"{' '.join(args)} failed\n{out[-5000:]}")
    return out


def main():
    read = lambda name: (HERE / name).read_text(encoding="utf-8")
    if not read("Final.lean").startswith(read("Statement.lean").rstrip()):
        raise SystemExit("Final.lean does not start with the text of Statement.lean")
    print(run("lake", "env", "lean", "--version").strip())
    run("lake", "build")
    print("Compiled all files.")
    for module, theorems in THEOREMS.items():
        guard = f"import {module}\n" + "".join(
            f"example : LineAngles.{statement} := LineAngles.Proofs.{name}\n#print axioms LineAngles.Proofs.{name}\n"
            for name, statement in theorems.items())
        out = run("lake", "env", "lean", "--stdin", text=guard)
        for name, statement in theorems.items():
            found = re.findall(re.escape(f"'LineAngles.Proofs.{name}'") + r" depends on axioms:\s*\[([^\]]*)\]", out)
            if len(found) != 1 or not {a.strip() for a in found[0].split(",")} <= AXIOMS:
                raise SystemExit(f"Unexpected axioms of {name}\n{out[-3000:]}")
            print(f"{module}: {name} proves {statement}, standard axioms only")
    run("lake", "env", "leanchecker", *THEOREMS)
    print("Replayed", " and ".join(THEOREMS), "in the kernel.")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
