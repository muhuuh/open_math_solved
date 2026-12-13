import LeanExport.Parse
import Lean.Replay
import Lean.Environment

/- This tool reads the real proof terms from the MIT solution export and passes
   the declarations to the stock Lean 4.34.1 kernel. Only pinned Mathlib and
   earlier kernel-checked groups are imported. No extra axioms are permitted. -/
open Lean

def loaded (m : Name) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules #[{module := m}] {} (trustLevel := 0)

def indexNames (src out : System.FilePath) : IO Unit := do
  let env ← loaded `Base967
  let names ← IO.FS.withFile src .read fun h => LeanExport.readNameIndex (.ofHandle h)
  IO.FS.withFile out .write fun f => do
    let mut buf := ""
    for (i,n) in names do
      if env.contains n then
        buf := buf ++ toString i ++ "\n"
        if buf.utf8ByteSize ≥ 65536 then
          f.putStr buf
          buf := ""
    f.putStr buf
  IO.println s!"Looked up {names.size} names against Base967."

def restore (base dest : Name) (src out : System.FilePath) : IO Unit := do
  let env := (← loaded base).setMainModule dest
  let target := `OAI.NumberTheory.Transcendence.schanuel
  let data ← IO.FS.withFile src .read fun h => LeanExport.parseStream (.ofHandle h)
  let cs := data.constMap
  if cs.isEmpty then throw <| IO.userError "empty input"
  for (n,c) in cs do
    if n != c.name || env.contains n || c.isUnsafe || c.isPartial then
      throw <| IO.userError s!"unexpected declaration {n}"
    match c with
    | .axiomInfo _ | .quotInfo _ => throw <| IO.userError s!"new axiom or quotient {n}"
    | _ => pure ()
  IO.println s!"Checking {cs.size} declarations of {dest} with Lean's kernel"
  let k ← env.toKernelEnv.replay cs
  for (n,_) in cs do
    unless (k.find? n).isSome do throw <| IO.userError s!"missing declaration {n}"
  if cs.contains target then
    let some (.thmInfo _) := k.find? target | throw <| IO.userError "missing Schanuel theorem"
    IO.println s!"Checked theorem {target}"
  let verified := Lean.Environment.ofKernelEnv k
  Lean.writeModule verified out
  IO.println s!"Wrote {out}"

def main (args : List String) : IO Unit := do
  match args with
  | ["names", src, out] => indexNames src out
  | ["replay", base, dest, src, out] => restore base.toName dest.toName src out
  | _ => throw <| IO.userError "expected names INPUT OUTPUT or replay BASE MODULE INPUT OUTPUT"
