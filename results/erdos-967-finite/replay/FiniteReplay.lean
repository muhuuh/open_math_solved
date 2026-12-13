import Proof
import Statement
import Erdos967Replay.Block023

/- OpenAI's original theorem, reconstructed by Lean's kernel from
   Andrew Sutherland's pinned Schanuel solution export. -/
#check OAI.NumberTheory.Transcendence.schanuel
#print axioms OAI.NumberTheory.Transcendence.schanuel

theorem ErdosIngham967.finite (A : Finset ℕ) (hA : ∀ n ∈ A, 1 < n) (t : ℝ) :
    1 + (∑ n ∈ A, 1 / (n : ℂ) ^ (1 + t * Complex.I : ℂ)) ≠ 0 :=
  Arith967.all_sums OAI.NumberTheory.Transcendence.schanuel A hA t

#print axioms ErdosIngham967.finite

example : Erdos967Targets.finite := ErdosIngham967.finite
