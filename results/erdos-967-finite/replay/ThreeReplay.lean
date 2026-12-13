import ThreePrimes967
import Statement
import Erdos967Replay.Block023

/- OpenAI's original theorem, reconstructed by Lean's kernel from
   Andrew Sutherland's pinned Schanuel solution export. -/
#check OAI.NumberTheory.Transcendence.schanuel
#print axioms OAI.NumberTheory.Transcendence.schanuel

theorem ErdosIngham967.two_three_five (t : ℝ) :
    1 + (∑ n ∈ ({2,3,5} : Finset ℕ), 1 / (n : ℂ) ^ (1 + t * Complex.I : ℂ)) ≠ 0 :=
  Rank967.three_primes (OAI.NumberTheory.Transcendence.schanuel 6) t

#print axioms ErdosIngham967.two_three_five

example : Erdos967Targets.two_three_five := ErdosIngham967.two_three_five
