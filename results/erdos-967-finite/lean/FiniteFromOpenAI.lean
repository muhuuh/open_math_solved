import Proof
import OAI.NumberTheory.Transcendence.Schanuel

/- Integration target for OpenAI math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
   The verified local deduction is Arith967.all_sums in Proof.lean.
   See VERIFY.md for the two different Lean environments. -/

theorem ErdosIngham967.finite (A : Finset ℕ) (hA : ∀ n ∈ A, 1 < n) (t : ℝ) :
    1 + (∑ n ∈ A, 1 / (n : ℂ) ^ (1 + t * Complex.I : ℂ)) ≠ 0 :=
  Arith967.all_sums OAI.NumberTheory.Transcendence.schanuel A hA t

#print axioms ErdosIngham967.finite
