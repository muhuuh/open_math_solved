import ThreePrimes967
import OAI.NumberTheory.Transcendence.Schanuel

/- Integration target for OpenAI math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
   The verified local deduction is Rank967.three_primes in ThreePrimes967.lean.
   Only the instance with six inputs is used here. -/

theorem ErdosIngham967.two_three_five (t : ℝ) :
    1 + (∑ n ∈ ({2,3,5} : Finset ℕ), 1 / (n : ℂ) ^ (1 + t * Complex.I : ℂ)) ≠ 0 :=
  Rank967.three_primes (OAI.NumberTheory.Transcendence.schanuel 6) t

#print axioms ErdosIngham967.two_three_five
