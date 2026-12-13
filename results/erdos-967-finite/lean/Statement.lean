/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0

Adapted from FormalConjectures/ErdosProblems/967.lean at
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
The two finite statements are recorded as propositions, with no proof assumptions.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace Erdos967Targets

noncomputable def summand (t : ℝ) (n : ℕ) : ℂ := 1 / (n : ℂ) ^ (1 + t * Complex.I : ℂ)

def finite : Prop :=
  ∀ A : Finset ℕ, (∀ n ∈ A, 1 < n) → ∀ t : ℝ, 1 + (∑ n ∈ A, summand t n) ≠ 0

def two_three_five : Prop :=
  ∀ t : ℝ, 1 + (∑ n ∈ ({2, 3, 5} : Finset ℕ), summand t n) ≠ 0

end Erdos967Targets
