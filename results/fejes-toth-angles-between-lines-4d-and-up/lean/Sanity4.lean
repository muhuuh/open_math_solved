import Theorem4
open LineAngles
-- the numbers: 7 + 8 + 9 copies of three axes and 3 further lines are 27 lines, T = 3 * 36
example : T 3 27 = 108 := by decide
-- the hypotheses can be satisfied: multiplicities 7, 8, 9 and three further lines in any position
example (e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (t : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (ht : ∀ i, ‖t i‖ = 1) (σ : Fin 27 ≃ (Σ a : Fin 3, Fin (![7, 8, 9] a)) ⊕ Fin 3) :
    angleSum (fun i => Sum.elim (fun x : Σ a : Fin 3, Fin (![7, 8, 9] a) => e x.1) t (σ i)) ≤ Real.pi / 2 * 243 := by
  have h := Proofs.multipleAxesAndFurtherLines 3 27 3 e ![7, 8, 9] t _ σ ht (fun _ => rfl)
    (Or.inr (by intro a; fin_cases a <;> simp))
  have h2 : T 3 27 = 108 := by decide
  have h3 : (Nat.choose 27 2 : ℝ) = 351 := by norm_num [Nat.choose]
  unfold maxAngleSum at h
  rw [h2, h3] at h
  norm_num at h ⊢
  linarith
example : Nonempty (Fin 27 ≃ (Σ a : Fin 3, Fin (![7, 8, 9] a)) ⊕ Fin 3) :=
  ⟨Fintype.equivOfCardEq (by simp [Fin.sum_univ_three])⟩
-- the axes themselves satisfy the bound, with equality for `N = d`
example : maxAngleSum 2 2 = Real.pi / 2 := by
  have h : T 2 2 = 0 := by decide
  simp [maxAngleSum, h]
#check @Proofs.addBases
#check @Proofs.basesOfPartsAndFurtherLines
#check @Proofs.planesLinesAndFurtherLines
