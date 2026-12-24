import Final
open LineAngles
-- values of T: 4 axes, 13 lines -> 3 + 3 + 3 + 6; 3 axes, 7 lines -> 1 + 1 + 3
example : T 4 13 = 15 := by decide
example : T 3 7 = 5 := by decide
example : T 5 5 = 0 := by decide
-- two lines in the plane: the bound is a right angle
example : maxAngleSum 2 2 = Real.pi / 2 := by
  have h : T 2 2 = 0 := by decide
  simp [maxAngleSum, h]
-- a readable use: five vectors with nonnegative coordinates in dimension 3
example (e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (v : Fin 5 → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i, ‖v i‖ = 1) (h : ∀ i a, 0 ≤ inner ℝ (e a) (v i)) :
    ∑ i, ∑ j ∈ Finset.Ioi i, Real.arccos |inner ℝ (v i) (v j)| ≤ Real.pi / 2 * 8 := by
  have h1 := Proofs.nonnegativeCoordinates 3 5 e v hv h
  have h2 : T 3 5 = 2 := by decide
  have h3 : (Nat.choose 5 2 : ℝ) = 10 := by norm_num [Nat.choose]
  unfold angleSum maxAngleSum at h1
  rw [h2, h3] at h1
  norm_num at h1 ⊢
  linarith
#check @Proofs.theorem5
#check @Proofs.orthogonalParts
