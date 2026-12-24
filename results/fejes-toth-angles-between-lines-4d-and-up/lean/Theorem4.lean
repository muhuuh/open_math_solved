import Mathlib

/-!
# Sums of angles between lines through the origin: repeated orthonormal bases with further lines

L. Fejes Toth asked for the largest possible sum of the angles between `N` lines through the origin of `ℝ^d`.  The
conjectured answer: take the `d` axes of an orthonormal basis and repeat them as evenly as possible.  This file states
that the conjectured bound holds for lists that consist of many orthonormal bases and a few further lines.

A line is given by a unit vector `v`; the vectors `v` and `-v` give the same line.  Lines may be repeated.
The angle between the lines of `x` and `y` is `arccos |⟪x, y⟫|`, a number between `0` and `π/2`.

This part contains only definitions and statements.  Every statement is a `Prop` with a name; the proofs are the theorems
`LineAngles.Proofs.…` at the end of `Theorem4.lean`.
-/

namespace LineAngles

/-- The sum of the angles over all pairs `i < j` of the list `v 0, …, v (N-1)`. -/
noncomputable def angleSum {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, Real.arccos |inner ℝ (v i) (v j)|

/-- `d * k * (k-1) / 2 + r * k` with `k = N / d` (rounded down) and `r = N % d`.  This is the number of pairs of equal
lines if `N` lines are spread as evenly as possible over `d` different lines. -/
def T (d N : ℕ) : ℕ := d * (N / d).choose 2 + (N % d) * (N / d)

/-- The conjectured maximum: a right angle for every pair of different axes. -/
noncomputable def maxAngleSum (d N : ℕ) : ℝ := Real.pi / 2 * ((N.choose 2 : ℝ) - (T d N : ℝ))

/-- The unit vectors `x` and `y` give the same line. -/
def SameLine {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : Prop := x = y ∨ x = -y



/-- **Orthonormal bases can be added.**  If a list `w` of `M` lines satisfies the bound, then it still satisfies the
bound after `q` orthonormal bases `b 0, …, b (q-1)` of `ℝ^d` were added.  The bases are arbitrary and may differ.
`σ` says in which order the lines stand in the list `v`. -/
def AddBases : Prop :=
  ∀ (d M q : ℕ) (w : Fin M → EuclideanSpace ℝ (Fin d))
    (b : Fin q → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin (M + d * q) → EuclideanSpace ℝ (Fin d)) (σ : Fin (M + d * q) ≃ Fin M ⊕ (Fin q × Fin d)),
    (∀ i, ‖w i‖ = 1) → (∀ i, v i = Sum.elim w (fun x => b x.1 x.2) (σ i)) →
    angleSum w ≤ maxAngleSum d M → angleSum v ≤ maxAngleSum d (M + d * q)

/-- **Corollary: orthonormal bases and at most `d` arbitrary lines.**  The bound holds for every list that consists of `q`
arbitrary orthonormal bases of `ℝ^d` and `m ≤ d` arbitrary lines `t 0, …, t (m-1)`. -/
def BasesAndFewLines : Prop :=
  ∀ (d m q : ℕ) (t : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin q → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin (m + d * q) → EuclideanSpace ℝ (Fin d)) (σ : Fin (m + d * q) ≃ Fin m ⊕ (Fin q × Fin d)),
    m ≤ d → (∀ i, ‖t i‖ = 1) → (∀ i, v i = Sum.elim t (fun x => b x.1 x.2) (σ i)) →
    angleSum v ≤ maxAngleSum d (m + d * q)

/-- **Theorem 4.**  `ℝ^d` is the orthogonal sum of parts `W s`, `s < r`, of dimensions `n s`.  The list `v` consists, in any
order `σ`, of
* `q s` orthonormal bases `b s k` of `W s`, for every part (arbitrary bases, and `q s = 0` is allowed),
* `m` further unit vectors `t 0, …, t (m-1)` in any position.

If the further lines are all the same line, or if `q s ≥ (7/2) (m-1)` for every part, then the bound holds.
(In `7 * (m - 1)` the number `m - 1` is `0` for `m = 0`.) -/
def BasesOfPartsAndFurtherLines : Prop :=
  ∀ (d N r m : ℕ) (W : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin d))) (n q : Fin r → ℕ)
    (b : ∀ s, Fin (q s) → Fin (n s) → EuclideanSpace ℝ (Fin d)) (t : Fin m → EuclideanSpace ℝ (Fin d))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (σ : Fin N ≃ (Σ s, Fin (q s) × Fin (n s)) ⊕ Fin m),
    (∀ s, Module.finrank ℝ (W s) = n s) → (∀ s s', s ≠ s' → W s ⟂ W s') → (⨆ s, W s = ⊤) →
    (∀ s k, Orthonormal ℝ (b s k)) → (∀ s k a, b s k a ∈ W s) → (∀ i, ‖t i‖ = 1) →
    (∀ i, v i = Sum.elim (fun x : Σ s, Fin (q s) × Fin (n s) => b x.1 x.2.1 x.2.2) t (σ i)) →
    ((∀ i j, SameLine (t i) (t j)) ∨ ∀ s, 7 * (m - 1) ≤ 2 * q s) →
    angleSum v ≤ maxAngleSum d N

/-- **Corollary: one orthonormal basis with multiplicities.**  The list consists of `n a` copies of the axis `e a`, for every
`a < d`, and of `m` further lines in any position.  If the further lines are all the same line, or if `n a ≥ (7/2) (m-1)` for
every `a`, then the bound holds.  The numbers `n a` may be different. -/
def MultipleAxesAndFurtherLines : Prop :=
  ∀ (d N m : ℕ) (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (n : Fin d → ℕ)
    (t : Fin m → EuclideanSpace ℝ (Fin d)) (v : Fin N → EuclideanSpace ℝ (Fin d))
    (σ : Fin N ≃ (Σ a, Fin (n a)) ⊕ Fin m),
    (∀ i, ‖t i‖ = 1) → (∀ i, v i = Sum.elim (fun x : Σ a, Fin (n a) => e x.1) t (σ i)) →
    ((∀ i j, SameLine (t i) (t j)) ∨ ∀ a, 7 * (m - 1) ≤ 2 * n a) →
    angleSum v ≤ maxAngleSum d N

/-- **Corollary: planes and lines.**  `ℝ^d` is the orthogonal sum of `r` planes `E i` and of the `c` lines of the unit
vectors `l j`.  The list consists of `q i` pairs `p i k` of orthogonal lines in `E i` (at any angles to each other), of `n j`
copies of `l j`, and of `m` further lines in any position.  If the further lines are all the same line, or if all `q i` and
all `n j` are at least `(7/2) (m-1)`, then the bound holds. -/
def PlanesLinesAndFurtherLines : Prop :=
  ∀ (d N r c m : ℕ) (E : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin d))) (l : Fin c → EuclideanSpace ℝ (Fin d))
    (q : Fin r → ℕ) (n : Fin c → ℕ) (p : ∀ i, Fin (q i) → Fin 2 → EuclideanSpace ℝ (Fin d))
    (t : Fin m → EuclideanSpace ℝ (Fin d)) (v : Fin N → EuclideanSpace ℝ (Fin d))
    (σ : Fin N ≃ ((Σ i, Fin (q i) × Fin 2) ⊕ (Σ j, Fin (n j))) ⊕ Fin m),
    (∀ i, Module.finrank ℝ (E i) = 2) → (∀ i i', i ≠ i' → E i ⟂ E i') → (∀ i j, l j ∈ (E i)ᗮ) → Orthonormal ℝ l →
    ((⨆ i, E i) ⊔ Submodule.span ℝ (Set.range l) = ⊤) →
    (∀ i k, Orthonormal ℝ (p i k)) → (∀ i k a, p i k a ∈ E i) → (∀ i, ‖t i‖ = 1) →
    (∀ i, v i = Sum.elim (Sum.elim (fun x : Σ i, Fin (q i) × Fin 2 => p x.1 x.2.1 x.2.2)
      (fun x : Σ j, Fin (n j) => l x.1)) t (σ i)) →
    ((∀ i j, SameLine (t i) (t j)) ∨ ((∀ i, 7 * (m - 1) ≤ 2 * q i) ∧ ∀ j, 7 * (m - 1) ≤ 2 * n j)) →
    angleSum v ≤ maxAngleSum d N

end LineAngles

/-! ## Basic -/

namespace LineAngles

/-- One minus the angle between two lines, in units of a right angle. -/
noncomputable def kappa {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 / Real.pi * Real.arcsin |inner ℝ x y|

end LineAngles

/-! ## Count -/

namespace LineAngles
open Finset

lemma sum_all_eq {N : ℕ} (g : Fin N → Fin N → ℝ) (hg : ∀ i j, g i j = g j i) :
    ∑ i, ∑ j, g i j = 2 * (∑ i, ∑ j ∈ Ioi i, g i j) + ∑ i, g i i := by
  have h1 : ∀ i, ∑ j ∈ Ioi i, g i j = ∑ j, if i < j then g i j else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  have h2 : ∑ i, ∑ j, (if j < i then g i j else 0) = ∑ i, ∑ j ∈ Ioi i, g i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg]
  have h3 : ∀ i j, g i j = (if i < j then g i j else 0) + (if j < i then g i j else 0)
      + (if i = j then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  calc ∑ i, ∑ j, g i j = ∑ i, ∑ j, ((if i < j then g i j else 0) + (if j < i then g i j else 0)
      + (if i = j then g i j else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h3 i j
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [h2, ← Finset.sum_congr rfl fun i _ => h1 i]
        simp
        ring

/-- The number of equal pairs, as a sum of squares of the class sizes. -/
lemma sum_eq_sq {N d : ℕ} (f : Fin N → Fin d) :
    ∑ i, ∑ j, (if f i = f j then (1 : ℝ) else 0)
      = ∑ b, ((univ.filter fun i => f i = b).card : ℝ) ^ 2 := by
  have h1 : ∀ i j, (if f i = f j then (1 : ℝ) else 0)
      = ∑ b, (if f i = b then (1 : ℝ) else 0) * (if f j = b then (1 : ℝ) else 0) := by
    intro i j
    simp [eq_comm]
  simp only [h1]
  have h2 : ∀ i, ∑ j, ∑ b, (if f i = b then (1 : ℝ) else 0) * (if f j = b then (1 : ℝ) else 0)
      = ∑ b, ∑ j, (if f i = b then (1 : ℝ) else 0) * (if f j = b then (1 : ℝ) else 0) :=
    fun i => Finset.sum_comm
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul_sum]
  simp [sq]

lemma sum_card {N d : ℕ} (f : Fin N → Fin d) :
    ∑ b, ((univ.filter fun i => f i = b).card : ℝ) = N := by
  have := Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (fun _ _ => by simp)
  rw [← Nat.cast_sum, ← this]
  simp

/-- Counting lemma: `d` labels on `N` objects have at least `T d N` pairs of equal labels. -/
lemma count {N d : ℕ} (f : Fin N → Fin d) :
    (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, (if f i = f j then (1 : ℝ) else 0) := by
  have h1 := sum_all_eq (fun i j => if f i = f j then (1 : ℝ) else 0)
    (fun i j => by simp only [eq_comm])
  rw [sum_eq_sq] at h1
  simp only [if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  have hsq : ∀ n k : ℕ, (2 * (k : ℝ) + 1) * n - k * (k + 1) ≤ (n : ℝ) ^ 2 := by
    intro n k
    have : (0 : ℤ) ≤ ((n : ℤ) - k) * ((n : ℤ) - k - 1) := by
      rcases le_or_gt ((n : ℤ) - k) 0 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg h.le (by omega)
    have h' : (0 : ℝ) ≤ ((n : ℝ) - k) * ((n : ℝ) - k - 1) := by exact_mod_cast this
    nlinarith
  have h2 : ∑ b : Fin d, ((2 * ((N / d : ℕ) : ℝ) + 1) * ((univ.filter fun i => f i = b).card : ℝ)
      - ((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1))
      ≤ ∑ b, ((univ.filter fun i => f i = b).card : ℝ) ^ 2 :=
    Finset.sum_le_sum fun b _ => hsq _ _
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_card] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have hN : (N : ℝ) = d * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod N d).symm
  have hT : (T d N : ℝ) = d * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) - 1) / 2)
      + ((N % d : ℕ) : ℝ) * ((N / d : ℕ) : ℝ) := by
    unfold T
    push_cast [Nat.cast_choose_two]
    ring
  rw [hT]
  generalize ((N / d : ℕ) : ℝ) = k at *
  generalize ((N % d : ℕ) : ℝ) = r at *
  rw [hN] at h1 h2
  nlinarith

end LineAngles

/-! ## Arcsin -/

namespace LineAngles
open Real

/-- `arcsin √(p²+q²) ≤ arcsin p + arcsin q`. -/
lemma arcsin_sqrt_add_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p ^ 2 + q ^ 2 ≤ 1) :
    arcsin √(p ^ 2 + q ^ 2) ≤ arcsin p + arcsin q := by
  have hp1 : p ≤ 1 := by nlinarith
  have hq1 : q ≤ 1 := by nlinarith
  have ha : 0 ≤ arcsin p := arcsin_nonneg.2 hp
  have hb : 0 ≤ arcsin q := arcsin_nonneg.2 hq
  rcases le_or_gt (π / 2) (arcsin p + arcsin q) with h1 | h1
  · exact (arcsin_le_pi_div_two _).trans h1
  · rw [arcsin_le_iff_le_sin' ⟨by linarith [pi_pos], h1⟩]
    have hc : 0 ≤ cos (arcsin p + arcsin q) :=
      cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1.le
    have hs : 0 ≤ sin (arcsin p + arcsin q) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
    rw [Real.sqrt_le_left hs]
    have e1 : sin (arcsin p) = p := sin_arcsin (by linarith) hp1
    have e2 : sin (arcsin q) = q := sin_arcsin (by linarith) hq1
    have c1 : cos (arcsin p) ^ 2 = 1 - p ^ 2 := by rw [cos_sq', e1]
    have c2 : cos (arcsin q) ^ 2 = 1 - q ^ 2 := by rw [cos_sq', e2]
    rw [sin_add, e1, e2]
    rw [cos_add, e1, e2] at hc
    have key : (p * cos (arcsin q) + cos (arcsin p) * q) ^ 2
        = p ^ 2 + q ^ 2 + 2 * (p * q) * (cos (arcsin p) * cos (arcsin q) - p * q) := by
      have : (p * cos (arcsin q) + cos (arcsin p) * q) ^ 2
        = p ^ 2 * cos (arcsin q) ^ 2 + q ^ 2 * cos (arcsin p) ^ 2
          + 2 * (p * q) * (cos (arcsin p) * cos (arcsin q)) := by ring
      rw [this, c1, c2]; ring
    rw [key]
    have := mul_nonneg (mul_nonneg hp hq) hc
    linarith

/-- Lemma 1 in the form that is needed: the `arcsin` of the coordinates of a unit vector add up to at least `π/2`. -/
lemma arcsin_sqrt_sum_le {ι : Type*} (s : Finset ι) (y : ι → ℝ) (h : ∑ b ∈ s, y b ^ 2 ≤ 1) :
    arcsin √(∑ b ∈ s, y b ^ 2) ≤ ∑ b ∈ s, arcsin |y b| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h ⊢
    rw [Finset.sum_insert ha]
    have h0 : 0 ≤ ∑ b ∈ s, y b ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
    have h1 := ih (by nlinarith [sq_nonneg (y a)])
    have h2 := arcsin_sqrt_add_le (p := |y a|) (q := √(∑ b ∈ s, y b ^ 2)) (abs_nonneg _)
      (Real.sqrt_nonneg _) (by rw [sq_abs, Real.sq_sqrt h0]; exact h)
    rw [sq_abs, Real.sq_sqrt h0] at h2
    linarith

/-- The product inequality: `arcsin (s sin q) ≥ (2/π) q arcsin s`. -/
lemma arcsin_mul_sin_ge {s q : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ π / 2) :
    2 / π * q * arcsin s ≤ arcsin (s * sin q) := by
  have hpi := pi_pos
  rcases hs1.eq_or_lt with rfl | hs1
  · rw [one_mul, arcsin_one, arcsin_sin (by linarith) hq1]
    field_simp
    exact le_refl _
  have hlt : ∀ x, s * sin x < 1 := fun x => by nlinarith [sin_le_one x, neg_one_le_sin x]
  have hgt : ∀ x, -1 < s * sin x := fun x => by nlinarith [sin_le_one x, neg_one_le_sin x]
  have hd : ∀ x, HasDerivAt (fun x => arcsin (s * sin x)) (1 / √(1 - (s * sin x) ^ 2) * (s * cos x)) x := by
    intro x
    exact (hasDerivAt_arcsin (hgt x).ne' (hlt x).ne).comp x ((hasDerivAt_sin x).const_mul s)
  have hconc : ConcaveOn ℝ (Set.Icc 0 (π / 2)) (fun x => arcsin (s * sin x)) := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd x).deriv, (hd y).deriv]
    have hcx : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1]) hx.2.le
    have hcy : 0 ≤ cos y := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hy.1]) hy.2.le
    have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2])
    have hsy : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy.1.le (by linarith [hy.2])
    have hss : sin x ≤ sin y := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) hy.2.le hxy
    have px : 0 < 1 - (s * sin x) ^ 2 := by nlinarith [hlt x, hgt x]
    have py : 0 < 1 - (s * sin y) ^ 2 := by nlinarith [hlt y, hgt y]
    have key : cos y * √(1 - (s * sin x) ^ 2) ≤ cos x * √(1 - (s * sin y) ^ 2) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hcx (Real.sqrt_nonneg _))
      rw [mul_pow (cos y), mul_pow (cos x), Real.sq_sqrt px.le, Real.sq_sqrt py.le, cos_sq', cos_sq']
      have h1 : sin x ^ 2 ≤ sin y ^ 2 := by gcongr
      have h2 : s ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    have sx := Real.sqrt_pos.2 px
    have sy := Real.sqrt_pos.2 py
    rw [one_div, one_div, inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ sy sx]
    nlinarith [mul_le_mul_of_nonneg_left key hs]
  have hc2 := hconc.2
  have h2 := hc2 (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith : (0:ℝ) ≤ π / 2))
    (a := 1 - 2 / π * q) (b := 2 / π * q) (by
      have : 2 / π * q ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hpi]; linarith
      linarith) (by positivity) (by ring)
  have e1 : (1 - 2 / π * q) * 0 + 2 / π * q * (π / 2) = q := by field_simp; ring
  simp only [smul_eq_mul, sin_zero, mul_zero, arcsin_zero, sin_pi_div_two, mul_one, zero_add] at h2 e1
  rw [e1] at h2
  exact h2

/-- `κ`-form of the product inequality. -/
lemma kap_mul_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (2 / π * arcsin |x|) * (2 / π * arcsin |y|) ≤ 2 / π * arcsin |x * y| := by
  have h := arcsin_mul_sin_ge (s := |x|) (q := arcsin |y|) (abs_nonneg _) hx (arcsin_nonneg.2 (abs_nonneg _))
    (arcsin_le_pi_div_two _)
  rw [sin_arcsin (by linarith [abs_nonneg y]) hy, ← abs_mul] at h
  have hpi : 0 < 2 / π := by positivity
  have := mul_le_mul_of_nonneg_left h hpi.le
  linarith

/-- A unit vector of the plane as `±(cos (tπ/2), sin (tπ/2))` with `t ∈ [-1,1]`. -/
lemma exists_pos {p q : ℝ} (h : p ^ 2 + q ^ 2 = 1) :
    ∃ t ε : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ |ε| = 1 ∧ p = ε * cos (t * (π / 2)) ∧ q = ε * sin (t * (π / 2)) := by
  have hpi := pi_pos
  have key : ∀ p q : ℝ, 0 ≤ p → p ^ 2 + q ^ 2 = 1 →
      ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ p = cos (t * (π / 2)) ∧ q = sin (t * (π / 2)) := by
    intro p q hp h
    have e : 2 / π * arcsin q * (π / 2) = arcsin q := by field_simp
    have h1 := arcsin_le_pi_div_two q
    have h2 := neg_pi_div_two_le_arcsin q
    refine ⟨2 / π * arcsin q, ?_, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hpi]; linarith
    · rw [div_mul_eq_mul_div, div_le_one hpi]; linarith
    · rw [e, cos_arcsin, show 1 - q ^ 2 = p ^ 2 by linarith, Real.sqrt_sq hp]
    · rw [e, sin_arcsin (by nlinarith) (by nlinarith)]
  rcases le_total 0 p with hp | hp
  · obtain ⟨t, h1, h2, h3, h4⟩ := key p q hp h
    exact ⟨t, 1, h1, h2, by simp, by simpa using h3, by simpa using h4⟩
  · obtain ⟨t, h1, h2, h3, h4⟩ := key (-p) (-q) (by linarith) (by linarith [neg_sq p, neg_sq q])
    exact ⟨t, -1, h1, h2, by simp, by linarith, by linarith⟩

/-- The angle formula in the plane, in units of a right angle. -/
lemma arcsin_abs_cos {r : ℝ} (h1 : -2 ≤ r) (h2 : r ≤ 2) :
    2 / π * arcsin |cos (r * (π / 2))| = |1 - abs r| := by
  have hpi := pi_pos
  have e : |cos (r * (π / 2))| = |cos (|r| * (π / 2))| := by
    rcases abs_cases r with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    rw [neg_mul, cos_neg]
  rw [e]
  have h0 : 0 ≤ |r| := abs_nonneg r
  have h3 : |r| ≤ 2 := abs_le.2 ⟨h1, h2⟩
  generalize |r| = r at *
  rcases le_total r 1 with h | h
  · have hc : 0 ≤ cos (r * (π / 2)) :=
      cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    rw [abs_of_nonneg hc, ← sin_pi_div_two_sub, arcsin_sin (by nlinarith) (by nlinarith),
      abs_of_nonneg (by linarith)]
    field_simp
  · have hc : cos (r * (π / 2)) ≤ 0 :=
      cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    rw [abs_of_nonpos hc, ← sin_sub_pi_div_two, arcsin_sin (by nlinarith) (by nlinarith),
      abs_of_nonpos (by linarith)]
    field_simp
    ring

end LineAngles

/-! ## Kap -/

namespace LineAngles
open Finset Real

variable {d N : ℕ}

/-- `kappa` between the axis `b` and the line `y`. -/
noncomputable def kap (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) (b : Fin d) : ℝ := 2 / π * arcsin |inner ℝ (e b) y|

lemma kap_nonneg (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) (b : Fin d) : 0 ≤ kap e y b :=
  mul_nonneg (by positivity) (arcsin_nonneg.2 (abs_nonneg _))

lemma kappa_nonneg (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ kappa x y :=
  mul_nonneg (by positivity) (arcsin_nonneg.2 (abs_nonneg _))

lemma inner_eq_sum (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : inner ℝ x y = ∑ b, inner ℝ (e b) x * inner ℝ (e b) y := by
  rw [← e.sum_inner_mul_inner x y]
  exact Finset.sum_congr rfl fun b _ => by rw [real_inner_comm]

lemma sum_sq_eq_one (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ = 1) : ∑ b, (inner ℝ (e b) y) ^ 2 = 1 := by
  have h := inner_eq_sum e y y
  rw [real_inner_self_eq_norm_sq, hy, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun b _ => sq _

/-- Lemma 1: the numbers `kap e y b` add up to at least one. -/
lemma one_le_sum_kap (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ = 1) : 1 ≤ ∑ b, kap e y b := by
  have h := arcsin_sqrt_sum_le univ (fun b => inner ℝ (e b) y) (sum_sq_eq_one e hy).le
  simp only [sum_sq_eq_one e hy, Real.sqrt_one, arcsin_one] at h
  unfold kap
  rw [← Finset.mul_sum]
  have hpi := pi_pos
  calc (1 : ℝ) = 2 / π * (π / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

lemma abs_coord_le (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ = 1) (b : Fin d) : |inner ℝ (e b) y| ≤ 1 := by
  have := abs_real_inner_le_norm (e b) y
  rwa [e.norm_eq_one, hy, one_mul] at this

end LineAngles

/-! ## Angles -/

namespace LineAngles
open Finset Real

lemma arccos_eq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    arccos |inner ℝ x y| = π / 2 * (1 - kappa x y) := by
  have hpi := pi_pos
  unfold kappa
  rw [arccos_eq_pi_div_two_sub_arcsin]
  field_simp

/-- The number of pairs. -/
lemma sum_pairs_one (N : ℕ) : ∑ i : Fin N, ∑ _j ∈ Ioi i, (1 : ℝ) = (N.choose 2 : ℝ) := by
  have h := sum_all_eq (N := N) (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
  rw [Nat.cast_choose_two]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h ⊢
  linarith

lemma angleSum_eq {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    angleSum v = π / 2 * ((N.choose 2 : ℝ) - ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j)) := by
  unfold angleSum
  rw [← sum_pairs_one]
  simp only [arccos_eq, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- The bound for the angles is the bound for `kappa`. -/
lemma angleSum_le_iff {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    angleSum v ≤ maxAngleSum d N ↔ (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  have hpi : 0 < π / 2 := by positivity
  rw [angleSum_eq, maxAngleSum, mul_le_mul_iff_right₀ hpi]
  constructor <;> intro h <;> linarith

end LineAngles

/-! ## Pairs -/

namespace LineAngles
open Finset Real

variable {d N : ℕ}

lemma kappa_comm (x y : EuclideanSpace ℝ (Fin d)) : kappa x y = kappa y x := by
  unfold kappa; rw [real_inner_comm]

lemma kappa_self {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) : kappa x x = 1 := by
  have hpi := pi_pos
  unfold kappa
  rw [real_inner_self_eq_norm_sq, hx, one_pow, abs_one, arcsin_one]
  field_simp

/-- For a list `v` whose entries are, in some order, the unit vectors `u y`, `y ∈ Y`: the bound for the angles as a bound
for the sum over all ordered pairs of `Y`. -/
lemma bound_iff {Y : Type*} [Fintype Y] (u : Y → EuclideanSpace ℝ (Fin d)) (hu : ∀ y, ‖u y‖ = 1)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (σ : Fin N ≃ Y) (hv : ∀ i, v i = u (σ i)) :
    angleSum v ≤ maxAngleSum d N ↔ 2 * (T d N : ℝ) + N ≤ ∑ x, ∑ y, kappa (u x) (u y) := by
  have h1 := sum_all_eq (fun i j => kappa (v i) (v j)) (fun i j => kappa_comm _ _)
  have h2 : ∑ i, kappa (v i) (v i) = N := by
    rw [Finset.sum_congr rfl fun i _ => kappa_self (by rw [hv]; exact hu _)]
    simp
  have h3 : ∑ i, ∑ j, kappa (v i) (v j) = ∑ x, ∑ y, kappa (u x) (u y) := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun j _ => by rw [hv, hv]
  rw [angleSum_le_iff, ← h3, h1, h2]
  constructor <;> intro h <;> linarith

end LineAngles

/-! ## AddBases -/

namespace LineAngles
open Finset Real

variable {d N : ℕ}

lemma T_add (hd : 0 < d) (N : ℕ) : T d (N + d) = T d N + N := by
  unfold T
  rw [Nat.add_div_right _ hd, Nat.add_mod_right, Nat.choose_succ_succ' (N / d) 1, Nat.choose_one_right]
  have h := Nat.div_add_mod N d
  nlinarith

lemma T_add_mul (hd : 0 < d) (M q : ℕ) :
    2 * (T d (M + d * q) : ℝ) + ((M + d * q : ℕ) : ℝ) = 2 * (T d M : ℝ) + M + 2 * (M * q) + d * q ^ 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show M + d * (q + 1) = M + d * q + d by ring, T_add hd]
    push_cast at ih ⊢
    linarith

lemma T_eq_zero {m : ℕ} (h : m ≤ d) : T d m = 0 := by
  unfold T
  rcases h.eq_or_lt with rfl | h
  · rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp
    · simp [Nat.div_self h0]
  · simp [Nat.div_eq_of_lt h]

/-- Orthonormal bases can be added to every list that satisfies the bound. -/
theorem add_bases {M q : ℕ} (w : Fin M → EuclideanSpace ℝ (Fin d)) (hw : ∀ i, ‖w i‖ = 1)
    (hb : angleSum w ≤ maxAngleSum d M) (b : Fin q → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin (M + d * q) → EuclideanSpace ℝ (Fin d)) (σ : Fin (M + d * q) ≃ Fin M ⊕ (Fin q × Fin d))
    (hv : ∀ i, v i = Sum.elim w (fun x => b x.1 x.2) (σ i)) : angleSum v ≤ maxAngleSum d (M + d * q) := by
  have hu : ∀ y, ‖Sum.elim w (fun x : Fin q × Fin d => b x.1 x.2) y‖ = 1 := by
    rintro (i | x)
    · exact hw i
    · exact (b x.1).norm_eq_one x.2
  rw [bound_iff _ hu v σ hv]
  rw [bound_iff w hw w (Equiv.refl _) fun _ => rfl] at hb
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- there is no unit vector in dimension 0
    have hM : M = 0 := by
      by_contra hM
      have h1 := hw ⟨0, Nat.pos_of_ne_zero hM⟩
      rw [Subsingleton.elim (w _) 0, norm_zero] at h1
      exact zero_ne_one h1
    subst hM
    refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => kappa_nonneg _ _)
    simp [T]
  have h1 : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ = 1 → (q : ℝ) ≤ ∑ x : Fin q × Fin d, kappa z (b x.1 x.2) := by
    intro z hz
    rw [Fintype.sum_prod_type]
    calc (q : ℝ) = ∑ _k : Fin q, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        have := one_le_sum_kap (b k) hz
        refine this.trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
        rw [kappa_comm]; rfl
  have e1 : ∑ x : Fin M ⊕ (Fin q × Fin d), ∑ y, kappa (Sum.elim w (fun x : Fin q × Fin d => b x.1 x.2) x)
      (Sum.elim w (fun x : Fin q × Fin d => b x.1 x.2) y)
      = ∑ i, ∑ j, kappa (w i) (w j) + 2 * ∑ i, ∑ x : Fin q × Fin d, kappa (w i) (b x.1 x.2)
        + ∑ x : Fin q × Fin d, ∑ y : Fin q × Fin d, kappa (b x.1 x.2) (b y.1 y.2) := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
    have : ∑ x : Fin q × Fin d, ∑ i, kappa (b x.1 x.2) (w i) = ∑ i, ∑ x : Fin q × Fin d, kappa (w i) (b x.1 x.2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => kappa_comm _ _
    rw [this]; ring
  have h2 : (M * q : ℝ) ≤ ∑ i, ∑ x : Fin q × Fin d, kappa (w i) (b x.1 x.2) := by
    calc (M * q : ℝ) = ∑ _i : Fin M, (q : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => h1 _ (hw i)
  have h3 : (d * q ^ 2 : ℝ) ≤ ∑ x : Fin q × Fin d, ∑ y : Fin q × Fin d, kappa (b x.1 x.2) (b y.1 y.2) := by
    calc (d * q ^ 2 : ℝ) = ∑ _x : Fin q × Fin d, (q : ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun x _ => h1 _ ((b x.1).norm_eq_one x.2)
  rw [e1, T_add_mul hd]
  linarith

/-- At most `d` arbitrary lines satisfy the bound. -/
theorem few_lines {m : ℕ} (hm : m ≤ d) (t : Fin m → EuclideanSpace ℝ (Fin d)) : angleSum t ≤ maxAngleSum d m := by
  rw [angleSum_le_iff, T_eq_zero hm]
  simpa using Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => kappa_nonneg (t i) (t j)

/-- Any number of orthonormal bases and at most `d` arbitrary lines. -/
theorem bases_and_few_lines {m q : ℕ} (hm : m ≤ d) (t : Fin m → EuclideanSpace ℝ (Fin d)) (ht : ∀ i, ‖t i‖ = 1)
    (b : Fin q → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin (m + d * q) → EuclideanSpace ℝ (Fin d)) (σ : Fin (m + d * q) ≃ Fin m ⊕ (Fin q × Fin d))
    (hv : ∀ i, v i = Sum.elim t (fun x => b x.1 x.2) (σ i)) : angleSum v ≤ maxAngleSum d (m + d * q) :=
  add_bases t ht (few_lines hm t) b v σ hv

end LineAngles

/-! ## Incr -/

namespace LineAngles
open Real

lemma cos_double_ge {x r : ℝ} (hr : 0 ≤ r) (h : r ≤ cos x) : 2 * r ^ 2 - 1 ≤ cos (2 * x) := by
  rw [cos_two_mul]
  nlinarith

/-- The only numerical value of the proof. -/
lemma cos_value : 1 / 3 ≤ cos (9 * π / 23) := by
  have h1 : (0.9970477 : ℝ) ≤ cos (9 * π / 368) := by
    have h := one_sub_sq_div_two_le_cos (x := 9 * π / 368)
    have hp := pi_lt_d4
    have hp0 := pi_pos
    have h2 : (9 * π / 368) ^ 2 ≤ (9 * 3.1416 / 368) ^ 2 := by gcongr
    norm_num at h2 ⊢
    linarith
  have h2 : (0.988208 : ℝ) ≤ cos (2 * (9 * π / 368)) :=
    le_trans (by norm_num) (cos_double_ge (by norm_num) h1)
  have h3 : (0.95311 : ℝ) ≤ cos (2 * (2 * (9 * π / 368))) :=
    le_trans (by norm_num) (cos_double_ge (by norm_num) h2)
  have h4 : (0.81683 : ℝ) ≤ cos (2 * (2 * (2 * (9 * π / 368)))) :=
    le_trans (by norm_num) (cos_double_ge (by norm_num) h3)
  have h5 : (1 / 3 : ℝ) ≤ cos (2 * (2 * (2 * (2 * (9 * π / 368))))) :=
    le_trans (by norm_num) (cos_double_ge (by norm_num) h4)
  rwa [show 2 * (2 * (2 * (2 * (9 * π / 368)))) = 9 * π / 23 by ring] at h5

/-- The angle `ξ` with `sin² ξ = 1/3` is at least `9π/46`. -/
lemma xi_ge : 9 * π / 46 ≤ arcsin √(1 / 3) := by
  have hp0 := pi_pos
  rw [le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sin_sq_eq_half_sub, show 2 * (9 * π / 46) = 9 * π / 23 by ring]
  linarith [cos_value]

/-- `√2 sin ξ ≤ sin (14 ξ / 9)` as long as `sin² ξ ≤ 1/3`; written with squares. -/
lemma two_sin_sq_le {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ π / 2) (h : sin ξ ^ 2 ≤ 1 / 3) :
    2 * sin ξ ^ 2 ≤ sin (14 / 9 * ξ) ^ 2 := by
  have hpi := pi_pos
  set m := arcsin √(1 / 3) with hm
  have hs13 : √(1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √(1 / 3 : ℝ) := Real.sqrt_nonneg _
  have hs1 : √(1 / 3 : ℝ) ≤ 1 := by nlinarith
  have hm1 : 9 * π / 46 ≤ m := xi_ge
  have hm0 : 0 < m := by linarith
  have hm2 : m ≤ π / 2 := arcsin_le_pi_div_two _
  have hsm : sin m ^ 2 = 1 / 3 := by rw [hm, sin_arcsin (by linarith) hs1, hs13]
  have hsinx : 0 ≤ sin ξ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hsinm : 0 ≤ sin m := sin_nonneg_of_nonneg_of_le_pi hm0.le (by linarith)
  have hxm : ξ ≤ m := by
    by_contra hcon
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h1 (not_le.1 hcon)
    nlinarith
  set s := √(2 : ℝ) with hs
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < s := Real.sqrt_pos.2 (by norm_num)
  -- the function `arcsin (√2 sin x)` is convex on `[0, m]`
  have hsq : ∀ x ∈ Set.Icc 0 m, 0 ≤ sin x ∧ sin x ^ 2 ≤ 1 / 3 := by
    intro x hx
    have a1 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
    have a2 : sin x ≤ sin m := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) hm2 hx.2
    exact ⟨a1, by nlinarith⟩
  have hin : ∀ x ∈ Set.Icc 0 m, -1 < s * sin x ∧ s * sin x < 1 := by
    intro x hx
    obtain ⟨a1, a2⟩ := hsq x hx
    have a3 : 0 ≤ s * sin x := mul_nonneg hspos.le a1
    have a4 : (s * sin x) ^ 2 ≤ 2 / 3 := by rw [mul_pow, hs2]; linarith
    exact ⟨by linarith, by nlinarith⟩
  have hd : ∀ x ∈ Set.Icc 0 m, HasDerivAt (fun x => arcsin (s * sin x))
      (1 / √(1 - (s * sin x) ^ 2) * (s * cos x)) x := by
    intro x hx
    exact (hasDerivAt_arcsin (hin x hx).1.ne' (hin x hx).2.ne).comp x ((hasDerivAt_sin x).const_mul s)
  have hconv : ConvexOn ℝ (Set.Icc 0 m) (fun x => arcsin (s * sin x)) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx y hy hxy
    have hx := interior_subset hx
    have hy := interior_subset hy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    obtain ⟨x1, x2⟩ := hsq x hx
    obtain ⟨y1, y2⟩ := hsq y hy
    have hcx : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1]) (by linarith [hx.2])
    have hcy : 0 ≤ cos y := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hy.1]) (by linarith [hy.2])
    have hss : sin x ≤ sin y := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) (by linarith [hy.2]) hxy
    have ex : (s * sin x) ^ 2 = 2 * sin x ^ 2 := by rw [mul_pow, hs2]
    have ey : (s * sin y) ^ 2 = 2 * sin y ^ 2 := by rw [mul_pow, hs2]
    rw [ex, ey]
    have px : 0 < 1 - 2 * sin x ^ 2 := by linarith
    have py : 0 < 1 - 2 * sin y ^ 2 := by linarith
    have key : cos x * √(1 - 2 * sin y ^ 2) ≤ cos y * √(1 - 2 * sin x ^ 2) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hcy (Real.sqrt_nonneg _))
      rw [mul_pow, mul_pow, Real.sq_sqrt px.le, Real.sq_sqrt py.le, cos_sq', cos_sq']
      nlinarith
    have sx := Real.sqrt_pos.2 px
    have sy := Real.sqrt_pos.2 py
    rw [one_div, one_div, inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ sx sy]
    nlinarith [mul_le_mul_of_nonneg_left key hspos.le]
  -- its value at `m`
  have hvm : arcsin (s * sin m) = π / 2 - m := by
    have hcm : 0 ≤ cos m := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hm2
    have : s * sin m = sin (π / 2 - m) := by
      rw [sin_pi_div_two_sub]
      have e1 : (s * sin m) ^ 2 = cos m ^ 2 := by rw [mul_pow, hs2, cos_sq', hsm]; norm_num
      exact (pow_left_inj₀ (mul_nonneg hspos.le hsinm) hcm two_ne_zero).1 e1
    rw [this, arcsin_sin (by linarith) (by linarith)]
  have h2 := hconv.2
  have h3 := h2 (Set.left_mem_Icc.2 hm0.le) (Set.right_mem_Icc.2 hm0.le) (a := 1 - ξ / m) (b := ξ / m)
    (by have : ξ / m ≤ 1 := (div_le_one hm0).2 hxm
        linarith) (by positivity) (by ring)
  have e1 : ξ / m * m = ξ := by field_simp
  simp only [smul_eq_mul, sin_zero, mul_zero, arcsin_zero, zero_add, e1, hvm] at h3
  have h4 : ξ / m * (π / 2 - m) ≤ 14 / 9 * ξ := by
    have : ξ / m * (π / 2 - m) = ξ * ((π / 2 - m) / m) := by ring
    rw [this, mul_comm (14 / 9) ξ]
    refine mul_le_mul_of_nonneg_left ?_ h0
    rw [div_le_iff₀ hm0]
    linarith
  have h5 := h3.trans h4
  have hbig : 14 / 9 * ξ ≤ π / 2 ∨ π / 2 < 14 / 9 * ξ := le_or_gt _ _
  have h6 : s * sin ξ ≤ sin (14 / 9 * ξ) := by
    rcases hbig with hb | hb
    · exact (arcsin_le_iff_le_sin ⟨(hin ξ ⟨h0, hxm⟩).1.le, (hin ξ ⟨h0, hxm⟩).2.le⟩ ⟨by linarith, hb⟩).1 h5
    · -- impossible, since `ξ ≤ m ≤ π / 4`
      exfalso
      have : m ≤ π / 4 := by
        rw [hm, arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩, sin_pi_div_four]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
  have h7 : (s * sin ξ) ^ 2 ≤ sin (14 / 9 * ξ) ^ 2 := pow_le_pow_left₀ (mul_nonneg hspos.le hsinx) h6 2
  rwa [mul_pow, hs2] at h7

lemma sin_sub_mul_sin_add (a b : ℝ) : sin (a - b) * sin (a + b) = sin a ^ 2 - sin b ^ 2 := by
  rw [sin_sub, sin_add]
  have h1 := sin_sq_add_cos_sq a
  have h2 := sin_sq_add_cos_sq b
  linear_combination (- sin b ^ 2) * h1 + sin a ^ 2 * h2

/-- One coordinate is added: the increment of `arcsin √w` is at most `5/9` of `arcsin √x`. -/
lemma incr {w x : ℝ} (hx : 0 ≤ x) (hxw : x ≤ w) (h : w + 2 * x ≤ 1) :
    arcsin √(w + x) ≤ arcsin √w + 5 / 9 * arcsin √x := by
  have hpi := pi_pos
  have hw : 0 ≤ w := hx.trans hxw
  have sq1 : ∀ z : ℝ, z ≤ 1 → √z ≤ 1 := fun z hz => Real.sqrt_le_one.2 hz
  set α := arcsin √w with hα
  set β := arcsin √(w + x) with hβ
  set ξ := arcsin √x with hξ
  have sα : sin α ^ 2 = w := by
    rw [hα, sin_arcsin (by linarith [Real.sqrt_nonneg w]) (sq1 _ (by linarith)), Real.sq_sqrt hw]
  have sβ : sin β ^ 2 = w + x := by
    rw [hβ, sin_arcsin (by linarith [Real.sqrt_nonneg (w + x)]) (sq1 _ (by linarith)), Real.sq_sqrt (by linarith)]
  have sξ : sin ξ ^ 2 = x := by
    rw [hξ, sin_arcsin (by linarith [Real.sqrt_nonneg x]) (sq1 _ (by linarith)), Real.sq_sqrt hx]
  have ξ0 : 0 ≤ ξ := arcsin_nonneg.2 (Real.sqrt_nonneg _)
  have ξ1 : ξ ≤ π / 2 := arcsin_le_pi_div_two _
  have ξα : ξ ≤ α := monotone_arcsin (Real.sqrt_le_sqrt hxw)
  have αβ : α ≤ β := monotone_arcsin (Real.sqrt_le_sqrt (by linarith))
  have β1 : β ≤ π / 2 := arcsin_le_pi_div_two _
  have βξ : β ≤ π / 2 - ξ := by
    rw [hβ, arcsin_le_iff_le_sin ⟨by linarith [Real.sqrt_nonneg (w + x)], sq1 _ (by linarith)⟩
      ⟨by linarith, by linarith⟩, sin_pi_div_two_sub]
    refine Real.sqrt_le_iff.2 ⟨cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) ξ1, ?_⟩
    rw [cos_sq', sξ]; linarith
  by_contra hcon
  push Not at hcon
  have hδ : 5 / 9 * ξ < β - α := by linarith
  have hprod : sin (β - α) * sin (β + α) = x := by rw [sin_sub_mul_sin_add, sα, sβ]; ring
  have a1 : sin (5 / 9 * ξ) < sin (β - α) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hδ
  have a0 : 0 ≤ sin (5 / 9 * ξ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hu : 2 * ξ + (β - α) ≤ π / 2 := by linarith
  have a2 : sin (2 * ξ + (β - α)) ≤ sin (β + α) := by
    rcases le_total (β + α) (π / 2) with hc | hc
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hc (by linarith)
    · rw [← sin_pi_sub (β + α)]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have a3 : sin (23 / 9 * ξ) ≤ sin (2 * ξ + (β - α)) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu (by linarith)
  have a4 : 0 < sin (2 * ξ + (β - α)) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have a5 : sin (5 / 9 * ξ) * sin (23 / 9 * ξ) = sin (14 / 9 * ξ) ^ 2 - sin ξ ^ 2 := by
    rw [← sin_sub_mul_sin_add]
    congr 2 <;> ring
  have a6 := two_sin_sq_le ξ0 ξ1 (by rw [sξ]; linarith)
  have a7 : sin (5 / 9 * ξ) * sin (23 / 9 * ξ) ≤ sin (5 / 9 * ξ) * sin (β + α) :=
    mul_le_mul_of_nonneg_left (a3.trans a2) a0
  have a8 : sin (5 / 9 * ξ) * sin (β + α) < sin (β - α) * sin (β + α) :=
    mul_lt_mul_of_pos_right a1 (a4.trans_le a2)
  rw [hprod] at a8
  rw [a5] at a7
  linarith

/-- All small coordinates are added, one after the other. -/
lemma sum_incr {ι : Type*} (J : Finset ι) (x : ι → ℝ) {w : ℝ} (hw : 0 ≤ w) (h0 : ∀ j ∈ J, 0 ≤ x j)
    (h1 : ∀ j ∈ J, x j ≤ w) (h2 : ∀ j ∈ J, w + ∑ k ∈ J, x k + x j ≤ 1) :
    arcsin √(w + ∑ j ∈ J, x j) ≤ arcsin √w + 5 / 9 * ∑ j ∈ J, arcsin √(x j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs0 : 0 ≤ ∑ k ∈ s, x k := Finset.sum_nonneg fun k hk => h0 k (Finset.mem_insert_of_mem hk)
    have hj0 := h0 j (Finset.mem_insert_self j s)
    have hj1 := h1 j (Finset.mem_insert_self j s)
    have hj2 := h2 j (Finset.mem_insert_self j s)
    rw [Finset.sum_insert hj] at hj2
    have h3 := ih (fun k hk => h0 k (Finset.mem_insert_of_mem hk)) (fun k hk => h1 k (Finset.mem_insert_of_mem hk))
      (fun k hk => by
        have := h2 k (Finset.mem_insert_of_mem hk)
        rw [Finset.sum_insert hj] at this
        linarith)
    have h4 := incr (w := w + ∑ k ∈ s, x k) (x := x j) hj0 (by linarith) (by linarith)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, show w + (x j + ∑ k ∈ s, x k) = w + ∑ k ∈ s, x k + x j by ring]
    linarith

end LineAngles

/-! ## Line -/

namespace LineAngles
open Finset Real

variable {d : ℕ}

lemma arcsin_add_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p ^ 2 + q ^ 2 = 1) : arcsin p + arcsin q = π / 2 := by
  have h1 := arccos_eq_arcsin hp
  rw [show 1 - p ^ 2 = q ^ 2 by linarith, Real.sqrt_sq hq, arccos_eq_pi_div_two_sub_arcsin] at h1
  linarith

/-- Lemma 5': the surplus of a further line, `x` its coordinates, `x a` and `x b` the largest ones. -/
lemma surplus {a b : Fin d} (hb : b ∈ univ.erase a) (x : Fin d → ℝ) (hsq : ∑ c, x c ^ 2 = 1)
    (ha : ∀ c, x c ^ 2 ≤ x a ^ 2) (hbmax : ∀ c ∈ univ.erase a, x c ^ 2 ≤ x b ^ 2) :
    1 - (2 / π * arcsin |x a| + 2 / π * arcsin |x b|)
      ≤ 5 / 9 * (2 / π * ∑ c ∈ (univ.erase a).erase b, arcsin |x c|) := by
  have hpi := pi_pos
  have h2pi : 2 / π * (π / 2) = 1 := by field_simp
  set J := (univ.erase a).erase b with hJ
  have hsq' : x a ^ 2 + (x b ^ 2 + ∑ c ∈ J, x c ^ 2) = 1 := by
    rw [hJ, Finset.add_sum_erase (univ.erase a) (fun c => x c ^ 2) hb,
      Finset.add_sum_erase univ (fun c => x c ^ 2) (Finset.mem_univ a), hsq]
  have hJ0 : 0 ≤ ∑ c ∈ J, x c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hb0 : 0 ≤ x b ^ 2 := sq_nonneg _
  have h0 : |x a| ^ 2 + √(x b ^ 2 + ∑ c ∈ J, x c ^ 2) ^ 2 = 1 := by
    rw [sq_abs, Real.sq_sqrt (add_nonneg hb0 hJ0)]
    exact hsq'
  have h1 := arcsin_add_eq (abs_nonneg (x a)) (Real.sqrt_nonneg _) h0
  have h2 := sum_incr J (fun c => x c ^ 2) (w := x b ^ 2) hb0 (fun c _ => sq_nonneg _)
    (fun c hc => hbmax c (Finset.mem_of_mem_erase hc)) (fun c _ => by have := ha c; linarith)
  simp only [Real.sqrt_sq_eq_abs] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / π)
  have h4 : 1 = 2 / π * arcsin |x a| + 2 / π * arcsin √(x b ^ 2 + ∑ c ∈ J, x c ^ 2) := by
    rw [← h2pi, ← h1, mul_add]
  linarith

/-- The transition probabilities for the labels, in terms of the numbers `k = kap e y` and `τ = kap e t`. -/
lemma kernel {a b : Fin d} (hb : b ∈ univ.erase a) {k τ : Fin d → ℝ} (hτ : ∀ c, 0 ≤ τ c) (hk : ∀ c, 0 ≤ k c)
    (hmono : ∀ c, (c = a ∨ c = b) → τ c ≤ k c) (hkJ : ∀ c, c ≠ a → c ≠ b → k c = 0) (hsumy : ∑ c, k c = 1)
    (hM0 : 0 ≤ 1 - (τ a + τ b)) (hMA : 1 - (τ a + τ b) ≤ 5 / 9 * ∑ c ∈ (univ.erase a).erase b, τ c) :
    ∃ K : Fin d → Fin d → ℝ, (∀ b c, 0 ≤ K b c) ∧ (∀ b, ∑ c, K b c = 1) ∧ (∀ c, ∑ b, k b * K b c ≤ τ c) ∧
      ∑ b, k b * (1 - K b b) ≤ 1 - (τ a + τ b) := by
  classical
  set J := (univ.erase a).erase b with hJ
  have hsplit : ∀ g : Fin d → ℝ, ∑ c, g c = g a + g b + ∑ c ∈ J, g c := by
    intro g
    rw [← Finset.add_sum_erase univ g (Finset.mem_univ a), ← Finset.add_sum_erase (univ.erase a) g hb, add_assoc]
  have hnot : ∀ c ∈ J, ¬ (c = a ∨ c = b) := by
    intro c hc h
    simp only [hJ, Finset.mem_erase] at hc
    exact h.elim hc.2.1 hc.1
  set A := ∑ c ∈ J, τ c with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun c _ => hτ c
  set M := 1 - (τ a + τ b) with hM
  -- probability to keep the label
  set r : Fin d → ℝ := fun c => if c = a ∨ c = b then τ c / k c else 1 with hr
  have hr0 : ∀ c, 0 ≤ r c := by
    intro c; simp only [hr]; split_ifs
    · exact div_nonneg (hτ c) (hk c)
    · norm_num
  have hr1 : ∀ c, r c ≤ 1 := by
    intro c; simp only [hr]; split_ifs with h
    · exact div_le_one_of_le₀ (hmono c h) (hk c)
    · exact le_refl _
  have hkr : ∀ c, k c * r c = if c = a ∨ c = b then τ c else 0 := by
    intro c; simp only [hr]; split_ifs with h
    · rcases (hk c).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
        exact (le_antisymm ((hmono c h).trans h0.symm.le) (hτ c)).symm
      · rw [mul_div_cancel₀ _ h0.ne']
    · push Not at h
      rw [hkJ c h.1 h.2, zero_mul]
  have hMs : ∑ c, k c * (1 - r c) = M := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsumy, hkr]
    rw [hsplit, Finset.sum_eq_zero fun c hc => if_neg (hnot c hc)]
    simp [hM]
  -- the other labels
  have hz : ∀ c, 0 ≤ (if c = a ∨ c = b then 0 else τ c) := by
    intro c
    split_ifs
    · exact le_refl _
    · exact hτ c
  obtain ⟨p, hp0, hp1, hpM⟩ : ∃ p : Fin d → ℝ, (∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1 ∧
      ∀ c, M * p c ≤ if c = a ∨ c = b then 0 else τ c := by
    rcases hA0.eq_or_lt with h0 | h0
    · refine ⟨fun c => if c = a then 1 else 0, fun c => by dsimp only; split_ifs <;> norm_num, by simp, fun c => ?_⟩
      have : M = 0 := le_antisymm (by rw [← h0] at hMA; linarith) hM0
      rw [this, zero_mul]
      exact hz c
    · refine ⟨fun c => (if c = a ∨ c = b then 0 else τ c) / A, fun c => div_nonneg (hz c) h0.le, ?_, fun c => ?_⟩
      · rw [← Finset.sum_div, div_eq_one_iff_eq h0.ne', hsplit, hA]
        simp only [true_or, or_true, if_true, zero_add]
        exact Finset.sum_congr rfl fun c hc => if_neg (hnot c hc)
      · dsimp only
        rw [mul_div_assoc', div_le_iff₀ h0, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (hz c)
  refine ⟨fun b' c => (if c = b' then r b' else 0) + (1 - r b') * p c, ?_, ?_, ?_, ?_⟩
  · intro b' c
    dsimp only
    refine add_nonneg ?_ (mul_nonneg (by linarith [hr1 b']) (hp0 c))
    split_ifs
    · exact hr0 b'
    · exact le_refl _
  · intro b'
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp1]
    simp
  · intro c
    have e1 : ∑ b', k b' * ((if c = b' then r b' else 0) + (1 - r b') * p c)
        = k c * r c + (∑ b', k b' * (1 - r b')) * p c := by
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun b' _ => by ring
    rw [e1, hMs, hkr]
    have := hpM c
    split_ifs at this ⊢ <;> linarith
  · rw [← hMs]
    refine Finset.sum_le_sum fun b' _ => mul_le_mul_of_nonneg_left ?_ (hk b')
    dsimp only
    rw [if_pos rfl]
    linarith [mul_nonneg (by linarith [hr1 b'] : (0 : ℝ) ≤ 1 - r b') (hp0 b')]

set_option maxHeartbeats 800000 in
/-- One further line `t`: a line `y` in a coordinate plane and transition probabilities `K` for its label. -/
lemma line (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {t : EuclideanSpace ℝ (Fin d)} (ht : ‖t‖ = 1) :
    ∃ (y : EuclideanSpace ℝ (Fin d)) (K : Fin d → Fin d → ℝ), ‖y‖ = 1 ∧
      (∃ a b, ∀ c, c ≠ a → c ≠ b → inner ℝ (e c) y = 0) ∧ (∀ b c, 0 ≤ K b c) ∧ (∀ b, ∑ c, K b c = 1) ∧
      (∑ b, kap e y b = 1) ∧ (∀ c, ∑ b, kap e y b * K b c ≤ kap e t c) ∧
      (1 - kappa t y) + ∑ b, kap e y b * (1 - K b b) ≤ 7 / 2 * (∑ b, kap e t b - 1) := by
  classical
  have hpi := pi_pos
  have hsq := sum_sq_eq_one e ht
  have hone := one_le_sum_kap e ht
  have hne : Nonempty (Fin d) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    simp at hsq
  obtain ⟨a, ha⟩ := Finite.exists_max fun c => (inner ℝ (e c) t) ^ 2
  have h2pi : 2 / π * (π / 2) = 1 := by field_simp
  rcases (univ.erase a).eq_empty_or_nonempty with hem | hnem
  · -- only one axis
    have hall : ∀ c, c = a := by
      intro c
      by_contra hc
      have : c ∈ univ.erase a := Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩
      rw [hem] at this
      simp at this
    have hu : ∀ g : Fin d → ℝ, ∑ c, g c = g a := by
      intro g
      refine Finset.sum_eq_single a (fun c _ hc => absurd (hall c) hc) (by simp)
    have hk : ∑ b, kap e t b = 1 := by
      rw [hu] at hsq ⊢
      have : |inner ℝ (e a) t| = 1 := by
        rw [← sq_abs] at hsq
        nlinarith [abs_nonneg (inner ℝ (e a) t)]
      unfold kap
      rw [this, arcsin_one, h2pi]
    refine ⟨t, fun b c => if b = c then 1 else 0, ht, ⟨a, a, fun c hc => absurd (hall c) hc⟩, ?_, ?_, hk, ?_, ?_⟩
    · intro b c; dsimp only; split_ifs <;> norm_num
    · intro b; simp
    · intro c; simp
    · have : |inner ℝ t t| = 1 := by rw [real_inner_self_eq_norm_sq, ht]; norm_num
      have h1 : kappa t t = 1 := by unfold kappa; rw [this, arcsin_one, h2pi]
      rw [hk, h1]
      simp
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image (univ.erase a) (fun c => (inner ℝ (e c) t) ^ 2) hnem
  have hba : b ≠ a := (Finset.mem_erase.1 hb).1
  set J := (univ.erase a).erase b with hJ
  have hJm : ∀ c, c ∈ J ↔ c ≠ a ∧ c ≠ b := by intro c; simp [hJ, and_comm]
  have hsplit : ∀ g : Fin d → ℝ, ∑ c, g c = g a + g b + ∑ c ∈ J, g c := by
    intro g
    rw [← Finset.add_sum_erase univ g (Finset.mem_univ a), ← Finset.add_sum_erase (univ.erase a) g hb, add_assoc]
  set x : Fin d → ℝ := fun c => inner ℝ (e c) t with hx
  have hsq' : x a ^ 2 + x b ^ 2 + ∑ c ∈ J, x c ^ 2 = 1 := by rw [← hsplit fun c => x c ^ 2]; exact hsq
  have hJ0 : 0 ≤ ∑ c ∈ J, x c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hxa : 0 < x a ^ 2 := by
    by_contra hcon
    have h0 : ∀ c, x c ^ 2 = 0 := fun c => le_antisymm ((ha c).trans (not_lt.1 hcon)) (sq_nonneg _)
    rw [h0 a, h0 b, Finset.sum_eq_zero fun c _ => h0 c] at hsq'
    norm_num at hsq'
  set ρ := √(x a ^ 2 + x b ^ 2) with hρ
  have hρ2 : ρ ^ 2 = x a ^ 2 + x b ^ 2 := Real.sq_sqrt (by positivity)
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ1 : ρ ≤ 1 := by nlinarith
  -- the projection
  set y : EuclideanSpace ℝ (Fin d) := ρ⁻¹ • (x a • e a + x b • e b) with hy
  have hite := orthonormal_iff_ite.1 e.orthonormal
  have hye : ∀ c, inner ℝ (e c) y = ρ⁻¹ * (x a * (if c = a then 1 else 0) + x b * (if c = b then 1 else 0)) := by
    intro c
    rw [hy, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hite, hite]
  have hya : inner ℝ (e a) y = ρ⁻¹ * x a := by rw [hye]; simp [hba.symm]
  have hyb : inner ℝ (e b) y = ρ⁻¹ * x b := by rw [hye]; simp [hba]
  have hyJ : ∀ c, c ≠ a → c ≠ b → inner ℝ (e c) y = 0 := by intro c h1 h2; rw [hye]; simp [h1, h2]
  have hyab : (ρ⁻¹ * x a) ^ 2 + (ρ⁻¹ * x b) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, ← mul_add, ← hρ2, ← mul_pow, inv_mul_cancel₀ hρ0.ne', one_pow]
  have hyn : ‖y‖ = 1 := by
    have h1 : ‖y‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum e, hsplit, hya, hyb,
        Finset.sum_eq_zero fun c hc => by rw [hyJ c ((hJm c).1 hc).1 ((hJm c).1 hc).2, mul_zero]]
      linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hty : inner ℝ t y = ρ := by
    rw [inner_eq_sum e, hsplit, hya, hyb,
      Finset.sum_eq_zero fun c hc => by rw [hyJ c ((hJm c).1 hc).1 ((hJm c).1 hc).2, mul_zero]]
    change x a * (ρ⁻¹ * x a) + x b * (ρ⁻¹ * x b) + 0 = ρ
    have : x a * (ρ⁻¹ * x a) + x b * (ρ⁻¹ * x b) + 0 = ρ⁻¹ * ρ ^ 2 := by rw [hρ2]; ring
    rw [this]; field_simp
  -- the values of `kap`
  set A := ∑ c ∈ J, kap e t c with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun c _ => kap_nonneg e t c
  have hAeq : A = 2 / π * ∑ c ∈ J, arcsin |x c| := by rw [hA, Finset.mul_sum]; rfl
  have hkJ : ∀ c, c ≠ a → c ≠ b → kap e y c = 0 := by intro c h1 h2; simp [kap, hyJ c h1 h2]
  have hk1 : kap e y a + kap e y b = 1 := by
    have := arcsin_add_eq (abs_nonneg (ρ⁻¹ * x a)) (abs_nonneg (ρ⁻¹ * x b)) (by rw [sq_abs, sq_abs]; exact hyab)
    unfold kap
    rw [hya, hyb, ← mul_add, this, h2pi]
  have hsumy : ∑ c, kap e y c = 1 := by
    rw [hsplit, hk1, Finset.sum_eq_zero fun c hc => hkJ c ((hJm c).1 hc).1 ((hJm c).1 hc).2, add_zero]
  have hρi : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ0).2 hρ1
  have hmono : ∀ c, (c = a ∨ c = b) → kap e t c ≤ kap e y c := by
    intro c hc
    have h1 : inner ℝ (e c) y = ρ⁻¹ * x c := by rcases hc with rfl | rfl <;> assumption
    unfold kap
    rw [h1, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < ρ⁻¹)]
    refine mul_le_mul_of_nonneg_left (monotone_arcsin ?_) (by positivity)
    exact le_mul_of_one_le_left (abs_nonneg _) hρi
  -- distance between `t` and `y`
  have hdist : 1 - kappa t y ≤ A := by
    have h1 := arcsin_add_eq hρ0.le (Real.sqrt_nonneg (∑ c ∈ J, x c ^ 2)) (by rw [hρ2, Real.sq_sqrt hJ0]; exact hsq')
    have h2 := arcsin_sqrt_sum_le J x (by linarith [sq_nonneg (x a), sq_nonneg (x b)])
    have h3 : 1 - kappa t y = 2 / π * arcsin √(∑ c ∈ J, x c ^ 2) := by
      unfold kappa
      rw [hty, abs_of_pos hρ0, ← h2pi, ← h1]
      ring
    rw [h3, hAeq]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  -- the surplus
  set M := 1 - (kap e t a + kap e t b) with hM
  have hMA : M ≤ 5 / 9 * A := by
    rw [hAeq]
    exact surplus hb x hsq ha hbmax
  have hM0 : 0 ≤ M := by
    have h1 := hmono a (Or.inl rfl)
    have h2 := hmono b (Or.inr rfl)
    linarith
  obtain ⟨K, h1, h2, h3, h4⟩ := kernel hb (kap_nonneg e t) (kap_nonneg e y) hmono hkJ hsumy (hM ▸ hM0) (hM ▸ hMA)
  refine ⟨y, K, hyn, ⟨a, b, hyJ⟩, h1, h2, hsumy, h3, ?_⟩
  have e2 : ∑ c, kap e t c = kap e t a + kap e t b + A := hsplit _
  rw [e2]
  linarith

end LineAngles

/-! ## Threshold -/

namespace LineAngles
open MeasureTheory

/-- Length of a subset of `(0,1)` that is covered by two intervals. -/
lemma len_le {D : Set ℝ} (hD : MeasurableSet D) {a b c e m : ℝ}
    (h : ∀ u, 0 < u → u < 1 → u ∈ D → (a ≤ u ∧ u ≤ b) ∨ (c ≤ u ∧ u ≤ e))
    (hm : max (b - a) 0 + max (e - c) 0 ≤ m) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).real D ≤ m := by
  rw [measureReal_restrict_apply hD]
  have hsub : D ∩ Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc a b ∪ Set.Icc c e := by
    rintro u ⟨hu, h0, h1⟩
    exact h u h0 h1 hu
  calc volume.real (D ∩ Set.Ioo (0 : ℝ) 1) ≤ volume.real (Set.Icc a b ∪ Set.Icc c e) :=
        measureReal_mono hsub (((measure_union_le _ _).trans_lt (by simp [Real.volume_Icc])).ne)
    _ ≤ volume.real (Set.Icc a b) + volume.real (Set.Icc c e) := measureReal_union_le _ _
    _ ≤ m := by rw [Real.volume_real_Icc, Real.volume_real_Icc]; exact hm

/-- Probability that the line at position `t` gets the first label. -/
lemma len_first {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).real {u | t < u ∧ u < t + 1} ≤ 1 - |t| := by
  have hD : MeasurableSet {u : ℝ | t < u ∧ u < t + 1} := measurableSet_Ioo
  rcases le_total 0 t with h | h
  · refine len_le hD (a := t) (b := 1) (c := 1) (e := 0) ?_ ?_
    · rintro u h0 h1 ⟨h3, h4⟩
      left; constructor <;> linarith
    · rw [abs_of_nonneg h, max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
  · refine len_le hD (a := 0) (b := t + 1) (c := 1) (e := 0) ?_ ?_
    · rintro u h0 h1 ⟨h3, h4⟩
      left; constructor <;> linarith
    · rw [abs_of_nonpos h, max_eq_left (by linarith), max_eq_right (by linarith)]; linarith

/-- Probability that the line at position `t` gets the second label. -/
lemma len_second {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).real {u | ¬ (t < u ∧ u < t + 1)} ≤ |t| := by
  have hD : MeasurableSet {u : ℝ | ¬ (t < u ∧ u < t + 1)} := measurableSet_Ioo.compl
  rcases le_total 0 t with h | h
  · refine len_le hD (a := 0) (b := t) (c := 1) (e := 0) ?_ ?_
    · rintro u h0 h1 h3
      left
      refine ⟨h0.le, ?_⟩
      by_contra h4
      exact h3 ⟨not_le.1 h4, by linarith⟩
    · rw [abs_of_nonneg h, max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
  · refine len_le hD (a := t + 1) (b := 1) (c := 1) (e := 0) ?_ ?_
    · rintro u h0 h1 h3
      left
      refine ⟨?_, h1.le⟩
      by_contra h4
      exact h3 ⟨by linarith, not_le.1 h4⟩
    · rw [abs_of_nonpos h, max_eq_left (by linarith), max_eq_right (by linarith)]; linarith

lemma len_agree_aux {s t : ℝ} (h1 : -1 ≤ s) (h2 : t ≤ 1) (hst : s ≤ t) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).real {u | (s < u ∧ u < s + 1) ↔ (t < u ∧ u < t + 1)}
      ≤ |1 - abs (s - t)| := by
  have hD : MeasurableSet {u : ℝ | (s < u ∧ u < s + 1) ↔ (t < u ∧ u < t + 1)} := by
    have a1 : MeasurableSet {u : ℝ | s < u ∧ u < s + 1} := measurableSet_Ioo
    have a2 : MeasurableSet {u : ℝ | t < u ∧ u < t + 1} := measurableSet_Ioo
    exact a1.iff a2
  rw [show |s - t| = t - s by rw [abs_of_nonpos (by linarith)]; ring]
  rcases le_total 0 s with h | h
  · -- both positions are nonnegative
    refine len_le hD (a := 0) (b := s) (c := t) (e := 1) ?_ ?_
    · rintro u h0 h1' (hu : _ ↔ _)
      by_contra hcon
      push Not at hcon
      have h3 : s < u := by
        by_contra h4; exact absurd (hcon.1 h0.le) (by linarith)
      have h4 : u < t := by
        by_contra h4; exact absurd (hcon.2 (by linarith)) (by linarith)
      have := (hu.1 ⟨h3, by linarith⟩).1
      linarith
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
  · rcases le_total t 0 with h' | h'
    · -- both positions are nonpositive
      refine len_le hD (a := 0) (b := s + 1) (c := t + 1) (e := 1) ?_ ?_
      · rintro u h0 h1' (hu : _ ↔ _)
        by_contra hcon
        push Not at hcon
        have h3 : s + 1 < u := by
          by_contra h4; exact absurd (hcon.1 h0.le) (by linarith)
        have h4 : u < t + 1 := by
          by_contra h4; exact absurd (hcon.2 (by linarith)) (by linarith)
        have := (hu.2 ⟨by linarith, h4⟩).2
        linarith
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
    · -- opposite signs
      rcases le_total t (s + 1) with h3 | h3
      · refine len_le hD (a := t) (b := s + 1) (c := 1) (e := 0) ?_ ?_
        · rintro u h0 h1' (hu : _ ↔ _)
          left
          constructor
          · by_contra h4
            have := (hu.1 ⟨by linarith, by linarith⟩).1
            linarith
          · by_contra h4
            have := (hu.2 ⟨by linarith, by linarith⟩).2
            linarith
        · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
      · refine len_le hD (a := s + 1) (b := t) (c := 1) (e := 0) ?_ ?_
        · rintro u h0 h1' (hu : _ ↔ _)
          left
          constructor
          · by_contra h4
            have := (hu.1 ⟨by linarith, by linarith⟩).1
            linarith
          · by_contra h4
            have := (hu.2 ⟨by linarith, by linarith⟩).2
            linarith
        · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; linarith

/-- Probability that the lines at the positions `s` and `t` get equal labels. -/
lemma len_agree {s t : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).real {u | (s < u ∧ u < s + 1) ↔ (t < u ∧ u < t + 1)}
      ≤ |1 - abs (s - t)| := by
  rcases le_total s t with h | h
  · exact len_agree_aux hs1 ht2 h
  · have := len_agree_aux ht1 hs2 h
    rw [abs_sub_comm s t]
    refine le_trans (le_of_eq ?_) this
    congr 1
    ext u
    exact iff_comm

/-- The random source of a coordinate plane: one uniform threshold gives labels `a` or `b` to all lines of the plane. -/
lemma exists_plane_source {N d : ℕ} (a b : Fin d) (hab : a ≠ b) (t : Fin N → ℝ)
    (h1 : ∀ i, -1 ≤ t i) (h2 : ∀ i, t i ≤ 1) :
    ∃ μ : Measure (Fin N → Fin d), IsProbabilityMeasure μ ∧
      (∀ i, μ.real {f | f i = a} ≤ 1 - |t i|) ∧ (∀ i, μ.real {f | f i = b} ≤ |t i|) ∧
      (∀ i c, c ≠ a → c ≠ b → μ.real {f | f i = c} = 0) ∧
      (∀ i j, μ.real {f | f i = f j} ≤ |1 - abs (t i - t j)|) := by
  classical
  set ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1) with hν
  have hνp : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  set L : ℝ → Fin N → Fin d := fun u i => if t i < u ∧ u < t i + 1 then a else b with hL
  have hLm : Measurable L := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_Ioo
  have hms : ∀ s : Set (Fin N → Fin d), MeasurableSet s := fun s => (Set.toFinite s).measurableSet
  have hmap : ∀ s : Set (Fin N → Fin d), (ν.map L).real s = ν.real (L ⁻¹' s) := fun s =>
    map_measureReal_apply hLm (hms s)
  refine ⟨ν.map L, Measure.isProbabilityMeasure_map hLm.aemeasurable, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hmap]
    refine le_trans (le_of_eq ?_) (len_first (h1 i) (h2 i))
    congr 1
    ext u
    by_cases hu : t i < u ∧ u < t i + 1 <;> simp [hL, hu, hab.symm]
  · intro i
    rw [hmap]
    refine le_trans (le_of_eq ?_) (len_second (h1 i) (h2 i))
    congr 1
    ext u
    by_cases hu : t i < u ∧ u < t i + 1 <;> simp [hL, hu, hab]
  · intro i c hca hcb
    rw [hmap]
    have : L ⁻¹' {f | f i = c} = ∅ := by
      ext u
      by_cases hu : t i < u ∧ u < t i + 1 <;> simp [hL, hu, hca.symm, hcb.symm]
    rw [this]
    simp
  · intro i j
    rw [hmap]
    refine le_trans (le_of_eq ?_) (len_agree (h1 i) (h2 i) (h1 j) (h2 j))
    congr 1
    ext u
    by_cases hu : t i < u ∧ u < t i + 1 <;> by_cases hu' : t j < u ∧ u < t j + 1 <;>
      simp [hL, hu, hu', hab, hab.symm]

/-- The random source of a single line: a given distribution of its label. -/
lemma exists_single_source {N d : ℕ} (p : Fin d → ℝ) (hp : ∀ b, 0 ≤ p b) (hsum : ∑ b, p b = 1) :
    ∃ μ : Measure (Fin N → Fin d), IsProbabilityMeasure μ ∧ ∀ i b, μ.real {f | f i = b} = p b := by
  classical
  have hms : ∀ s : Set (Fin N → Fin d), MeasurableSet s := fun s => (Set.toFinite s).measurableSet
  refine ⟨∑ b, ENNReal.ofReal (p b) • Measure.dirac (fun _ => b), ⟨?_⟩, ?_⟩
  · rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => hp b, hsum, ENNReal.ofReal_one]
  · intro i b
    rw [Measure.real, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply' _ (hms _), smul_eq_mul, Set.indicator_apply,
      Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact ENNReal.toReal_ofReal (hp b)

end LineAngles

/-! ## Prob -/

namespace LineAngles
open MeasureTheory ProbabilityTheory Finset

/-- Every key `k` has its own random source, a probability measure `μ k` on the finite set of all label vectors; the
sources are independent; the label of `i` is `w (key i) i`.  This is the common distribution of the labels. -/
lemma joint {N d : ℕ} {K : Type*} [Fintype K] (key : Fin N → K)
    (μ : K → Measure (Fin N → Fin d)) [∀ k, IsProbabilityMeasure (μ k)] :
    ∃ ν : Measure (Fin N → Fin d), IsProbabilityMeasure ν ∧
      (∀ i b, ν.real {f | f i = b} = (μ (key i)).real {f | f i = b}) ∧
      (∀ i j, key i = key j → ν.real {f | f i = f j} = (μ (key i)).real {f | f i = f j}) ∧
      (∀ i j, key i ≠ key j → ν.real {f | f i = f j}
        ≤ ∑ b, (μ (key i)).real {f | f i = b} * (μ (key j)).real {f | f j = b}) := by
  classical
  set P : Measure (K → Fin N → Fin d) := Measure.pi μ with hP
  have hms : ∀ s : Set (K → Fin N → Fin d), MeasurableSet s := fun s => (Set.toFinite s).measurableSet
  have hms' : ∀ s : Set (Fin N → Fin d), MeasurableSet s := fun s => (Set.toFinite s).measurableSet
  have hev : ∀ (k : K) (s : Set (Fin N → Fin d)), P.real ((fun w => w k) ⁻¹' s) = (μ k).real s := by
    intro k s
    have := (measurePreserving_eval μ k).measure_preimage (hms' s).nullMeasurableSet
    simp only [Measure.real]
    exact congrArg ENNReal.toReal this
  have hind : iIndepFun (fun (k : K) (w : K → Fin N → Fin d) => w k) P :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  set L : (K → Fin N → Fin d) → Fin N → Fin d := fun w i => w (key i) i with hL
  have hLm : Measurable L := fun s _ => hms _
  have hmap : ∀ s : Set (Fin N → Fin d), (P.map L).real s = P.real (L ⁻¹' s) := fun s =>
    map_measureReal_apply hLm (hms' s)
  refine ⟨P.map L, Measure.isProbabilityMeasure_map hLm.aemeasurable, ?_, ?_, ?_⟩
  · intro i b
    rw [hmap, ← hev (key i)]
    rfl
  · intro i j hk
    rw [hmap, ← hev (key i)]
    congr 1
    ext w
    simp [hL, hk]
  · intro i j hk
    rw [hmap]
    have hU : L ⁻¹' {f | f i = f j}
        = ⋃ b : Fin d, ((fun w => w (key i)) ⁻¹' {f | f i = b} ∩ (fun w => w (key j)) ⁻¹' {f | f j = b}) := by
      ext w
      simp [hL, eq_comm]
    rw [hU]
    refine (measureReal_iUnion_fintype_le _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun b _ => ?_
    have := (hind.indepFun hk).measure_inter_preimage_eq_mul {f | f i = b} {f | f j = b} (hms' _) (hms' _)
    rw [← hev (key i), ← hev (key j)]
    simp only [Measure.real]
    rw [this, ENNReal.toReal_mul]

/-- A bound for all label vectors `f` gives a bound for the averages. -/
lemma average {m d : ℕ} (P : Measure (Fin m → Fin d)) [IsProbabilityMeasure P] (C : ℝ) (G : Fin m → Fin d → ℝ)
    (h : ∀ f : Fin m → Fin d, C ≤ ∑ i, ∑ j, (if f i = f j then (1 : ℝ) else 0) + 2 * ∑ i, G i (f i)) :
    C ≤ ∑ i, ∑ j, P.real {f | f i = f j} + 2 * ∑ i, ∑ b, P.real {f | f i = b} * G i b := by
  classical
  have hr : ∀ R : (Fin m → Fin d) → Prop, ∀ _ : DecidablePred R,
      P.real {f | R f} = ∑ f, P.real {f} * (if R f then (1 : ℝ) else 0) := by
    intro R _
    have e : ((univ.filter R : Finset (Fin m → Fin d)) : Set (Fin m → Fin d)) = {f | R f} := by ext f; simp
    rw [← e, ← sum_measureReal_singleton, Finset.sum_filter]
    simp only [mul_ite, mul_one, mul_zero]
  have h1 : ∑ f : Fin m → Fin d, P.real {f} = 1 := by
    rw [sum_measureReal_singleton]
    simp
  have e1 : ∑ f : Fin m → Fin d, P.real {f} * ∑ i, ∑ j, (if f i = f j then (1 : ℝ) else 0)
      = ∑ i, ∑ j, P.real {f | f i = f j} := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (hr (fun f => f i = f j) _).symm
  have e2 : ∑ f : Fin m → Fin d, P.real {f} * ∑ i, G i (f i) = ∑ i, ∑ b, P.real {f | f i = b} * G i b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ b, P.real {f | f i = b} * G i b
        = ∑ f : Fin m → Fin d, P.real {f} * (if f i = b then (1 : ℝ) else 0) * G i b := by
      intro b
      rw [hr (fun f => f i = b) inferInstance, Finset.sum_mul]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp
  calc C = ∑ f : Fin m → Fin d, P.real {f} * C := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ ∑ f : Fin m → Fin d, P.real {f} * (∑ i, ∑ j, (if f i = f j then (1 : ℝ) else 0) + 2 * ∑ i, G i (f i)) :=
        Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (h f) measureReal_nonneg
    _ = _ := by
        rw [← e1, ← e2, Finset.mul_sum (a := (2 : ℝ)), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        ring

end LineAngles

/-! ## Core -/

namespace LineAngles
open Finset Real

variable {d N : ℕ}

/-- The axes that are not orthogonal to `y`. -/
noncomputable def supp (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) := by
  classical exact univ.filter fun a => inner ℝ (e a) y ≠ 0

lemma mem_supp (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) (a : Fin d) : a ∈ supp e y ↔ inner ℝ (e a) y ≠ 0 := by
  classical simp [supp]

/-- Two lines that share at most one axis: the product bound. -/
lemma sum_kap_mul_le (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : ∀ a b, a ∈ supp e x → a ∈ supp e y → b ∈ supp e x → b ∈ supp e y → a = b) :
    ∑ b, kap e x b * kap e y b ≤ kappa x y := by
  classical
  by_cases hne : ∃ b, b ∈ supp e x ∧ b ∈ supp e y
  · obtain ⟨b, hbx, hby⟩ := hne
    have hz : ∀ c, c ≠ b → inner ℝ (e c) x = 0 ∨ inner ℝ (e c) y = 0 := by
      intro c hc
      by_contra hcon
      push Not at hcon
      exact hc (h c b ((mem_supp e x c).2 hcon.1) ((mem_supp e y c).2 hcon.2) hbx hby)
    rw [Finset.sum_eq_single b]
    · have e1 : inner ℝ x y = inner ℝ (e b) x * inner ℝ (e b) y := by
        rw [inner_eq_sum e x y, Finset.sum_eq_single b]
        · intro c _ hc
          rcases hz c hc with h | h <;> simp [h]
        · simp
      unfold kappa kap
      rw [e1]
      exact kap_mul_le (abs_coord_le e hx b) (abs_coord_le e hy b)
    · intro c _ hc
      rcases hz c hc with h | h <;> simp [kap, h]
    · simp
  · push Not at hne
    refine le_trans (le_of_eq ?_) (kappa_nonneg x y)
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : inner ℝ (e c) x = 0
    · simp [kap, hc]
    · have : inner ℝ (e c) y = 0 := by
        by_contra hc'
        exact hne c ((mem_supp e x c).2 hc) ((mem_supp e y c).2 hc')
      simp [kap, this]

/-- The random source of the lines whose support is exactly the pair `S`. -/
lemma source_pair (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1) (S : Finset (Fin d)) (hS : S.card = 2) :
    ∃ μ : MeasureTheory.Measure (Fin N → Fin d), MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ i, supp e (v i) = S → ∀ b, μ.real {f | f i = b} ≤ kap e (v i) b) ∧
      (∀ i j, supp e (v i) = S → supp e (v j) = S → μ.real {f | f i = f j} ≤ kappa (v i) (v j)) := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hS
  have h0 : ∀ i, supp e (v i) = {a, b} → ∀ c, c ≠ a → c ≠ b → inner ℝ (e c) (v i) = 0 := by
    intro i hi c hca hcb
    by_contra hc
    have := (mem_supp e (v i) c).2 hc
    rw [hi] at this
    simp [hca, hcb] at this
  have hsum : ∀ (g : Fin d → ℝ), (∀ c, c ≠ a → c ≠ b → g c = 0) → ∑ c, g c = g a + g b := by
    intro g hg
    rw [← Finset.sum_pair hab]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact hg c hc.1 hc.2
  have hex : ∀ i, ∃ t ε : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ (supp e (v i) = {a, b} →
      |ε| = 1 ∧ inner ℝ (e a) (v i) = ε * cos (t * (π / 2)) ∧ inner ℝ (e b) (v i) = ε * sin (t * (π / 2))) := by
    intro i
    by_cases hi : supp e (v i) = {a, b}
    · have h1 := sum_sq_eq_one e (hv i)
      rw [hsum (fun c => (inner ℝ (e c) (v i)) ^ 2) (fun c hca hcb => by simp [h0 i hi c hca hcb])] at h1
      obtain ⟨t, ε, h1, h2, h3, h4, h5⟩ := exists_pos h1
      exact ⟨t, ε, h1, h2, fun _ => ⟨h3, h4, h5⟩⟩
    · exact ⟨0, 0, by norm_num, by norm_num, fun h => absurd h hi⟩
  choose t ε ht1 ht2 ht using hex
  obtain ⟨μ, hμ, h1, h2, h3, h4⟩ := exists_plane_source (N := N) a b hab t ht1 ht2
  have hpi := pi_pos
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro i hi c
    obtain ⟨hε, ha, hb⟩ := ht i hi
    have hti : |t i| ≤ 1 := abs_le.2 ⟨ht1 i, ht2 i⟩
    by_cases hca : c = a
    · subst hca
      refine (h1 i).trans (le_of_eq ?_)
      unfold kap
      rw [ha, abs_mul, hε, one_mul, arcsin_abs_cos (by linarith [ht1 i]) (by linarith [ht2 i]),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - |t i|)]
    · by_cases hcb : c = b
      · subst hcb
        refine (h2 i).trans (le_of_eq ?_)
        unfold kap
        have e1 : sin (t i * (π / 2)) = cos ((1 - t i) * (π / 2)) := by
          rw [← cos_pi_div_two_sub]; congr 1; ring
        rw [hb, abs_mul, hε, one_mul, e1, arcsin_abs_cos (by linarith [ht2 i]) (by linarith [ht1 i]),
          abs_of_nonneg (by linarith [ht2 i] : (0 : ℝ) ≤ 1 - t i)]
        congr 1; ring
      · rw [h3 i c hca hcb]
        exact kap_nonneg e (v i) c
  · intro i j hi hj
    refine (h4 i j).trans (le_of_eq ?_)
    obtain ⟨hε, ha, hb⟩ := ht i hi
    obtain ⟨hε', ha', hb'⟩ := ht j hj
    have e1 : inner ℝ (v i) (v j) = (ε i * ε j) * cos ((t i - t j) * (π / 2)) := by
      rw [inner_eq_sum e, hsum _ (fun c hca hcb => by simp [h0 i hi c hca hcb]), ha, hb, ha', hb',
        sub_mul, cos_sub]
      ring
    unfold kappa
    rw [e1, abs_mul, abs_mul, hε, hε', one_mul, one_mul,
      arcsin_abs_cos (by linarith [ht1 i, ht2 j]) (by linarith [ht2 i, ht1 j])]

/-- The random source of a single line. -/
lemma source_single (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ = 1) :
    ∃ μ : MeasureTheory.Measure (Fin N → Fin d), MeasureTheory.IsProbabilityMeasure μ ∧
      ∀ i b, μ.real {f | f i = b} ≤ kap e y b := by
  have h1 := one_le_sum_kap e hy
  have h0 : 0 < ∑ b, kap e y b := by linarith
  obtain ⟨μ, hμ, h⟩ := exists_single_source (N := N) (fun b => kap e y b / ∑ c, kap e y c)
    (fun b => div_nonneg (kap_nonneg e y b) h0.le) (by rw [← Finset.sum_div, div_self h0.ne'])
  refine ⟨μ, hμ, fun i b => ?_⟩
  rw [h i b]
  exact div_le_self (kap_nonneg e y b) h1

end LineAngles

/-! ## Labels -/

namespace LineAngles
open Finset Real

variable {d m : ℕ}

/-- Random labels for lines that lie in coordinate planes. -/
lemma labels (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (hy : ∀ i, ‖y i‖ = 1)
    (h : ∀ i, ∃ a b, ∀ c, c ≠ a → c ≠ b → inner ℝ (e c) (y i) = 0) :
    ∃ P : MeasureTheory.Measure (Fin m → Fin d), MeasureTheory.IsProbabilityMeasure P ∧
      (∀ i b, P.real {f | f i = b} ≤ kap e (y i) b) ∧
      (∀ i j, i ≠ j → P.real {f | f i = f j} ≤ kappa (y i) (y j)) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨MeasureTheory.Measure.dirac default, inferInstance, fun i => i.elim0, fun i => i.elim0⟩
  have hcard : ∀ i, (supp e (y i)).card ≤ 2 := by
    intro i
    obtain ⟨a, b, hab⟩ := h i
    refine (Finset.card_le_card (t := {a, b}) fun c hc => ?_).trans Finset.card_le_two
    by_contra hcon
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
    exact (mem_supp e _ c).1 hc (hab c hcon.1 hcon.2)
  -- one source for every key
  have hsrc : ∀ k : Finset (Fin d) ⊕ Fin m, ∃ μ : MeasureTheory.Measure (Fin m → Fin d),
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ i, (if (supp e (y i)).card = 2 then Sum.inl (supp e (y i)) else Sum.inr i) = k →
        ∀ b, μ.real {f | f i = b} ≤ kap e (y i) b) ∧
      (∀ i j, i ≠ j → (if (supp e (y i)).card = 2 then Sum.inl (supp e (y i)) else Sum.inr i) = k →
        (if (supp e (y j)).card = 2 then Sum.inl (supp e (y j)) else Sum.inr j) = k →
        μ.real {f | f i = f j} ≤ kappa (y i) (y j)) := by
    rintro (S | i0)
    · by_cases hS : S.card = 2
      · obtain ⟨μ, hμ, h1, h2⟩ := source_pair e y hy S hS
        have hk : ∀ i, (if (supp e (y i)).card = 2 then (Sum.inl (supp e (y i)) : Finset (Fin d) ⊕ Fin m)
            else Sum.inr i) = Sum.inl S → supp e (y i) = S := by
          intro i hi
          split_ifs at hi
          exact Sum.inl.inj hi
        exact ⟨μ, hμ, fun i hi => h1 i (hk i hi), fun i j _ hi hj => h2 i j (hk i hi) (hk j hj)⟩
      · have hk : ∀ i, (if (supp e (y i)).card = 2 then (Sum.inl (supp e (y i)) : Finset (Fin d) ⊕ Fin m)
            else Sum.inr i) ≠ Sum.inl S := by
          intro i hi
          split_ifs at hi with h2
          exact hS (Sum.inl.inj hi ▸ h2)
        obtain ⟨μ, hμ, -⟩ := source_single (N := m) e (hy ⟨0, hm⟩)
        exact ⟨μ, hμ, fun i hi => absurd hi (hk i), fun i j _ hi => absurd hi (hk i)⟩
    · obtain ⟨μ, hμ, h1⟩ := source_single (N := m) e (hy i0)
      have hk : ∀ i, (if (supp e (y i)).card = 2 then (Sum.inl (supp e (y i)) : Finset (Fin d) ⊕ Fin m)
            else Sum.inr i) = Sum.inr i0 → i = i0 := by
        intro i hi
        split_ifs at hi
        exact Sum.inr.inj hi
      refine ⟨μ, hμ, fun i hi b => ?_, fun i j hij hi hj => absurd ((hk i hi).trans (hk j hj).symm) hij⟩
      rw [← hk i hi] at h1
      exact h1 i b
  choose μ hμ h1 h2 using hsrc
  obtain ⟨P, hP, p1, p2, p3⟩ :=
    joint (fun i => if (supp e (y i)).card = 2 then Sum.inl (supp e (y i)) else Sum.inr i) μ
  refine ⟨P, hP, fun i b => (p1 i b).le.trans (h1 _ i rfl b), fun i j hij => ?_⟩
  by_cases hk : (if (supp e (y i)).card = 2 then (Sum.inl (supp e (y i)) : Finset (Fin d) ⊕ Fin m) else Sum.inr i)
      = (if (supp e (y j)).card = 2 then Sum.inl (supp e (y j)) else Sum.inr j)
  · exact (p2 i j hk).le.trans (h2 _ i j hij rfl hk.symm)
  · have hone : ∀ a b, a ∈ supp e (y i) → a ∈ supp e (y j) → b ∈ supp e (y i) → b ∈ supp e (y j) → a = b := by
      intro a b hai haj hbi hbj
      by_contra hab
      have hc : ({a, b} : Finset (Fin d)).card = 2 := Finset.card_pair hab
      have s1 : ({a, b} : Finset (Fin d)) ⊆ supp e (y i) := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> assumption
      have s2 : ({a, b} : Finset (Fin d)) ⊆ supp e (y j) := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> assumption
      have e1 : {a, b} = supp e (y i) := Finset.eq_of_subset_of_card_le s1 (by rw [hc]; exact hcard i)
      have e2 : {a, b} = supp e (y j) := Finset.eq_of_subset_of_card_le s2 (by rw [hc]; exact hcard j)
      apply hk
      rw [← e1, ← e2, if_pos hc, if_pos hc]
    refine (p3 i j hk).trans (le_trans (Finset.sum_le_sum fun b _ => ?_) (sum_kap_mul_le e (hy i) (hy j) hone))
    exact mul_le_mul (h1 _ i rfl b) (h1 _ j rfl b) MeasureTheory.measureReal_nonneg (kap_nonneg e _ _)

end LineAngles

/-! ## Comb -/

namespace LineAngles
open Finset Real

variable {d m : ℕ}

/-- Triangle inequality for the angles between lines. -/
lemma kappa_tri {x y z : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    1 - kappa x z ≤ (1 - kappa x y) + (1 - kappa y z) := by
  have hpi := pi_pos
  have sg : ∀ r : ℝ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * r = |r| := by
    intro r
    rcases le_total 0 r with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨s, hs, hs'⟩ := sg (inner ℝ x y)
  obtain ⟨s', ht, ht'⟩ := sg (inner ℝ y z)
  have n1 : ‖s • x‖ = 1 := by rcases hs with rfl | rfl <;> simp [hx]
  have n2 : ‖s' • z‖ = 1 := by rcases ht with rfl | rfl <;> simp [hz]
  have h := InnerProductGeometry.angle_le_angle_add_angle (s • x) y (s' • z)
  unfold InnerProductGeometry.angle at h
  rw [n1, n2, hy, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, hs', ht'] at h
  simp only [mul_one, div_one] at h
  have h2 : arccos |inner ℝ x z| ≤ arccos (s * (s' * inner ℝ x z)) := by
    refine antitone_arccos ?_
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp only [one_mul, neg_mul, neg_neg] <;>
      first | exact le_abs_self _ | exact neg_le_abs _
  have h3 := h2.trans h
  rw [arccos_eq, arccos_eq, arccos_eq, ← mul_add] at h3
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- The counting lemma for an arbitrary finite index set and ordered pairs. -/
lemma count' {Y : Type*} [Fintype Y] (g : Y → Fin d) :
    2 * (T d (Fintype.card Y) : ℝ) + Fintype.card Y ≤ ∑ x, ∑ y, (if g x = g y then (1 : ℝ) else 0) := by
  have σ := (Fintype.equivFin Y).symm
  have h1 := sum_all_eq (fun i j => if g (σ i) = g (σ j) then (1 : ℝ) else 0) (fun i j => by simp only [eq_comm])
  have h2 := count fun i => g (σ i)
  have h3 : ∑ i, ∑ j, (if g (σ i) = g (σ j) then (1 : ℝ) else 0) = ∑ x, ∑ y, (if g x = g y then (1 : ℝ) else 0) := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ]
  rw [h3] at h1
  simp only [if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  linarith

variable {X : Type*} [Fintype X]

/-- The number of special lines with label `b`. -/
noncomputable def nn (lab : X → Fin d) (b : Fin d) : ℝ := ∑ x, if lab x = b then (1 : ℝ) else 0

lemma sum_nn (lab : X → Fin d) (g : Fin d → ℝ) : ∑ b, nn lab b * g b = ∑ x, g (lab x) := by
  unfold nn
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by simp

/-- `1` for equal labels, `0` for different labels. -/
noncomputable def eqv (a b : Fin d) : ℝ := if a = b then 1 else 0

lemma eqv_comm (a b : Fin d) : eqv a b = eqv b a := by unfold eqv; simp only [eq_comm]

lemma count_split (lab : X → Fin d) (g : Fin m → Fin d) :
    2 * (T d (Fintype.card X + m) : ℝ) + ((Fintype.card X + m : ℕ) : ℝ)
      ≤ ∑ x, ∑ y, (if lab x = lab y then (1 : ℝ) else 0) + 2 * ∑ i, nn lab (g i)
        + ∑ i, ∑ j, (if g i = g j then (1 : ℝ) else 0) := by
  have h : 2 * (T d (Fintype.card (X ⊕ Fin m)) : ℝ) + Fintype.card (X ⊕ Fin m)
      ≤ ∑ x, ∑ y, eqv (Sum.elim lab g x) (Sum.elim lab g y) := count' (Sum.elim lab g)
  rw [Fintype.card_sum, Fintype.card_fin] at h
  change _ ≤ ∑ x, ∑ y, eqv (lab x) (lab y) + 2 * ∑ i, ∑ x, eqv (lab x) (g i) + ∑ i, ∑ j, eqv (g i) (g j)
  refine h.trans (le_of_eq ?_)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  have e1 : ∑ x, ∑ i, eqv (lab x) (g i) = ∑ i, ∑ x, eqv (lab x) (g i) := Finset.sum_comm
  have e2 : ∑ i, ∑ x, eqv (g i) (lab x) = ∑ i, ∑ x, eqv (lab x) (g i) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => eqv_comm _ _
  rw [e1, e2]; ring

lemma offdiag (δ : Fin m → ℝ) :
    ∑ i, ∑ j, (if i = j then 0 else δ i + δ j) = 2 * (((m : ℝ) - 1) * ∑ i, δ i) := by
  have h : ∀ i j, (if i = j then 0 else δ i + δ j) = (δ i + δ j) - (if i = j then 2 * δ i else 0) := by
    intro i j
    split_ifs with h
    · subst h; ring
    · ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
  ring

/-- Arithmetic of one further line: `k` label probabilities of the projection, `τ` the numbers `kap e t`. -/
lemma line_cost {k τ n : Fin d → ℝ} {K : Fin d → Fin d → ℝ} {D M : ℝ} (hM : 0 ≤ M) (hn : ∀ b, 7 / 2 * M ≤ n b)
    (hK1 : ∀ b, ∑ c, K b c = 1) (hk1 : ∑ b, k b = 1) (hc : ∀ c, ∑ b, k b * K b c ≤ τ c)
    (hD : D + ∑ b, k b * (1 - K b b) ≤ 7 / 2 * (∑ b, τ b - 1)) :
    ∑ b, k b * ∑ c, K b c * (n c + M * (if c = b then 0 else 1)) + M * D ≤ ∑ c, n c * τ c := by
  have e0 : ∀ b, ∑ c, K b c * (if c = b then (0 : ℝ) else 1) = 1 - K b b := by
    intro b
    have : ∀ c, K b c * (if c = b then (0 : ℝ) else 1) = K b c - (if c = b then K b c else 0) := by
      intro c; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, hK1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e1 : ∑ b, k b * ∑ c, K b c * (n c + M * (if c = b then 0 else 1))
      = ∑ c, n c * (∑ b, k b * K b c) + M * ∑ b, k b * (1 - K b b) := by
    have : ∀ b, ∑ c, K b c * (n c + M * (if c = b then 0 else 1)) = ∑ c, K b c * n c + M * (1 - K b b) := by
      intro b
      rw [← e0 b, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [Finset.sum_congr rfl fun b _ => by rw [this b]]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∑ c, ∑ b, k b * K b c = 1 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hK1, mul_one, hk1]
  have e3 : 7 / 2 * M * (∑ c, τ c - 1) ≤ ∑ c, n c * τ c - ∑ c, n c * (∑ b, k b * K b c) := by
    rw [← e2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (hn c) (by linarith [hc c])
  have e4 := mul_le_mul_of_nonneg_left hD hM
  rw [e1]
  linarith

/-- The combinatorial core of Theorem 4', all further lines arbitrary. -/
theorem main_many (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lab : X → Fin d)
    (t : Fin m → EuclideanSpace ℝ (Fin d)) (ht : ∀ i, ‖t i‖ = 1) (hn : ∀ b, 7 / 2 * ((m : ℝ) - 1) ≤ nn lab b) :
    2 * (T d (Fintype.card X + m) : ℝ) + ((Fintype.card X + m : ℕ) : ℝ)
      ≤ ∑ x, ∑ y, (if lab x = lab y then (1 : ℝ) else 0) + 2 * ∑ i, ∑ x, kap e (t i) (lab x)
        + ∑ i, ∑ j, kappa (t i) (t j) := by
  classical
  choose y K hy hab hK0 hK1 hk1 hc hD using fun i => line e (ht i)
  obtain ⟨P, hP, p1, p2⟩ := labels e y hy hab
  set C : ℝ := 2 * (T d (Fintype.card X + m) : ℝ) + ((Fintype.card X + m : ℕ) : ℝ)
    - ∑ x, ∑ y, (if lab x = lab y then (1 : ℝ) else 0) with hC
  set G : Fin m → Fin d → ℝ := fun i b =>
    ∑ c, K i b c * (nn lab c + ((m : ℝ) - 1) * (if c = b then 0 else 1)) with hG
  have hm1 : ∀ _ : Fin m, 0 ≤ (m : ℝ) - 1 := by
    intro i
    have : 1 ≤ m := i.pos
    have : (1 : ℝ) ≤ m := by exact_mod_cast this
    linarith
  have hnn0 : ∀ b, 0 ≤ nn lab b := fun b => Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
  have hG0 : ∀ i b, 0 ≤ G i b := by
    intro i b
    refine Finset.sum_nonneg fun c _ => mul_nonneg (hK0 i b c) (add_nonneg (hnn0 c) (mul_nonneg (hm1 i) ?_))
    split_ifs <;> norm_num
  -- for all labels of the projections
  have hstep : ∀ f : Fin m → Fin d, C ≤ ∑ i, ∑ j, (if f i = f j then (1 : ℝ) else 0) + 2 * ∑ i, G i (f i) := by
    intro f
    have hex : ∀ i, ∃ c, nn lab c + ((m : ℝ) - 1) * (if c = f i then 0 else 1) ≤ G i (f i) := by
      intro i
      by_contra hcon
      push Not at hcon
      have h1 : ∑ c, K i (f i) c * G i (f i) < ∑ c, K i (f i) c
          * (nn lab c + ((m : ℝ) - 1) * (if c = f i then 0 else 1)) := by
        obtain ⟨c0, -, hc0⟩ : ∃ c ∈ (univ : Finset (Fin d)), 0 < K i (f i) c := by
          refine Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (g := fun c => K i (f i) c) ?_
          rw [hK1]; simp
        exact Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hcon c).le (hK0 i _ c))
          ⟨c0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hcon c0) hc0⟩
      rw [← Finset.sum_mul, hK1, one_mul] at h1
      exact lt_irrefl _ h1
    choose g hg using hex
    have h1 := count_split lab g
    have h2 : ∑ i, ∑ j, (if g i = g j then (1 : ℝ) else 0) ≤ ∑ i, ∑ j, (if f i = f j then (1 : ℝ) else 0)
        + 2 * (((m : ℝ) - 1) * ∑ i, (if g i = f i then (0 : ℝ) else 1)) := by
      rw [← offdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij]
        have a1 : (if g i = g j then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have a2 : (0 : ℝ) ≤ (if f i = f j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        by_cases h1 : g i = f i
        · by_cases h2 : g j = f j
          · rw [h1, h2]; simp
          · rw [if_pos h1, if_neg h2]; linarith
        · by_cases h2 : g j = f j
          · rw [if_neg h1, if_pos h2]; linarith
          · rw [if_neg h1, if_neg h2]; linarith
    have h3 : ∑ i, nn lab (g i) + ((m : ℝ) - 1) * ∑ i, (if g i = f i then (0 : ℝ) else 1) ≤ ∑ i, G i (f i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hg i
    linarith
  have havg := average P C G hstep
  -- the label costs
  have h4 : ∑ i, ∑ b, P.real {f | f i = b} * G i b + ((m : ℝ) - 1) * ∑ i, (1 - kappa (t i) (y i))
      ≤ ∑ i, ∑ x, kap e (t i) (lab x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have a1 : ∑ b, P.real {f | f i = b} * G i b ≤ ∑ b, kap e (y i) b * G i b :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (p1 i b) (hG0 i b)
    have a2 := line_cost (hm1 i) hn (hK1 i) (hk1 i) (hc i) (hD i)
    rw [sum_nn] at a2
    linarith
  -- the pairs of further lines
  have h5 : ∑ i, ∑ j, P.real {f | f i = f j} ≤ ∑ i, ∑ j, kappa (t i) (t j)
      + 2 * (((m : ℝ) - 1) * ∑ i, (1 - kappa (t i) (y i))) := by
    rw [← offdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, kappa_self (ht i), add_zero]
      exact MeasureTheory.measureReal_le_one
    · rw [if_neg hij]
      have b1 := p2 i j hij
      have b2 := kappa_tri (ht i) (hy i) (ht j)
      have b3 := kappa_tri (hy i) (hy j) (ht j)
      rw [kappa_comm (y j) (t j)] at b3
      linarith
  linarith

/-- The combinatorial core of Theorem 4', all further lines equal. -/
theorem main_same (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (lab : X → Fin d)
    (t : Fin m → EuclideanSpace ℝ (Fin d)) (ht : ∀ i, ‖t i‖ = 1) (hs : ∀ i j, SameLine (t i) (t j)) :
    2 * (T d (Fintype.card X + m) : ℝ) + ((Fintype.card X + m : ℕ) : ℝ)
      ≤ ∑ x, ∑ y, (if lab x = lab y then (1 : ℝ) else 0) + 2 * ∑ i, ∑ x, kap e (t i) (lab x)
        + ∑ i, ∑ j, kappa (t i) (t j) := by
  classical
  have hone : ∀ i j, kappa (t i) (t j) = 1 := by
    intro i j
    rcases hs i j with h | h
    · rw [h, kappa_self (ht j)]
    · rw [h]
      have := kappa_self (ht j)
      unfold kappa at this ⊢
      rwa [inner_neg_left, abs_neg]
  have hex : ∃ g : Fin m → Fin d, (∀ i j, g i = g j) ∧ ∀ i, nn lab (g i) ≤ ∑ x, kap e (t i) (lab x) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have hne : Nonempty (Fin d) := by
      by_contra hcon
      rw [not_nonempty_iff] at hcon
      have := one_le_sum_kap e (ht ⟨0, hm⟩)
      simp at this
      linarith
    obtain ⟨c, hc⟩ := Finite.exists_min (nn lab)
    refine ⟨fun _ => c, fun _ _ => rfl, fun i => ?_⟩
    rw [← sum_nn lab (kap e (t i))]
    have h0 : 0 ≤ nn lab c := Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
    calc nn lab c ≤ nn lab c * ∑ b, kap e (t i) b := le_mul_of_one_le_right h0 (one_le_sum_kap e (ht i))
      _ = ∑ b, nn lab c * kap e (t i) b := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hc b) (kap_nonneg e _ b)
  obtain ⟨g, hg1, hg2⟩ := hex
  have h1 := count_split lab g
  have h2 : ∑ i, ∑ j, (if g i = g j then (1 : ℝ) else 0) = ∑ i, ∑ j, kappa (t i) (t j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [if_pos (hg1 i j), hone]
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => hg2 i
  linarith

end LineAngles

/-! ## Geo -/

namespace LineAngles
open Finset Real

variable {d m : ℕ}

lemma span_part {n : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdim : Module.finrank ℝ W = n)
    {u : Fin n → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u) (huW : ∀ a, u a ∈ W) :
    Submodule.span ℝ (Set.range u) = W :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 huW))
    (by rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin, hdim])

/-- Lemma 1 inside a part `W`. -/
lemma one_le_part {n : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdim : Module.finrank ℝ W = n)
    {u : Fin n → EuclideanSpace ℝ (Fin d)} (hu : Orthonormal ℝ u) (huW : ∀ a, u a ∈ W)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ W) (hz1 : ‖z‖ = 1) : 1 ≤ ∑ a, kappa z (u a) := by
  have hpi := pi_pos
  rw [← span_part hdim hu huW] at hz
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
  have h1 : ∀ a, inner ℝ (u a) z = c a := by
    intro a
    rw [← hc]
    exact hu.inner_right_fintype c a
  have h2 : ∑ a, (inner ℝ z (u a)) ^ 2 = 1 := by
    have e1 : inner ℝ z z = ∑ a, c a * inner ℝ (u a) z := by
      calc inner ℝ z z = inner ℝ (∑ a, c a • u a) z := by rw [hc]
        _ = _ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun a _ => real_inner_smul_left _ _ _
    rw [real_inner_self_eq_norm_sq, hz1, one_pow] at e1
    rw [e1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_comm, h1, sq]
  have h := arcsin_sqrt_sum_le univ (fun a => inner ℝ z (u a)) h2.le
  simp only [h2, Real.sqrt_one, arcsin_one] at h
  unfold kappa
  rw [← Finset.mul_sum]
  calc (1 : ℝ) = 2 / π * (π / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- Theorem 4'. -/
theorem geo {ι : Type*} [Fintype ι] [DecidableEq ι] (W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d))) (n q : ι → ℕ)
    (hdim : ∀ s, Module.finrank ℝ (W s) = n s) (horth : ∀ s s', s ≠ s' → W s ⟂ W s') (hsup : ⨆ s, W s = ⊤)
    (b : ∀ s, Fin (q s) → Fin (n s) → EuclideanSpace ℝ (Fin d)) (hb : ∀ s k, Orthonormal ℝ (b s k))
    (hbW : ∀ s k a, b s k a ∈ W s) (t : Fin m → EuclideanSpace ℝ (Fin d)) (ht : ∀ i, ‖t i‖ = 1)
    (h : (∀ i j, SameLine (t i) (t j)) ∨ ∀ s, 7 * (m - 1) ≤ 2 * q s) {N : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (σ : Fin N ≃ (Σ s, Fin (q s) × Fin (n s)) ⊕ Fin m)
    (hv : ∀ i, v i = Sum.elim (fun x : Σ s, Fin (q s) × Fin (n s) => b x.1 x.2.1 x.2.2) t (σ i)) :
    angleSum v ≤ maxAngleSum d N := by
  classical
  -- in every part the basis that is cheapest for the further lines
  have hF : ∀ s, ∃ F : Fin (n s) → EuclideanSpace ℝ (Fin d), Orthonormal ℝ F ∧ (∀ a, F a ∈ W s) ∧
      ∀ k, ∑ i, ∑ a, kappa (t i) (F a) ≤ ∑ i, ∑ a, kappa (t i) (b s k a) := by
    intro s
    rcases Nat.eq_zero_or_pos (q s) with h0 | h0
    · let B := (stdOrthonormalBasis ℝ (W s)).reindex (finCongr (hdim s))
      exact ⟨fun a => (B a : EuclideanSpace ℝ (Fin d)), B.orthonormal.comp_linearIsometry (W s).subtypeₗᵢ,
        fun a => (B a).2, fun k => absurd k.2 (by omega)⟩
    · haveI : Nonempty (Fin (q s)) := ⟨⟨0, h0⟩⟩
      obtain ⟨k0, hk0⟩ := Finite.exists_min fun k => ∑ i, ∑ a, kappa (t i) (b s k a)
      exact ⟨b s k0, hb s k0, hbW s k0, hk0⟩
  choose F hFo hFW hFmin using hF
  set Φ : (Σ s, Fin (n s)) → EuclideanSpace ℝ (Fin d) := fun x => F x.1 x.2 with hΦd
  have hΦ : Orthonormal ℝ Φ := by
    rw [orthonormal_iff_ite]
    rintro ⟨s, a⟩ ⟨s', a'⟩
    by_cases hs : s = s'
    · subst hs
      have := orthonormal_iff_ite.1 (hFo s) a a'
      simp only [hΦd]
      rw [this]
      by_cases ha : a = a' <;> simp [ha]
    · rw [if_neg fun h => hs (congrArg Sigma.fst h)]
      exact Submodule.isOrtho_iff_inner_eq.1 (horth s s' hs) _ (hFW s a) _ (hFW s' a')
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range Φ) := by
    rw [← hsup, iSup_le_iff]
    intro s
    rw [← span_part (hdim s) (hFo s) (hFW s)]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨s, a⟩, rfl⟩
  set B := OrthonormalBasis.mk hΦ hsp with hB
  have hcard : Fintype.card (Σ s, Fin (n s)) = d := by
    rw [← Module.finrank_eq_card_basis B.toBasis, finrank_euclideanSpace_fin]
  set ψ := Fintype.equivFinOfCardEq hcard with hψ
  set e := B.reindex ψ with he'
  have he : ∀ x, e (ψ x) = Φ x := by
    intro x
    rw [he', OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply, hB, OrthonormalBasis.coe_mk]
  set lab : (Σ s, Fin (q s) × Fin (n s)) → Fin d := fun x => ψ ⟨x.1, x.2.2⟩ with hlab
  set w : (Σ s, Fin (q s) × Fin (n s)) → EuclideanSpace ℝ (Fin d) := fun x => b x.1 x.2.1 x.2.2 with hw
  have hw1 : ∀ x, ‖w x‖ = 1 := fun x => (hb x.1 x.2.1).1 x.2.2
  -- pairs of special lines
  have hAA : ∑ x, ∑ y, (if lab x = lab y then (1 : ℝ) else 0) ≤ ∑ x, ∑ y, kappa (w x) (w y) := by
    refine Finset.sum_le_sum fun x _ => ?_
    obtain ⟨s, k, a⟩ := x
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_le_sum fun s' _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun k' _ => ?_
    by_cases hs : s = s'
    · subst hs
      refine le_trans (le_of_eq ?_) (one_le_part (hdim s) (hb s k') (hbW s k') (hbW s k a) ((hb s k).1 a))
      simp [hlab]
    · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun a' _ => kappa_nonneg _ _)
      refine Finset.sum_eq_zero fun a' _ => if_neg fun h => hs ?_
      exact congrArg Sigma.fst (ψ.injective h)
  -- pairs of a special and a further line
  have hAt : ∑ i, ∑ x, kap e (t i) (lab x) ≤ ∑ i, ∑ x, kappa (t i) (w x) := by
    have e1 : ∀ i x, kap e (t i) (lab x) = kappa (t i) (F x.1 x.2.2) := by
      intro i x
      rw [kappa_comm]
      change kappa (e (ψ ⟨x.1, x.2.2⟩)) (t i) = _
      rw [he]
    simp only [e1]
    rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (Fin m)))]
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (Fin (n s))))]
    exact hFmin s k
  -- both cases
  have hmain : 2 * (T d (Fintype.card (Σ s, Fin (q s) × Fin (n s)) + m) : ℝ)
      + ((Fintype.card (Σ s, Fin (q s) × Fin (n s)) + m : ℕ) : ℝ)
      ≤ ∑ x, ∑ y, (if lab x = lab y then (1 : ℝ) else 0) + 2 * ∑ i, ∑ x, kap e (t i) (lab x)
        + ∑ i, ∑ j, kappa (t i) (t j) := by
    rcases h with h | h
    · exact main_same e lab t ht h
    · refine main_many e lab t ht fun c => ?_
      obtain ⟨⟨s, a⟩, rfl⟩ := ψ.surjective c
      have h1 : (q s : ℝ) ≤ nn lab (ψ ⟨s, a⟩) := by
        unfold nn
        rw [Fintype.sum_sigma]
        have h2 : (q s : ℝ) = ∑ y : Fin (q s) × Fin (n s), if lab ⟨s, y⟩ = ψ ⟨s, a⟩ then (1 : ℝ) else 0 := by
          rw [Fintype.sum_prod_type]
          simp [hlab]
        rw [h2]
        exact Finset.single_le_sum
          (f := fun s' => ∑ y : Fin (q s') × Fin (n s'), if lab ⟨s', y⟩ = ψ ⟨s, a⟩ then (1 : ℝ) else 0)
          (fun s' _ => Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num) (Finset.mem_univ s)
      have h2 : 7 * m ≤ 2 * q s + 7 := by have := h s; omega
      have h3 : 7 * (m : ℝ) ≤ 2 * q s + 7 := by exact_mod_cast h2
      linarith
  have hN : N = Fintype.card (Σ s, Fin (q s) × Fin (n s)) + m := by
    have := Fintype.card_congr σ
    rwa [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin] at this
  have hu : ∀ y, ‖Sum.elim w t y‖ = 1 := by
    rintro (x | i)
    · exact hw1 x
    · exact ht i
  rw [bound_iff (Sum.elim w t) hu v σ hv]
  have e2 : ∑ x, ∑ y, kappa (Sum.elim w t x) (Sum.elim w t y)
      = ∑ x, ∑ y, kappa (w x) (w y) + 2 * ∑ i, ∑ x, kappa (t i) (w x) + ∑ i, ∑ j, kappa (t i) (t j) := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
    have : ∑ x, ∑ i, kappa (w x) (t i) = ∑ i, ∑ x, kappa (t i) (w x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => kappa_comm _ _
    rw [this]; ring
  rw [e2, hN]
  linarith

/-- One orthonormal basis with multiplicities, and further lines. -/
theorem multiplicities (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (n : Fin d → ℕ)
    (t : Fin m → EuclideanSpace ℝ (Fin d)) (ht : ∀ i, ‖t i‖ = 1)
    (h : (∀ i j, SameLine (t i) (t j)) ∨ ∀ a, 7 * (m - 1) ≤ 2 * n a) {N : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (σ : Fin N ≃ (Σ a, Fin (n a)) ⊕ Fin m)
    (hv : ∀ i, v i = Sum.elim (fun x : Σ a, Fin (n a) => e x.1) t (σ i)) : angleSum v ≤ maxAngleSum d N := by
  refine geo (fun a => Submodule.span ℝ {e a}) (fun _ => 1) n
    (fun a => finrank_span_singleton (e.orthonormal.ne_zero a)) ?_ ?_ (fun a _ _ => e a) ?_
    (fun a _ _ => Submodule.mem_span_singleton_self _) t ht h v
    (σ.trans (Equiv.sumCongr (Equiv.sigmaCongrRight fun a => (Equiv.prodUnique (Fin (n a)) (Fin 1)).symm)
      (Equiv.refl _))) ?_
  · intro a a' haa
    rw [Submodule.isOrtho_span]
    rintro x hx y hy
    rw [Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
    exact e.orthonormal.2 haa
  · rw [← Submodule.span_range_eq_iSup, ← e.coe_toBasis, e.toBasis.span_eq]
  · intro a k
    exact ⟨fun _ => e.norm_eq_one a, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  · intro i
    rw [hv i, Equiv.trans_apply]
    rcases σ i with x | j <;> rfl

/-- The original wording: planes with orthogonal pairs, lines with copies, further lines. -/
theorem planes_lines {r c : ℕ} (E : Fin r → Submodule ℝ (EuclideanSpace ℝ (Fin d))) (l : Fin c → EuclideanSpace ℝ (Fin d))
    (q : Fin r → ℕ) (n : Fin c → ℕ) (hE : ∀ i, Module.finrank ℝ (E i) = 2) (hEE : ∀ i i', i ≠ i' → E i ⟂ E i')
    (hEl : ∀ i j, l j ∈ (E i)ᗮ) (hl : Orthonormal ℝ l) (hsup : (⨆ i, E i) ⊔ Submodule.span ℝ (Set.range l) = ⊤)
    (p : ∀ i, Fin (q i) → Fin 2 → EuclideanSpace ℝ (Fin d)) (hp : ∀ i k, Orthonormal ℝ (p i k))
    (hpE : ∀ i k a, p i k a ∈ E i) (t : Fin m → EuclideanSpace ℝ (Fin d)) (ht : ∀ i, ‖t i‖ = 1)
    (h : (∀ i j, SameLine (t i) (t j)) ∨ ((∀ i, 7 * (m - 1) ≤ 2 * q i) ∧ ∀ j, 7 * (m - 1) ≤ 2 * n j)) {N : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (σ : Fin N ≃ ((Σ i, Fin (q i) × Fin 2) ⊕ (Σ j, Fin (n j))) ⊕ Fin m)
    (hv : ∀ i, v i = Sum.elim (Sum.elim (fun x : Σ i, Fin (q i) × Fin 2 => p x.1 x.2.1 x.2.2)
      (fun x : Σ j, Fin (n j) => l x.1)) t (σ i)) : angleSum v ≤ maxAngleSum d N := by
  let W : Fin r ⊕ Fin c → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Sum.elim E fun j => Submodule.span ℝ {l j}
  let dm : Fin r ⊕ Fin c → ℕ := Sum.elim (fun _ => 2) fun _ => 1
  let qq : Fin r ⊕ Fin c → ℕ := Sum.elim q n
  let b : ∀ s, Fin (qq s) → Fin (dm s) → EuclideanSpace ℝ (Fin d) := fun s =>
    match s with
    | Sum.inl i => p i
    | Sum.inr j => fun _ _ => l j
  let τ : ((Σ i, Fin (q i) × Fin 2) ⊕ (Σ j, Fin (n j))) ≃ (Σ s, Fin (qq s) × Fin (dm s)) :=
    { toFun := fun x => match x with
        | Sum.inl x => ⟨Sum.inl x.1, x.2⟩
        | Sum.inr x => ⟨Sum.inr x.1, (x.2, (0 : Fin 1))⟩
      invFun := fun x => match x with
        | ⟨Sum.inl i, y⟩ => Sum.inl ⟨i, y⟩
        | ⟨Sum.inr j, y⟩ => Sum.inr ⟨j, y.1⟩
      left_inv := by rintro (x | x) <;> rfl
      right_inv := by
        rintro ⟨i | j, y⟩
        · rfl
        · obtain ⟨k, a⟩ := y
          have : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          subst this
          rfl }
  refine geo W dm qq ?_ ?_ ?_ b ?_ ?_ t ht ?_ v (σ.trans (Equiv.sumCongr τ (Equiv.refl _))) ?_
  · rintro (i | j)
    · exact hE i
    · exact finrank_span_singleton (hl.ne_zero j)
  · have key : ∀ i j, E i ⟂ Submodule.span ℝ {l j} := by
      intro i j
      rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le, Submodule.span_singleton_le_iff_mem]
      exact hEl i j
    rintro (i | j) (i' | j') hne
    · exact hEE i i' fun h => hne (congrArg Sum.inl h)
    · exact key i j'
    · exact (key i' j).symm
    · change Submodule.span ℝ {l j} ⟂ Submodule.span ℝ {l j'}
      rw [Submodule.isOrtho_span]
      rintro x hx y hy
      rw [Set.mem_singleton_iff] at hx hy
      rw [hx, hy]
      exact hl.2 fun h => hne (congrArg Sum.inr h)
  · rw [iSup_sum, ← hsup, Submodule.span_range_eq_iSup]
    rfl
  · rintro (i | j) k
    · exact hp i k
    · exact ⟨fun _ => hl.1 j, fun i i' hi => absurd (Subsingleton.elim (α := Fin 1) i i') hi⟩
  · rintro (i | j) k a
    · exact hpE i k a
    · exact Submodule.mem_span_singleton_self _
  · rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rintro (i | j)
      · exact h1 i
      · exact h2 j
  · intro i
    rw [hv i, Equiv.trans_apply]
    rcases σ i with (x | x) | j <;> rfl

end LineAngles

/-! ## Proofs -/

namespace LineAngles
namespace Proofs

theorem addBases : AddBases := fun _d _M _q w b v σ hw hv h => add_bases w hw h b v σ hv

theorem basesAndFewLines : BasesAndFewLines := fun _d _m _q t b v σ hm ht hv => bases_and_few_lines hm t ht b v σ hv

theorem basesOfPartsAndFurtherLines : BasesOfPartsAndFurtherLines :=
  fun _d _N _r _m W n q b t v σ hdim horth hsup hb hbW ht hv h => geo W n q hdim horth hsup b hb hbW t ht h v σ hv

theorem multipleAxesAndFurtherLines : MultipleAxesAndFurtherLines :=
  fun _d _N _m e n t v σ ht hv h => multiplicities e n t ht h v σ hv

theorem planesLinesAndFurtherLines : PlanesLinesAndFurtherLines :=
  fun _d _N _r _c _m E l q n p t v σ hE hEE hEl hl hsup hp hpE ht hv h =>
    planes_lines E l q n hE hEE hEl hl hsup p hp hpE t ht h v σ hv

end Proofs
end LineAngles

#print axioms LineAngles.Proofs.addBases
#print axioms LineAngles.Proofs.basesAndFewLines
#print axioms LineAngles.Proofs.basesOfPartsAndFurtherLines
#print axioms LineAngles.Proofs.multipleAxesAndFurtherLines
#print axioms LineAngles.Proofs.planesLinesAndFurtherLines
