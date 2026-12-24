import Mathlib

/-!
# Sums of angles between lines through the origin

L. Fejes Toth asked for the largest possible sum of the angles between `N` lines through the origin of `ℝ^d`.  The
conjectured answer: take the `d` axes of an orthonormal basis and repeat them as evenly as possible.  This file states
that the conjectured bound holds for several families of lines, for every `d` and every `N`.

A line is given by a unit vector `v`; the vectors `v` and `-v` give the same line.  Lines may be repeated.
The angle between the lines of `x` and `y` is `arccos |⟪x, y⟫|`, a number between `0` and `π/2`.

This part contains only definitions and statements.  Every statement is a `Prop` with a name; the proofs are the theorems
`LineAngles.Proofs.…` at the end of `Final.lean`.
-/

namespace LineAngles

/-- The sum of the angles over all pairs `i < j` of the list `v 0, …, v (N-1)`. -/
noncomputable def angleSum {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, Real.arccos |inner ℝ (v i) (v j)|

/-- `d * k * (k-1) / 2 + r * k` with `k = N / d` (rounded down) and `r = N % d`.  This is the number of pairs of equal
lines if `N` lines are spread as evenly as possible over `d` different lines. -/
def T (d N : ℕ) : ℕ := d * (N / d).choose 2 + (N % d) * (N / d)

/-- The conjectured maximum: a right angle for every pair of different axes.  See `BoundIsAttained`. -/
noncomputable def maxAngleSum (d N : ℕ) : ℝ := Real.pi / 2 * ((N.choose 2 : ℝ) - (T d N : ℝ))

/-- The unit vectors `x` and `y` give the same line. -/
def SameLine {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : Prop := x = y ∨ x = -y

/-- A set `G` of unit vectors is *good* if the conjectured bound holds for all finite lists of lines from `G`. -/
def Good {d : ℕ} (G : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (M : ℕ) (w : Fin M → EuclideanSpace ℝ (Fin d)), (∀ i, ‖w i‖ = 1) → (∀ i, w i ∈ G) →
    angleSum w ≤ maxAngleSum d M

/-- The conjecture in dimension `d`, for every number of lines. -/
def Conjecture (d : ℕ) : Prop := Good (Set.univ : Set (EuclideanSpace ℝ (Fin d)))

/-! ## The bound is the value of the repeated basis -/

/-- For every orthonormal basis `e` the lines `e (i mod d)`, `i = 0, …, N-1`, have the angle sum `maxAngleSum d N`. -/
def BoundIsAttained : Prop :=
  ∀ (d N : ℕ) (hd : 0 < d) (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
    angleSum (fun i : Fin N => e ⟨i % d, Nat.mod_lt _ hd⟩) = maxAngleSum d N

/-! ## Good sets of lines -/

/-- **Corollary 4.3** (known, B. Stone).  The lines in the coordinate planes of an orthonormal basis form a good set. -/
def CoordinatePlanes : Prop :=
  ∀ (d : ℕ) (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
    Good {y | ∃ a b, y ∈ Submodule.span ℝ {e a, e b}}

/-- **Corollary 4.8**, dimension 4.  The lines in the cone `x₀ x₃ = x₁ x₂` of `ℝ⁴` form a good set. -/
def ProductCone : Prop := Good {y : EuclideanSpace ℝ (Fin 4) | y 0 * y 3 = y 1 * y 2}

/-! ## Splitting the lines -/

/-- **Theorem 5.**  Let `G` be a good set.  Let every `v i` be the sum of pairwise orthogonal vectors `x i m`, each of
them zero or a multiple of a vector of `G`.  Suppose that for all `i < j` the vectors `v i` and `v j` give the same line,
or no two of the numbers `⟪x i m, x j n⟫` (all `m`, `n`) have opposite signs.  Then the bound holds. -/
def Theorem5 : Prop :=
  ∀ (d N : ℕ) (G : Set (EuclideanSpace ℝ (Fin d))) (ι : Type) [Fintype ι]
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin N → ι → EuclideanSpace ℝ (Fin d)),
    Good G →
    (∀ i, ‖v i‖ = 1) →
    (∀ i, v i = ∑ m, x i m) →
    (∀ i m n, m ≠ n → inner ℝ (x i m) (x i n) = 0) →
    (∀ i m, x i m = 0 ∨ ∃ y ∈ G, ∃ c : ℝ, ‖y‖ = 1 ∧ x i m = c • y) →
    (∀ i j, i < j → SameLine (v i) (v j) ∨
      (∀ m n, 0 ≤ inner ℝ (x i m) (x j n)) ∨ (∀ m n, inner ℝ (x i m) (x j n) ≤ 0)) →
    angleSum v ≤ maxAngleSum d N

/-- **Corollary 4.4.**  All coordinates in some orthonormal basis are nonnegative. -/
def NonnegativeCoordinates : Prop :=
  ∀ (d N : ℕ) (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin N → EuclideanSpace ℝ (Fin d)),
    (∀ i, ‖v i‖ = 1) → (∀ i a, 0 ≤ inner ℝ (e a) (v i)) →
    angleSum v ≤ maxAngleSum d N

/-- **Corollary 4.5**, and its version for parts of larger dimension.  Let `W s` be pairwise orthogonal subspaces, each of
dimension at most two or of a dimension in which the conjecture holds.  Let `v i` be the sum of the vectors
`x i s ∈ W s`.  Suppose that for all `i < j` the vectors `v i` and `v j` give the same line, or no two of the numbers
`⟪x i s, x j s⟫` (all `s`) have opposite signs.  Then the bound holds. -/
def OrthogonalParts : Prop :=
  ∀ (d N : ℕ) (ι : Type) [Fintype ι] (W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin N → ι → EuclideanSpace ℝ (Fin d)),
    (∀ s s', s ≠ s' → ∀ y ∈ W s, ∀ z ∈ W s', inner ℝ y z = 0) →
    (∀ s, Module.finrank ℝ (W s) ≤ 2 ∨ Conjecture (Module.finrank ℝ (W s))) →
    (∀ i, ‖v i‖ = 1) → (∀ i s, x i s ∈ W s) → (∀ i, v i = ∑ s, x i s) →
    (∀ i j, i < j → SameLine (v i) (v j) ∨
      (∀ s, 0 ≤ inner ℝ (x i s) (x j s)) ∨ (∀ s, inner ℝ (x i s) (x j s) ≤ 0)) →
    angleSum v ≤ maxAngleSum d N

/-- **Corollary 4.5**, last sentence.  As in `OrthogonalParts` with parts of dimension at most two; any two different
lines have nonzero components in at most one common part. -/
def OneCommonPart : Prop :=
  ∀ (d N : ℕ) (ι : Type) [Fintype ι] (W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin N → ι → EuclideanSpace ℝ (Fin d)),
    (∀ s s', s ≠ s' → ∀ y ∈ W s, ∀ z ∈ W s', inner ℝ y z = 0) →
    (∀ s, Module.finrank ℝ (W s) ≤ 2) →
    (∀ i, ‖v i‖ = 1) → (∀ i s, x i s ∈ W s) → (∀ i, v i = ∑ s, x i s) →
    (∀ i j, i < j → SameLine (v i) (v j) ∨
      ∀ s s', x i s ≠ 0 → x j s ≠ 0 → x i s' ≠ 0 → x j s' ≠ 0 → s = s') →
    angleSum v ≤ maxAngleSum d N

/-- **Corollary 4.6.**  Any lines in pairwise orthogonal subspaces `E s` of dimension at most two, and any number of
copies of the line of one arbitrary vector `t`. -/
def PlanesAndOneLine : Prop :=
  ∀ (d N : ℕ) (ι : Type) (E : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) (v : Fin N → EuclideanSpace ℝ (Fin d)),
    (∀ s s', s ≠ s' → ∀ y ∈ E s, ∀ z ∈ E s', inner ℝ y z = 0) →
    (∀ s, Module.finrank ℝ (E s) ≤ 2) →
    (∀ i, ‖v i‖ = 1) →
    (∀ i, (∃ s, v i ∈ E s) ∨ SameLine (v i) t) →
    angleSum v ≤ maxAngleSum d N

/-- Two axes `a ≠ b` are joined for the entry `i` of the list `v` if some other line `v j` of the list has, like `v i`,
nonzero coordinates at `a` and at `b`. -/
def Joined {d N : ℕ} (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (a b : Fin d) : Prop :=
  a ≠ b ∧ ∃ j, ¬ SameLine (v i) (v j) ∧ inner ℝ (e a) (v i) ≠ 0 ∧ inner ℝ (e b) (v i) ≠ 0 ∧
    inner ℝ (e a) (v j) ≠ 0 ∧ inner ℝ (e b) (v j) ≠ 0

/-- **Corollary 4.7.**  For every entry of the list each axis is joined with at most one other axis. -/
def Blocks : Prop :=
  ∀ (d N : ℕ) (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin N → EuclideanSpace ℝ (Fin d)),
    (∀ i, ‖v i‖ = 1) →
    (∀ i a b c, Joined e v i a b → Joined e v i a c → b = c) →
    angleSum v ≤ maxAngleSum d N

/-- **Corollary 4.9.**  If the conjecture holds in dimension 3 (this is a hypothesis here), then the bound holds for all
lists of unit vectors of `ℝ⁴` with `⟪e, v i⟫ ≥ 0` for a unit vector `e`, and with
`⟪v i, v j⟫ ≥ ⟪e, v i⟫ ⟪e, v j⟫` whenever `⟪e, v i⟫` and `⟪e, v j⟫` are positive. -/
def AroundAnAxis : Prop :=
  Conjecture 3 →
  ∀ (N : ℕ) (e : EuclideanSpace ℝ (Fin 4)) (v : Fin N → EuclideanSpace ℝ (Fin 4)),
    ‖e‖ = 1 → (∀ i, ‖v i‖ = 1) → (∀ i, 0 ≤ inner ℝ e (v i)) →
    (∀ i j, i < j → 0 < inner ℝ e (v i) → 0 < inner ℝ e (v j) →
      inner ℝ e (v i) * inner ℝ e (v j) ≤ inner ℝ (v i) (v j)) →
    angleSum v ≤ maxAngleSum 4 N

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

/-- The averaging step.  Every key `k` has its own random source, a probability measure `μ k` on the finite set of all
label vectors `Fin N → Fin d`; the sources are independent; the label of `i` is `w (key i) i`.  If `A i j` is an upper
bound for the probability that `i` and `j` get equal labels, then the sum of `A` is at least `T d N`. -/
lemma averaging {N d : ℕ} {K : Type*} [Fintype K] (key : Fin N → K)
    (μ : K → Measure (Fin N → Fin d)) [∀ k, IsProbabilityMeasure (μ k)] (A : Fin N → Fin N → ℝ)
    (h : ∀ i j, i < j → 1 ≤ A i j ∨
      (key i = key j ∧ (μ (key i)).real {f | f i = f j} ≤ A i j) ∨
      (key i ≠ key j ∧ ∑ b, (μ (key i)).real {f | f i = b} * (μ (key j)).real {f | f j = b} ≤ A i j)) :
    (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, A i j := by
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
  -- each pair
  have hpair : ∀ i j, i < j → P.real {w | w (key i) i = w (key j) j} ≤ A i j := by
    intro i j hij
    rcases h i j hij with h | ⟨hk, h⟩ | ⟨hk, h⟩
    · exact measureReal_le_one.trans h
    · have : {w : K → Fin N → Fin d | w (key i) i = w (key j) j}
          = (fun w => w (key i)) ⁻¹' {f | f i = f j} := by
        ext w; simp [hk]
      rw [this, hev]
      exact h
    · refine le_trans ?_ h
      have hU : {w : K → Fin N → Fin d | w (key i) i = w (key j) j}
          = ⋃ b : Fin d, ((fun w => w (key i)) ⁻¹' {f | f i = b} ∩ (fun w => w (key j)) ⁻¹' {f | f j = b}) := by
        ext w
        simp [eq_comm]
      rw [hU]
      refine (measureReal_iUnion_fintype_le _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun b _ => ?_
      have := (hind.indepFun hk).measure_inter_preimage_eq_mul {f | f i = b} {f | f j = b} (hms' _) (hms' _)
      rw [← hev (key i), ← hev (key j)]
      simp only [Measure.real]
      rw [this, ENNReal.toReal_mul]
  -- averaging
  have hint : ∀ s : Set (K → Fin N → Fin d), Integrable (s.indicator (1 : (K → Fin N → Fin d) → ℝ)) P :=
    fun s => Integrable.of_finite
  have hI : ∫ w, ∑ i, ∑ j ∈ Ioi i, ({w | w (key i) i = w (key j) j} : Set (K → Fin N → Fin d)).indicator
        (1 : (K → Fin N → Fin d) → ℝ) w ∂P
      = ∑ i, ∑ j ∈ Ioi i, P.real {w | w (key i) i = w (key j) j} := by
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => hint _]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_indicator_one (hms _)
  calc (T d N : ℝ) = ∫ _w, (T d N : ℝ) ∂P := by simp
    _ ≤ ∫ w, ∑ i, ∑ j ∈ Ioi i, ({w | w (key i) i = w (key j) j} : Set (K → Fin N → Fin d)).indicator
        (1 : (K → Fin N → Fin d) → ℝ) w ∂P := by
        refine integral_mono (integrable_const _)
          (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hint _) fun w => ?_
        refine (count fun i => w (key i) i).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [Set.indicator_apply]
    _ = _ := hI
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpair i j (Finset.mem_Ioi.1 hj)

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

/-- Theorem 5 in the language of supports. -/
theorem core (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (h : ∀ i j, i < j → (v i = v j ∨ v i = -v j) ∨
      (∀ a b, a ∈ supp e (v i) → a ∈ supp e (v j) → b ∈ supp e (v i) → b ∈ supp e (v j) → a = b) ∨
      (∃ S : Finset (Fin d), S.card ≤ 2 ∧ supp e (v i) ⊆ S ∧ supp e (v j) ⊆ S)) :
    (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  classical
  have hpi := pi_pos
  -- one source for every key
  have hsrc : ∀ k : Finset (Fin d) ⊕ Fin N, ∃ μ : MeasureTheory.Measure (Fin N → Fin d),
      (0 < N → MeasureTheory.IsProbabilityMeasure μ) ∧
      (∀ i, (if (supp e (v i)).card = 2 then Sum.inl (supp e (v i)) else Sum.inr i) = k →
        ∀ b, μ.real {f | f i = b} ≤ kap e (v i) b) ∧
      (∀ i j, i ≠ j → (if (supp e (v i)).card = 2 then Sum.inl (supp e (v i)) else Sum.inr i) = k →
        (if (supp e (v j)).card = 2 then Sum.inl (supp e (v j)) else Sum.inr j) = k →
        μ.real {f | f i = f j} ≤ kappa (v i) (v j)) := by
    rintro (S | i0)
    · by_cases hS : S.card = 2
      · obtain ⟨μ, hμ, h1, h2⟩ := source_pair e v hv S hS
        have hk : ∀ i, (if (supp e (v i)).card = 2 then (Sum.inl (supp e (v i)) : Finset (Fin d) ⊕ Fin N)
            else Sum.inr i) = Sum.inl S → supp e (v i) = S := by
          intro i hi
          split_ifs at hi
          exact Sum.inl.inj hi
        exact ⟨μ, fun _ => hμ, fun i hi => h1 i (hk i hi), fun i j _ hi hj => h2 i j (hk i hi) (hk j hj)⟩
      · have hk : ∀ i, (if (supp e (v i)).card = 2 then (Sum.inl (supp e (v i)) : Finset (Fin d) ⊕ Fin N)
            else Sum.inr i) ≠ Sum.inl S := by
          intro i hi
          split_ifs at hi with h2
          exact hS (Sum.inl.inj hi ▸ h2)
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · exact ⟨0, fun h => absurd h (by omega), fun i hi => absurd hi (hk i), fun i j _ hi => absurd hi (hk i)⟩
        · obtain ⟨μ, hμ, -⟩ := source_single (N := N) e (hv ⟨0, h0⟩)
          exact ⟨μ, fun _ => hμ, fun i hi => absurd hi (hk i), fun i j _ hi => absurd hi (hk i)⟩
    · obtain ⟨μ, hμ, h1⟩ := source_single (N := N) e (hv i0)
      have hk : ∀ i, (if (supp e (v i)).card = 2 then (Sum.inl (supp e (v i)) : Finset (Fin d) ⊕ Fin N)
            else Sum.inr i) = Sum.inr i0 → i = i0 := by
        intro i hi
        split_ifs at hi
        exact Sum.inr.inj hi
      refine ⟨μ, fun _ => hμ, fun i hi b => ?_, fun i j hij hi hj => absurd ((hk i hi).trans (hk j hj).symm) hij⟩
      rw [← hk i hi] at h1
      exact h1 i b
  choose μ hμ h1 h2 using hsrc
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    simp [T]
  haveI : ∀ k, MeasureTheory.IsProbabilityMeasure (μ k) := fun k => hμ k h0
  refine averaging (fun i => if (supp e (v i)).card = 2 then Sum.inl (supp e (v i)) else Sum.inr i) μ _ ?_
  intro i j hij
  by_cases hk : (if (supp e (v i)).card = 2 then (Sum.inl (supp e (v i)) : Finset (Fin d) ⊕ Fin N) else Sum.inr i)
      = (if (supp e (v j)).card = 2 then Sum.inl (supp e (v j)) else Sum.inr j)
  · right; left
    exact ⟨hk, h2 _ i j hij.ne rfl hk.symm⟩
  · rcases h i j hij with heq | hone | ⟨S, hS, hiS, hjS⟩
    · left
      have : |inner ℝ (v i) (v j)| = 1 := by
        rcases heq with heq | heq
        · rw [heq, real_inner_self_eq_norm_sq, hv]; norm_num
        · rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, hv]; norm_num
      unfold kappa
      rw [this, arcsin_one]
      exact le_of_eq (by field_simp)
    · right; right
      refine ⟨hk, le_trans (Finset.sum_le_sum fun b _ => ?_) (sum_kap_mul_le e (hv i) (hv j) hone)⟩
      exact mul_le_mul (h1 _ i rfl b) (h1 _ j rfl b) MeasureTheory.measureReal_nonneg (kap_nonneg e _ _)
    · right; right
      have hone : ∀ a b, a ∈ supp e (v i) → a ∈ supp e (v j) → b ∈ supp e (v i) → b ∈ supp e (v j) → a = b := by
        intro a b hai haj hbi hbj
        by_contra hab
        have hc : ({a, b} : Finset (Fin d)).card = 2 := Finset.card_pair hab
        have s1 : ({a, b} : Finset (Fin d)) ⊆ supp e (v i) := by
          intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl <;> assumption
        have s2 : ({a, b} : Finset (Fin d)) ⊆ supp e (v j) := by
          intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl <;> assumption
        have hSab : ({a, b} : Finset (Fin d)) = S := Finset.eq_of_subset_of_card_le (s1.trans hiS) (by omega)
        have e1 : supp e (v i) = {a, b} := Finset.Subset.antisymm (hSab ▸ hiS) s1
        have e2 : supp e (v j) = {a, b} := Finset.Subset.antisymm (hSab ▸ hjS) s2
        apply hk
        rw [e1, e2, if_pos hc, if_pos hc]
      refine ⟨hk, le_trans (Finset.sum_le_sum fun b _ => ?_) (sum_kap_mul_le e (hv i) (hv j) hone)⟩
      exact mul_le_mul (h1 _ i rfl b) (h1 _ j rfl b) MeasureTheory.measureReal_nonneg (kap_nonneg e _ _)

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

/-! ## Cor44 -/

namespace LineAngles
open Finset Real

/-- An orthonormal basis of a subspace `F` that is fitted to the vector `t`: at most one of its vectors is not orthogonal
to `t`. -/
lemma exists_fitted {d : ℕ} (F : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (t : EuclideanSpace ℝ (Fin d)) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)), Orthonormal ℝ ((↑) : S → EuclideanSpace ℝ (Fin d)) ∧ S ⊆ F ∧
      (∀ x ∈ F, (∀ w ∈ S, inner ℝ w x = 0) → x = 0) ∧
      (∀ w ∈ S, ∀ w' ∈ S, inner ℝ w t ≠ 0 → inner ℝ w' t ≠ 0 → w = w') := by
  classical
  -- `p` is the projection of `t` to `F`
  set p : F := F.orthogonalProjectionOnto t with hp
  have hpt : ∀ x : F, inner ℝ (x : EuclideanSpace ℝ (Fin d)) t = inner ℝ x p := by
    intro x
    rw [hp, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  -- the first vector
  have hstart : ∃ A : Set F, Orthonormal ℝ ((↑) : A → F) ∧ A.Subsingleton ∧
      ∀ x : F, (∀ w ∈ A, inner ℝ w x = 0) → inner ℝ x p = 0 := by
    by_cases h0 : p = 0
    · exact ⟨∅, by simp [Orthonormal, Pairwise], Set.subsingleton_empty, fun x _ => by rw [h0, inner_zero_right]⟩
    · refine ⟨{(‖p‖⁻¹ : ℝ) • p}, ?_, Set.subsingleton_singleton, fun x hx => ?_⟩
      · refine ⟨?_, ?_⟩
        · rintro ⟨w, hw⟩
          rw [Set.mem_singleton_iff] at hw
          subst hw
          simp only
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
        · rintro ⟨w, hw⟩ ⟨w', hw'⟩ hne
          rw [Set.mem_singleton_iff] at hw hw'
          exact absurd (Subtype.ext (hw.trans hw'.symm)) hne
      · have := hx _ (Set.mem_singleton _)
        have h2 : inner ℝ ((‖p‖⁻¹ : ℝ) • (p : EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) = 0 := this
        rw [real_inner_smul_left] at h2
        have h1 : (‖p‖⁻¹ : ℝ) ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 h0)
        change inner ℝ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d)) = 0
        rw [real_inner_comm]
        exact (mul_eq_zero.1 h2).resolve_left h1
  obtain ⟨A, hA, hAs, hAp⟩ := hstart
  obtain ⟨u, b, hAu, hb⟩ := hA.exists_orthonormalBasis_extension
  have hu : Orthonormal ℝ ((↑) : u → F) := hb ▸ b.orthonormal
  refine ⟨(fun x : F => (x : EuclideanSpace ℝ (Fin d))) '' (u : Set F), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨w, x, hx, rfl⟩
      exact hu.1 ⟨x, hx⟩
    · rintro ⟨w, x, hx, rfl⟩ ⟨w', x', hx', rfl⟩ hne
      have : (⟨x, hx⟩ : u) ≠ ⟨x', hx'⟩ := by
        intro h
        apply hne
        have := congrArg (fun z : u => ((z : F) : EuclideanSpace ℝ (Fin d))) h
        exact Subtype.ext this
      exact hu.2 this
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · intro x hx h
    have h1 : ∀ i, inner ℝ (b i) (⟨x, hx⟩ : F) = 0 := by
      intro i
      rw [hb]
      exact h _ ⟨(i : F), i.2, rfl⟩
    have h2 : (⟨x, hx⟩ : F) = 0 := by
      rw [← b.sum_repr (⟨x, hx⟩ : F)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [b.repr_apply_apply, h1 i, zero_smul]
    exact congrArg (fun z : F => (z : EuclideanSpace ℝ (Fin d))) h2
  · -- a vector of the basis outside `A` is orthogonal to `t`
    have hout : ∀ x ∈ u, x ∉ A → inner ℝ x p = 0 := by
      intro x hx hxA
      refine hAp x fun w hw => ?_
      have hne : (⟨w, hAu hw⟩ : u) ≠ ⟨x, hx⟩ := by
        intro h
        apply hxA
        have : w = x := congrArg (fun z : u => (z : F)) h
        exact this ▸ hw
      exact hu.2 hne
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h1 h2
    simp only at h1 h2
    rw [hpt] at h1 h2
    have m1 : x ∈ A := by
      by_contra h; exact h1 (hout x hx h)
    have m2 : x' ∈ A := by
      by_contra h; exact h2 (hout x' hx' h)
    simp only
    rw [hAs m1 m2]

/-- An orthonormal basis of the whole space that is fitted to the subspaces `E s` and to the vector `t`. -/
lemma exists_basis {d : ℕ} {ι : Type} (E : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hE : ∀ s s', s ≠ s' → ∀ x ∈ E s, ∀ y ∈ E s', inner ℝ x y = 0) (t : EuclideanSpace ℝ (Fin d)) :
    ∃ e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ a s, e a ∈ E s ∨ ∀ x ∈ E s, inner ℝ (e a) x = 0) ∧
      (∀ a b s, e a ∈ E s → e b ∈ E s → inner ℝ (e a) t ≠ 0 → inner ℝ (e b) t ≠ 0 → a = b) := by
  classical
  choose S hS1 hS2 hS3 hS4 using fun s => exists_fitted (E s) t
  have hU : Orthonormal ℝ ((↑) : (⋃ s, S s : Set (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw⟩
      obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hw
      exact (hS1 s).1 ⟨w, hs⟩
    · rintro ⟨w, hw⟩ ⟨w', hw'⟩ hne
      obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hw
      obtain ⟨s', hs'⟩ := Set.mem_iUnion.1 hw'
      by_cases hss : s = s'
      · subst hss
        have : (⟨w, hs⟩ : S s) ≠ ⟨w', hs'⟩ := fun h =>
          hne (Subtype.ext (show w = w' from Subtype.mk.inj h))
        exact (hS1 s).2 this
      · exact hE s s' hss w (hS2 s hs) w' (hS2 s' hs')
  obtain ⟨u, b, hUu, hb⟩ := hU.exists_orthonormalBasis_extension
  have hcard : Fintype.card u = d := by
    have := Module.finrank_eq_card_basis b.toBasis
    rw [← this]; simp
  set e := b.reindex (Fintype.equivFinOfCardEq hcard) with he
  have heu : ∀ a, e a ∈ u := by
    intro a
    rw [he, OrthonormalBasis.reindex_apply, hb]
    exact Subtype.coe_prop _
  have hsurj : ∀ w ∈ u, ∃ a, e a = w := by
    intro w hw
    refine ⟨Fintype.equivFinOfCardEq hcard ⟨w, hw⟩, ?_⟩
    rw [he, OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply, hb]
  -- a basis vector outside `S s` is orthogonal to `E s`
  have hout : ∀ a s, e a ∉ S s → ∀ x ∈ E s, inner ℝ (e a) x = 0 := by
    intro a s ha
    have h1 : ∀ w ∈ S s, inner ℝ w (e a) = 0 := by
      intro w hw
      obtain ⟨c, rfl⟩ := hsurj w (hUu (Set.mem_iUnion.2 ⟨s, hw⟩))
      exact e.inner_eq_zero fun h => ha (h ▸ hw)
    -- the projection of `e a` to `E s` is orthogonal to `S s`, so it vanishes
    have h2 : ((E s).orthogonalProjectionOnto (e a) : EuclideanSpace ℝ (Fin d)) = 0 := by
      refine hS3 s _ (Submodule.coe_mem _) fun w hw => ?_
      have := (E s).inner_orthogonalProjectionOnto_eq_of_mem_left ⟨w, hS2 s hw⟩ (e a)
      rw [Submodule.coe_inner] at this
      exact this.trans (h1 w hw)
    intro x hx
    have := (E s).inner_orthogonalProjectionOnto_eq_of_mem_left ⟨x, hx⟩ (e a)
    rw [Submodule.coe_inner, h2, inner_zero_right] at this
    rw [real_inner_comm]
    exact this.symm
  have hin : ∀ a s, e a ∈ E s → e a ∈ S s := by
    intro a s ha
    by_contra h
    have := hout a s h _ ha
    rw [real_inner_self_eq_norm_sq, e.norm_eq_one] at this
    norm_num at this
  refine ⟨e, fun a s => ?_, fun a b s ha hb' h1 h2 => ?_⟩
  · by_cases h : e a ∈ S s
    · exact Or.inl (hS2 s h)
    · exact Or.inr (hout a s h)
  · have := hS4 s _ (hin a s ha) _ (hin b s hb') h1 h2
    exact e.toBasis.injective (by simpa using this)

theorem planes_and_line {d N : ℕ} {ι : Type} (E : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) (v : Fin N → EuclideanSpace ℝ (Fin d))
    (hE : ∀ s s', s ≠ s' → ∀ x ∈ E s, ∀ y ∈ E s', inner ℝ x y = 0)
    (hdim : ∀ s, Module.finrank ℝ (E s) ≤ 2) (hv : ∀ i, ‖v i‖ = 1)
    (h : ∀ i, (∃ s, v i ∈ E s) ∨ v i = t ∨ v i = -t) :
    (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  classical
  obtain ⟨e, he1, he2⟩ := exists_basis E hE t
  -- the axes in `E s`
  let A : ι → Finset (Fin d) := fun s => univ.filter fun a => e a ∈ E s
  have hA : ∀ s, (A s).card ≤ 2 := by
    intro s
    refine le_trans ?_ (hdim s)
    have hli : LinearIndependent ℝ (fun a : {a // a ∈ A s} => (⟨e a, (Finset.mem_filter.1 a.2).2⟩ : E s)) := by
      refine LinearIndependent.of_comp (E s).subtype ?_
      exact e.orthonormal.linearIndependent.comp _ Subtype.val_injective
    have := hli.fintype_card_le_finrank
    simpa using this
  have hsupp : ∀ s, ∀ y ∈ E s, supp e y ⊆ A s := by
    intro s y hy a ha
    rcases he1 a s with h | h
    · simp [A, h]
    · exact absurd (h y hy) ((mem_supp e y a).1 ha)
  -- a line of `E s` and the line of `t` share at most one axis
  have hst : ∀ s, ∀ y ∈ E s, ∀ z, (z = t ∨ z = -t) → ∀ a b, a ∈ supp e y → a ∈ supp e z → b ∈ supp e y →
      b ∈ supp e z → a = b := by
    intro s y hy z hz a b h1 h2 h3 h4
    have key : ∀ c, c ∈ supp e z → inner ℝ (e c) t ≠ 0 := by
      intro c hc
      have := (mem_supp e z c).1 hc
      rcases hz with rfl | rfl
      · exact this
      · simpa using this
    have k1 : e a ∈ E s := by simpa [A] using hsupp s y hy h1
    have k2 : e b ∈ E s := by simpa [A] using hsupp s y hy h3
    exact he2 a b s k1 k2 (key a h2) (key b h4)
  refine core e v hv fun i j _ => ?_
  rcases h i with ⟨s, hs⟩ | hi
  · rcases h j with ⟨s', hs'⟩ | hj
    · by_cases hss : s = s'
      · subst hss
        exact Or.inr (Or.inr ⟨A s, hA s, hsupp s _ hs, hsupp s _ hs'⟩)
      · right; left
        intro a b h1 h2 _ _
        exfalso
        have k1 : e a ∈ E s := by simpa [A] using hsupp s _ hs h1
        have k2 : e a ∈ E s' := by simpa [A] using hsupp s' _ hs' h2
        have := hE s s' hss _ k1 _ k2
        rw [real_inner_self_eq_norm_sq, e.norm_eq_one] at this
        norm_num at this
    · right; left
      exact hst s _ hs _ hj
  · rcases h j with ⟨s', hs'⟩ | hj
    · right; left
      intro a b h1 h2 h3 h4
      exact hst s' _ hs' _ hi a b h2 h1 h4 h3
    · left
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj]

end LineAngles

/-! ## Split -/

namespace LineAngles
open Finset Real

lemma arcsin_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ 1) :
    arcsin a + arcsin b ≤ arcsin (a + b) := by
  have h1 : 0 ≤ arcsin a := arcsin_nonneg.2 ha
  have h2 : 0 ≤ arcsin b := arcsin_nonneg.2 hb
  have h3 : arcsin b ≤ π / 2 := arcsin_le_pi_div_two b
  have e1 : sin (arcsin a) = a := sin_arcsin (by linarith) (by linarith)
  have e2 : sin (arcsin b) = b := sin_arcsin (by linarith) (by linarith)
  have h4 : arcsin a ≤ π / 2 - arcsin b := by
    rw [arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by linarith [pi_pos], by linarith⟩,
      sin_pi_div_two_sub, cos_arcsin]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  rw [le_arcsin_iff_sin_le' ⟨by linarith [pi_pos], by linarith⟩, sin_add, e1, e2]
  nlinarith [cos_le_one (arcsin a), cos_le_one (arcsin b)]

/-- `arcsin` is superadditive on `[0,1]`. -/
lemma sum_arcsin_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ m ∈ s, 0 ≤ a m) (h : ∑ m ∈ s, a m ≤ 1) :
    ∑ m ∈ s, arcsin (a m) ≤ arcsin (∑ m ∈ s, a m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert m s hm ih =>
    rw [Finset.sum_insert hm] at h ⊢
    rw [Finset.sum_insert hm]
    have h0 : 0 ≤ a m := ha m (Finset.mem_insert_self m s)
    have h1 : 0 ≤ ∑ m ∈ s, a m := Finset.sum_nonneg fun k hk => ha k (Finset.mem_insert_of_mem hk)
    have h2 := ih (fun k hk => ha k (Finset.mem_insert_of_mem hk)) (by linarith)
    linarith [arcsin_add_le h0 h1 h]

lemma kappa_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : kappa x y = kappa y x := by
  unfold kappa; rw [real_inner_comm]

lemma kappa_le_one {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : kappa x y ≤ 1 := by
  have hpi := pi_pos
  unfold kappa
  calc 2 / π * arcsin |inner ℝ x y| ≤ 2 / π * (π / 2) :=
        mul_le_mul_of_nonneg_left (arcsin_le_pi_div_two _) (by positivity)
    _ = 1 := by field_simp

/-- The weight of a component. -/
noncomputable def wt {d : ℕ} {ι : Type*} [Fintype ι] (c : ι → EuclideanSpace ℝ (Fin d)) (m : ι) : ℝ :=
  2 / π * arcsin ‖c m‖ / ∑ k, 2 / π * arcsin ‖c k‖

section
variable {d : ℕ} {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ (Fin d)} {c : ι → EuclideanSpace ℝ (Fin d)}

lemma sum_norm_sq (hx : ‖x‖ = 1) (hsum : x = ∑ m, c m) (horth : ∀ m n, m ≠ n → inner ℝ (c m) (c n) = 0) :
    ∑ m, ‖c m‖ ^ 2 = 1 := by
  classical
  have h : inner ℝ x x = ∑ m, ‖c m‖ ^ 2 := by
    conv_lhs => rw [hsum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_sum, Finset.sum_eq_single m]
    · exact real_inner_self_eq_norm_sq _
    · intro n _ hn; exact horth m n hn.symm
    · simp
  rw [← h, real_inner_self_eq_norm_sq, hx, one_pow]

lemma one_le_sum_alpha (hx : ‖x‖ = 1) (hsum : x = ∑ m, c m)
    (horth : ∀ m n, m ≠ n → inner ℝ (c m) (c n) = 0) : 1 ≤ ∑ k, 2 / π * arcsin ‖c k‖ := by
  have h1 := sum_norm_sq hx hsum horth
  have h := arcsin_sqrt_sum_le univ (fun m => ‖c m‖) h1.le
  simp only [h1, Real.sqrt_one, arcsin_one, abs_norm] at h
  rw [← Finset.mul_sum]
  have hpi := pi_pos
  calc (1 : ℝ) = 2 / π * (π / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

lemma alpha_nonneg (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ 2 / π * arcsin ‖z‖ :=
  mul_nonneg (by positivity) (arcsin_nonneg.2 (norm_nonneg _))

lemma wt_nonneg (m : ι) : 0 ≤ wt c m :=
  div_nonneg (alpha_nonneg _) (Finset.sum_nonneg fun k _ => alpha_nonneg _)

lemma sum_wt (hx : ‖x‖ = 1) (hsum : x = ∑ m, c m) (horth : ∀ m n, m ≠ n → inner ℝ (c m) (c n) = 0) :
    ∑ m, wt c m = 1 := by
  have h := one_le_sum_alpha hx hsum horth
  unfold wt
  rw [← Finset.sum_div, div_self (by linarith)]

/-- The splitting lemma: a line `x` is replaced at random by one of its components. -/
lemma splitting {y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hsum : x = ∑ m, c m)
    (horth : ∀ m n, m ≠ n → inner ℝ (c m) (c n) = 0)
    (hs : (∀ m, 0 ≤ inner ℝ (c m) y) ∨ (∀ m, inner ℝ (c m) y ≤ 0)) :
    ∑ m, wt c m * kappa (‖c m‖⁻¹ • c m) y ≤ kappa x y := by
  have hpi := pi_pos
  have h1 := one_le_sum_alpha hx hsum horth
  have hxy : |inner ℝ x y| ≤ 1 := by
    have := abs_real_inner_le_norm x y
    rwa [hx, hy, one_mul] at this
  have hinner : inner ℝ x y = ∑ m, inner ℝ (c m) y := by rw [hsum, sum_inner]
  have habs : |inner ℝ x y| = ∑ m, |inner ℝ (c m) y| := by
    rw [hinner]
    rcases hs with hs | hs
    · rw [abs_of_nonneg (Finset.sum_nonneg fun m _ => hs m)]
      exact Finset.sum_congr rfl fun m _ => (abs_of_nonneg (hs m)).symm
    · rw [abs_of_nonpos (Finset.sum_nonpos fun m _ => hs m), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => (abs_of_nonpos (hs m)).symm
  have hterm : ∀ m, wt c m * kappa (‖c m‖⁻¹ • c m) y ≤ 2 / π * arcsin |inner ℝ (c m) y| := by
    intro m
    have hw : wt c m ≤ 2 / π * arcsin ‖c m‖ := div_le_self (alpha_nonneg _) h1
    refine (mul_le_mul_of_nonneg_right hw (kappa_nonneg _ _)).trans ?_
    rcases eq_or_ne (c m) 0 with h0 | h0
    · simp [h0]
    · have hn : ‖c m‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have hle : ‖c m‖ ≤ 1 := by
        have h2 := sum_norm_sq hx hsum horth
        have h3 : ‖c m‖ ^ 2 ≤ ∑ k, ‖c k‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖c k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ m)
        nlinarith [norm_nonneg (c m)]
      have h4 : |‖c m‖⁻¹ * inner ℝ (c m) y| ≤ 1 := by
        rw [abs_mul, abs_inv, abs_norm, inv_mul_eq_div, div_le_one (by positivity)]
        have := abs_real_inner_le_norm (c m) y
        rwa [hy, mul_one] at this
      have := kap_mul_le (x := ‖c m‖) (y := ‖c m‖⁻¹ * inner ℝ (c m) y) (by rwa [abs_norm]) h4
      rw [abs_norm, mul_inv_cancel_left₀ hn] at this
      unfold kappa
      rw [real_inner_smul_left]
      exact this
  calc ∑ m, wt c m * kappa (‖c m‖⁻¹ • c m) y ≤ ∑ m, 2 / π * arcsin |inner ℝ (c m) y| :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = 2 / π * ∑ m, arcsin |inner ℝ (c m) y| := by rw [Finset.mul_sum]
    _ ≤ 2 / π * arcsin (∑ m, |inner ℝ (c m) y|) :=
        mul_le_mul_of_nonneg_left (sum_arcsin_le _ _ (fun _ _ => abs_nonneg _) (habs ▸ hxy)) (by positivity)
    _ = kappa x y := by rw [← habs]; rfl

end

/-- All lines are replaced, one after the other, by components of themselves; the sum of `kappa` does not grow.
Pairs of equal lines may be decomposed in any way. -/
theorem replace_all {d N : ℕ} {ι : Type*} [Fintype ι] (v : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ι → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1) (hsum : ∀ i, v i = ∑ m, x i m)
    (horth : ∀ i m n, m ≠ n → inner ℝ (x i m) (x i n) = 0)
    (hs : ∀ i j, i < j → (v i = v j ∨ v i = -v j) ∨
      (∀ m n, 0 ≤ inner ℝ (x i m) (x j n)) ∨ (∀ m n, inner ℝ (x i m) (x j n) ≤ 0)) :
    ∃ f : Fin N → ι, (∀ i, x i (f i) ≠ 0) ∧
      ∑ i, ∑ j ∈ Ioi i, kappa (‖x i (f i)‖⁻¹ • x i (f i)) (‖x j (f j)‖⁻¹ • x j (f j))
        ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  classical
  -- equal lines count `1` during the whole process
  let G : (Fin N → EuclideanSpace ℝ (Fin d)) → Fin N → Fin N → ℝ :=
    fun u i j => if v i = v j ∨ v i = -v j then 1 else kappa (u i) (u j)
  -- the sign condition in a symmetric form
  have hs' : ∀ i j, i ≠ j → ¬ (v i = v j ∨ v i = -v j) →
      (∀ m n, 0 ≤ inner ℝ (x i m) (x j n)) ∨ (∀ m n, inner ℝ (x i m) (x j n) ≤ 0) := by
    intro i j hij hne
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hs i j h).resolve_left hne
    · have hne' : ¬ (v j = v i ∨ v j = -v i) := by
        rintro (h | h)
        · exact hne (Or.inl h.symm)
        · exact hne (Or.inr (by rw [h, neg_neg]))
      rcases (hs j i h).resolve_left hne' with h | h
      · exact Or.inl fun m n => by rw [real_inner_comm]; exact h n m
      · exact Or.inr fun m n => by rw [real_inner_comm]; exact h n m
  have main : ∀ s : Finset (Fin N), ∃ u : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ‖u i‖ = 1) ∧
      (∀ i ∈ s, ∃ m, x i m ≠ 0 ∧ u i = ‖x i m‖⁻¹ • x i m) ∧ (∀ i, i ∉ s → u i = v i) ∧
      ∑ i, ∑ j ∈ Ioi i, G u i j ≤ ∑ i, ∑ j ∈ Ioi i, G v i j := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, by simp, fun _ _ => rfl, le_rfl⟩
    | insert k s hk ih =>
      obtain ⟨u, hu1, hu2, hu3, hu4⟩ := ih
      have huk : u k = v k := hu3 k hk
      -- the components of `v k` have products of one sign with every other line `u j`
      have hsign : ∀ j, j ≠ k → ¬ (v k = v j ∨ v k = -v j) →
          (∀ m, 0 ≤ inner ℝ (x k m) (u j)) ∨ (∀ m, inner ℝ (x k m) (u j) ≤ 0) := by
        intro j hj hne
        by_cases hjs : j ∈ s
        · obtain ⟨n, -, hn⟩ := hu2 j hjs
          rcases hs' k j hj.symm hne with h | h
          · left; intro m
            rw [hn, real_inner_smul_right]
            exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (h m n)
          · right; intro m
            rw [hn, real_inner_smul_right]
            exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) (h m n)
        · rcases hs' k j hj.symm hne with h | h
          · left; intro m
            rw [hu3 j hjs, hsum j, inner_sum]
            exact Finset.sum_nonneg fun n _ => h m n
          · right; intro m
            rw [hu3 j hjs, hsum j, inner_sum]
            exact Finset.sum_nonpos fun n _ => h m n
      let U : ι → Fin N → EuclideanSpace ℝ (Fin d) := fun m => Function.update u k (‖x k m‖⁻¹ • x k m)
      have hw1 : ∑ m, wt (x k) m = 1 := sum_wt (hv k) (hsum k) (horth k)
      have hpair : ∀ i j, i < j → ∑ m, wt (x k) m * G (U m) i j ≤ G u i j := by
        intro i j hij
        by_cases hsame : v i = v j ∨ v i = -v j
        · simp only [G, if_pos hsame, mul_one, hw1, le_refl]
        · simp only [G, if_neg hsame]
          by_cases hik : i = k
          · subst hik
            have hji : j ≠ i := hij.ne'
            simp only [U, Function.update_self, Function.update_of_ne hji]
            rw [huk]
            exact splitting (hv i) (hu1 j) (hsum i) (horth i) (hsign j hji hsame)
          · by_cases hjk : j = k
            · subst hjk
              have hne' : ¬ (v j = v i ∨ v j = -v i) := by
                rintro (h | h)
                · exact hsame (Or.inl h.symm)
                · exact hsame (Or.inr (by rw [h, neg_neg]))
              simp only [U, Function.update_self, Function.update_of_ne hik]
              rw [huk, kappa_comm (u i) (v j)]
              refine le_trans (le_of_eq ?_)
                (splitting (hv j) (hu1 i) (hsum j) (horth j) (hsign i hik hne'))
              exact Finset.sum_congr rfl fun m _ => by rw [kappa_comm]
            · simp only [U, Function.update_of_ne hik, Function.update_of_ne hjk, ← Finset.sum_mul, hw1,
                one_mul, le_refl]
      have havg : ∑ m, wt (x k) m * ∑ i, ∑ j ∈ Ioi i, G (U m) i j ≤ ∑ i, ∑ j ∈ Ioi i, G u i j := by
        have e1 : ∑ m, wt (x k) m * ∑ i, ∑ j ∈ Ioi i, G (U m) i j
            = ∑ i, ∑ j ∈ Ioi i, ∑ m, wt (x k) m * G (U m) i j := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [e1]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpair i j (Finset.mem_Ioi.1 hj)
      -- a component of positive weight that does not increase the sum
      obtain ⟨m, hm0, hm⟩ : ∃ m, x k m ≠ 0 ∧ ∑ i, ∑ j ∈ Ioi i, G (U m) i j ≤ ∑ i, ∑ j ∈ Ioi i, G u i j := by
        by_contra hcon
        push Not at hcon
        have hz : ∀ m, x k m = 0 → wt (x k) m = 0 := fun m h => by simp [wt, h]
        have hge : ∀ m, wt (x k) m * ∑ i, ∑ j ∈ Ioi i, G u i j
            ≤ wt (x k) m * ∑ i, ∑ j ∈ Ioi i, G (U m) i j := by
          intro m
          by_cases h : x k m = 0
          · rw [hz m h, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hcon m h).le (wt_nonneg m)
        obtain ⟨m0, hm0⟩ : ∃ m, 0 < wt (x k) m := by
          by_contra h
          push Not at h
          have : ∑ m, wt (x k) m ≤ 0 := Finset.sum_nonpos fun m _ => h m
          linarith
        have hm0' : x k m0 ≠ 0 := fun h => hm0.ne' (hz m0 h)
        have hlt : ∑ m, wt (x k) m * ∑ i, ∑ j ∈ Ioi i, G u i j
            < ∑ m, wt (x k) m * ∑ i, ∑ j ∈ Ioi i, G (U m) i j :=
          Finset.sum_lt_sum (fun m _ => hge m)
            ⟨m0, Finset.mem_univ m0, mul_lt_mul_of_pos_left (hcon m0 hm0') hm0⟩
        rw [← Finset.sum_mul, hw1, one_mul] at hlt
        linarith
      refine ⟨U m, ?_, ?_, ?_, hm.trans hu4⟩
      · intro i
        by_cases hik : i = k
        · subst hik
          simp only [U, Function.update_self]
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hm0)]
        · simp only [U, Function.update_of_ne hik]
          exact hu1 i
      · intro i hi
        by_cases hik : i = k
        · subst hik
          exact ⟨m, hm0, by simp only [U, Function.update_self]⟩
        · simp only [U, Function.update_of_ne hik]
          exact hu2 i (Finset.mem_of_mem_insert_of_ne hi hik)
      · intro i hi
        rw [Finset.mem_insert, not_or] at hi
        simp only [U, Function.update_of_ne hi.1]
        exact hu3 i hi.2
  obtain ⟨u, -, hu2, -, hu4⟩ := main univ
  choose f hf1 hf2 using fun i => hu2 i (Finset.mem_univ i)
  refine ⟨f, hf1, ?_⟩
  have h1 : ∑ i, ∑ j ∈ Ioi i, kappa (‖x i (f i)‖⁻¹ • x i (f i)) (‖x j (f j)‖⁻¹ • x j (f j))
      ≤ ∑ i, ∑ j ∈ Ioi i, G u i j := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [G]
    split_ifs
    · exact kappa_le_one _ _
    · rw [hf2 i, hf2 j]
  have h2 : ∑ i, ∑ j ∈ Ioi i, G v i j = ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [G]
    split_ifs with h
    · have : |inner ℝ (v i) (v j)| = 1 := by
        rcases h with heq | heq
        · rw [heq, real_inner_self_eq_norm_sq, hv]; norm_num
        · rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, hv]; norm_num
      unfold kappa
      rw [this, arcsin_one]
      have hpi := pi_pos
      field_simp
    · rfl
  exact h1.trans (hu4.trans h2.le)

end LineAngles

/-! ## ThmG -/

namespace LineAngles
open Finset Real

variable {d N : ℕ}

lemma supp_span (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {a b : Fin d}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Submodule.span ℝ {e a, e b}) : supp e y ⊆ {a, b} := by
  classical
  intro c hc
  by_contra hcon
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
  obtain ⟨p, q, rfl⟩ := Submodule.mem_span_pair.1 hy
  refine (mem_supp e _ c).1 hc ?_
  rw [inner_add_right, inner_smul_right, inner_smul_right, e.inner_eq_zero hcon.1, e.inner_eq_zero hcon.2]
  simp

/-- All lines lie in coordinate planes of one orthonormal basis. -/
theorem planar (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (hp : ∀ i, ∃ a b, v i ∈ Submodule.span ℝ {e a, e b}) :
    (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  classical
  refine core e v hv fun i j _ => Or.inr ?_
  obtain ⟨a, b, hi⟩ := hp i
  obtain ⟨a', b', hj⟩ := hp j
  have hi := supp_span e hi
  have hj := supp_span e hj
  by_cases hone : ∀ a b, a ∈ supp e (v i) → a ∈ supp e (v j) → b ∈ supp e (v i) → b ∈ supp e (v j) → a = b
  · exact Or.inl hone
  · right
    push Not at hone
    obtain ⟨c, c', h1, h2, h3, h4, hne⟩ := hone
    have hc : ({c, c'} : Finset (Fin d)).card = 2 := Finset.card_pair hne
    have s1 : ({c, c'} : Finset (Fin d)) ⊆ {a, b} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hi h1
      · exact hi h3
    have s2 : ({c, c'} : Finset (Fin d)) ⊆ {a', b'} := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hj h2
      · exact hj h4
    have e1 := Finset.eq_of_subset_of_card_le s1 (by rw [hc]; exact Finset.card_le_two)
    have e2 := Finset.eq_of_subset_of_card_le s2 (by rw [hc]; exact Finset.card_le_two)
    exact ⟨{c, c'}, hc.le, e1 ▸ hi, e2 ▸ hj⟩

/-- **Theorem G.** Every line is a sum of pairwise orthogonal components in coordinate planes; for any two different
lines the products of the components do not have opposite signs. -/
theorem thmG (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {ι : Type*} [Fintype ι] (v : Fin N → EuclideanSpace ℝ (Fin d))
    (x : Fin N → ι → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1) (hsum : ∀ i, v i = ∑ m, x i m)
    (horth : ∀ i m n, m ≠ n → inner ℝ (x i m) (x i n) = 0)
    (hplane : ∀ i m, ∃ a b, x i m ∈ Submodule.span ℝ {e a, e b})
    (hs : ∀ i j, i < j → (v i = v j ∨ v i = -v j) ∨
      (∀ m n, 0 ≤ inner ℝ (x i m) (x j n)) ∨ (∀ m n, inner ℝ (x i m) (x j n) ≤ 0)) :
    (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  obtain ⟨f, hf, h⟩ := replace_all v x hv hsum horth hs
  refine le_trans (planar e (fun i => ‖x i (f i)‖⁻¹ • x i (f i)) (fun i => ?_) (fun i => ?_)) h
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf i))]
  · obtain ⟨a, b, hab⟩ := hplane i (f i)
    exact ⟨a, b, Submodule.smul_mem _ _ hab⟩

/-- Corollary (b): all lines in one closed orthant of an orthonormal basis. -/
theorem orthant (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1) (h : ∀ i a, 0 ≤ inner ℝ (e a) (v i)) :
    (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  classical
  refine thmG e v (fun i m => inner ℝ (e m) (v i) • e m) hv (fun i => (e.sum_repr' (v i)).symm) ?_ ?_ ?_
  · intro i m n hmn
    rw [real_inner_smul_left, real_inner_smul_right, e.inner_eq_zero hmn, mul_zero, mul_zero]
  · intro i m
    exact ⟨m, m, Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩
  · intro i j _
    right; left
    intro m n
    rw [real_inner_smul_left, real_inner_smul_right]
    refine mul_nonneg (h i m) (mul_nonneg (h j n) ?_)
    by_cases hmn : m = n
    · subst hmn; exact real_inner_self_nonneg
    · rw [e.inner_eq_zero hmn]

/-- The axes are divided into classes of at most two axes, for each line separately; two different lines have common
axes in at most one class. -/
theorem partition (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1) (r : Fin N → Fin d → Fin d)
    (hr : ∀ i m, ∃ a b, ∀ c, r i c = m → c = a ∨ c = b)
    (hs : ∀ i j, i < j → (v i = v j ∨ v i = -v j) ∨
      ∀ a b, inner ℝ (e a) (v i) ≠ 0 → inner ℝ (e a) (v j) ≠ 0 → inner ℝ (e b) (v i) ≠ 0 →
        inner ℝ (e b) (v j) ≠ 0 → r i a = r i b ∧ r j a = r j b) :
    (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  classical
  let x : Fin N → Fin d → EuclideanSpace ℝ (Fin d) :=
    fun i m => ∑ a ∈ univ.filter (fun a => r i a = m), inner ℝ (e a) (v i) • e a
  have hcoord : ∀ i m c, inner ℝ (e c) (x i m) = if r i c = m then inner ℝ (e c) (v i) else 0 := by
    intro i m c
    simp only [x, inner_sum, real_inner_smul_right]
    split_ifs with h
    · rw [Finset.sum_eq_single c]
      · rw [real_inner_self_eq_norm_sq, e.norm_eq_one]; ring
      · intro b _ hb; rw [e.inner_eq_zero hb.symm, mul_zero]
      · intro h'; exact (h' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)).elim
    · refine Finset.sum_eq_zero fun b hb => ?_
      have : c ≠ b := fun h' => h (h' ▸ (Finset.mem_filter.1 hb).2)
      rw [e.inner_eq_zero this, mul_zero]
  have hinner : ∀ i j m n, inner ℝ (x i m) (x j n) ≠ 0 →
      ∃ c, inner ℝ (e c) (v i) ≠ 0 ∧ inner ℝ (e c) (v j) ≠ 0 ∧ r i c = m ∧ r j c = n := by
    intro i j m n h
    rw [inner_eq_sum e] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [hcoord, hcoord] at hc
    split_ifs at hc with h1 h2
    · exact ⟨c, left_ne_zero_of_mul hc, right_ne_zero_of_mul hc, h1, h2⟩
    · simp at hc
    · simp at hc
    · simp at hc
  refine thmG e v x hv (fun i => ?_) ?_ ?_ ?_
  · simp only [x]
    rw [Finset.sum_fiberwise]
    exact (e.sum_repr' (v i)).symm
  · intro i m n hmn
    by_contra h
    obtain ⟨c, -, -, h1, h2⟩ := hinner i i m n h
    exact hmn (h1.symm.trans h2)
  · intro i m
    obtain ⟨a, b, hab⟩ := hr i m
    refine ⟨a, b, Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _ (Submodule.subset_span ?_)⟩
    rcases hab c (Finset.mem_filter.1 hc).2 with rfl | rfl <;> simp
  · intro i j hij
    rcases hs i j hij with h | h
    · exact Or.inl h
    · right
      by_cases hz : ∀ m n, 0 ≤ inner ℝ (x i m) (x j n)
      · exact Or.inl hz
      · right
        push Not at hz
        obtain ⟨m0, n0, h0⟩ := hz
        obtain ⟨c0, k1, k2, k3, k4⟩ := hinner i j m0 n0 h0.ne
        intro m n
        by_contra hcon
        push Not at hcon
        obtain ⟨c, l1, l2, l3, l4⟩ := hinner i j m n hcon.ne'
        obtain ⟨q1, q2⟩ := h c c0 l1 l2 k1 k2
        have e1 : m = m0 := by rw [← l3, ← k3, q1]
        have e2 : n = n0 := by rw [← l4, ← k4, q2]
        subst e1 e2
        linarith

/-- Corollary (a), the block theorem.  Two axes `a ≠ b` are joined for the line `i` if some different line `j` has
nonzero coordinates at `a` and `b` and so has `i`.  If for every line each axis is joined with at most one other axis,
then the bound holds. -/
theorem blocks (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (J : Fin N → Fin d → Fin d → Prop)
    (hJ : ∀ i a b, J i a b ↔ a ≠ b ∧ ∃ j, ¬ (v i = v j ∨ v i = -v j) ∧ inner ℝ (e a) (v i) ≠ 0 ∧
      inner ℝ (e b) (v i) ≠ 0 ∧ inner ℝ (e a) (v j) ≠ 0 ∧ inner ℝ (e b) (v j) ≠ 0)
    (h : ∀ i a b c, J i a b → J i a c → b = c) :
    (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  classical
  have hsymm : ∀ i a b, J i a b → J i b a := by
    intro i a b hab
    obtain ⟨h1, j, h2, h3, h4, h5, h6⟩ := (hJ i a b).1 hab
    exact (hJ i b a).2 ⟨h1.symm, j, h2, h4, h3, h6, h5⟩
  -- the partner of an axis
  let p : Fin N → Fin d → Fin d := fun i a => if h : ∃ b, J i a b then h.choose else a
  have hp : ∀ i a b, J i a b → p i a = b := by
    intro i a b hab
    have hex : ∃ b, J i a b := ⟨b, hab⟩
    simp only [p, dif_pos hex]
    exact h i a _ _ hex.choose_spec hab
  have hp' : ∀ i a, p i a ≠ a → J i a (p i a) := by
    intro i a hne
    by_cases hex : ∃ b, J i a b
    · simp only [p, dif_pos hex]
      exact hex.choose_spec
    · exact absurd (by simp only [p, dif_neg hex]) hne
  refine partition e v hv (fun i a => min a (p i a)) ?_ ?_
  · intro i m
    refine ⟨m, p i m, fun c hc => ?_⟩
    rcases min_choice c (p i c) with h1 | h1
    · left; rw [← hc]; exact h1.symm
    · by_cases hcm : p i c = c
      · left; rw [← hc, hcm, min_self]
      · right
        have h2 : p i c = m := by rw [← hc]; exact h1.symm
        have h3 := hsymm _ _ _ (hp' i c hcm)
        rw [h2] at h3
        exact (hp i m c h3).symm
  · intro i j _
    by_cases hsame : v i = v j ∨ v i = -v j
    · exact Or.inl hsame
    · right
      intro a b h1 h2 h3 h4
      by_cases hab : a = b
      · subst hab; exact ⟨rfl, rfl⟩
      · have hsame' : ¬ (v j = v i ∨ v j = -v i) := by
          rintro (h | h)
          · exact hsame (Or.inl h.symm)
          · exact hsame (Or.inr (by rw [h, neg_neg]))
        have k1 : J i a b := (hJ i a b).2 ⟨hab, j, hsame, h1, h3, h2, h4⟩
        have k2 : J j a b := (hJ j a b).2 ⟨hab, i, hsame', h2, h4, h1, h3⟩
        simp only [hp i a b k1, hp i b a (hsymm _ _ _ k1), hp j a b k2, hp j b a (hsymm _ _ _ k2)]
        exact ⟨min_comm _ _, min_comm _ _⟩

/-- Corollary (c): components in pairwise orthogonal subspaces of dimension at most two. -/
theorem parts {ι : Type} [Fintype ι] (W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hW : ∀ s s', s ≠ s' → ∀ x ∈ W s, ∀ y ∈ W s', inner ℝ x y = 0)
    (hdim : ∀ s, Module.finrank ℝ (W s) ≤ 2)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin N → ι → EuclideanSpace ℝ (Fin d))
    (hv : ∀ i, ‖v i‖ = 1) (hx : ∀ i s, x i s ∈ W s) (hsum : ∀ i, v i = ∑ s, x i s)
    (hs : ∀ i j, i < j → (v i = v j ∨ v i = -v j) ∨
      (∀ s, 0 ≤ inner ℝ (x i s) (x j s)) ∨ (∀ s, inner ℝ (x i s) (x j s) ≤ 0)) :
    (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  classical
  obtain ⟨e, he, -⟩ := exists_basis W hW 0
  refine thmG e v x hv hsum (fun i m n hmn => hW m n hmn _ (hx i m) _ (hx i n)) ?_ ?_
  · intro i s
    -- `Fin d` is not empty, because there is a unit vector
    have hd : Nonempty (Fin d) := by
      by_contra hd
      rw [not_nonempty_iff] at hd
      have : v i = 0 := Subsingleton.elim _ _
      have h1 := hv i
      rw [this, norm_zero] at h1
      norm_num at h1
    let A : Finset (Fin d) := univ.filter fun a => e a ∈ W s
    have hA : A.card ≤ 2 := by
      refine le_trans ?_ (hdim s)
      have hli : LinearIndependent ℝ (fun a : {a // a ∈ A} => (⟨e a, (Finset.mem_filter.1 a.2).2⟩ : W s)) := by
        refine LinearIndependent.of_comp (W s).subtype ?_
        exact e.orthonormal.linearIndependent.comp _ Subtype.val_injective
      have := hli.fintype_card_le_finrank
      simpa using this
    obtain ⟨a, b, hab⟩ : ∃ a b, A ⊆ {a, b} := by
      have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
      rcases this with h | h | h
      · exact ⟨hd.some, hd.some, by rw [Finset.card_eq_zero.1 h]; exact Finset.empty_subset _⟩
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
        exact ⟨a, a, by rw [ha]; simp⟩
      · obtain ⟨a, b, -, ha⟩ := Finset.card_eq_two.1 h
        exact ⟨a, b, by rw [ha]⟩
    refine ⟨a, b, ?_⟩
    rw [← e.sum_repr' (x i s)]
    refine Submodule.sum_mem _ fun c _ => ?_
    rcases he c s with h | h
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have : c ∈ ({a, b} : Finset (Fin d)) := hab (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> simp
    · rw [h _ (hx i s), zero_smul]
      exact Submodule.zero_mem _
  · intro i j hij
    have hoff : ∀ m n, m ≠ n → inner ℝ (x i m) (x j n) = 0 := fun m n hmn => hW m n hmn _ (hx i m) _ (hx j n)
    rcases hs i j hij with h | h | h
    · exact Or.inl h
    · right; left
      intro m n
      by_cases hmn : m = n
      · subst hmn; exact h m
      · exact (hoff m n hmn).ge
    · right; right
      intro m n
      by_cases hmn : m = n
      · subst hmn; exact h m
      · exact (hoff m n hmn).le

/-- Any two different lines have nonzero projections to at most one common part. -/
theorem one_common_part {ι : Type} [Fintype ι] (W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hW : ∀ s s', s ≠ s' → ∀ x ∈ W s, ∀ y ∈ W s', inner ℝ x y = 0)
    (hdim : ∀ s, Module.finrank ℝ (W s) ≤ 2)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin N → ι → EuclideanSpace ℝ (Fin d))
    (hv : ∀ i, ‖v i‖ = 1) (hx : ∀ i s, x i s ∈ W s) (hsum : ∀ i, v i = ∑ s, x i s)
    (hs : ∀ i j, i < j → (v i = v j ∨ v i = -v j) ∨
      ∀ s s', x i s ≠ 0 → x j s ≠ 0 → x i s' ≠ 0 → x j s' ≠ 0 → s = s') :
    (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  refine parts W hW hdim v x hv hx hsum fun i j hij => ?_
  rcases hs i j hij with h | h
  · exact Or.inl h
  · right
    by_cases hz : ∀ s, 0 ≤ inner ℝ (x i s) (x j s)
    · exact Or.inl hz
    · right
      push Not at hz
      obtain ⟨s0, h0⟩ := hz
      have a1 : x i s0 ≠ 0 := fun h => by simp [h] at h0
      have a2 : x j s0 ≠ 0 := fun h => by simp [h] at h0
      intro s
      by_contra hcon
      push Not at hcon
      have b1 : x i s ≠ 0 := fun h => by simp [h] at hcon
      have b2 : x j s ≠ 0 := fun h => by simp [h] at hcon
      have := h s s0 b1 b2 a1 a2
      subst this
      linarith

end LineAngles

/-! ## Cond -/

namespace LineAngles
open Finset Real

/-- The bound for all numbers of lines in dimension `n`. -/
def BoundInDim (n : ℕ) : Prop :=
  ∀ (M : ℕ) (v : Fin M → EuclideanSpace ℝ (Fin n)), (∀ i, ‖v i‖ = 1) →
    (T n M : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j)

lemma T_identity (n M : ℕ) :
    2 * (T n M : ℝ) + M = (2 * ((M / n : ℕ) : ℝ) + 1) * M - n * (((M / n : ℕ) : ℝ) * (((M / n : ℕ) : ℝ) + 1)) := by
  have hN : (M : ℝ) = n * ((M / n : ℕ) : ℝ) + ((M % n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod M n).symm
  have hT : (T n M : ℝ) = n * (((M / n : ℕ) : ℝ) * (((M / n : ℕ) : ℝ) - 1) / 2)
      + ((M % n : ℕ) : ℝ) * ((M / n : ℕ) : ℝ) := by
    unfold T
    push_cast [Nat.cast_choose_two]
    ring
  rw [hT]
  generalize ((M / n : ℕ) : ℝ) = q at *
  generalize ((M % n : ℕ) : ℝ) = r at *
  rw [hN]
  ring

/-- `T` lies above each of its tangent lines. -/
lemma T_tangent (n M k : ℕ) (h0 : n = 0 → M = 0) :
    (2 * (k : ℝ) + 1) * M - n * ((k : ℝ) * (k + 1)) ≤ 2 * (T n M : ℝ) + M := by
  rw [T_identity]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have := h0 hn
    subst hn this
    simp
  · have hdm := Nat.div_add_mod M n
    have hlt := Nat.mod_lt M hn
    generalize M / n = q at *
    generalize M % n = r at *
    have hZ : (0 : ℤ) ≤ ((q : ℤ) - k) * (n * ((q : ℤ) - k - 1) + 2 * r) := by
      rcases lt_trichotomy q k with h | h | h
      · refine mul_nonneg_of_nonpos_of_nonpos (by omega) ?_
        have h1 : (q : ℤ) - k - 1 ≤ -2 := by omega
        have h2 : (n : ℤ) * ((q : ℤ) - k - 1) ≤ n * (-2) := mul_le_mul_of_nonneg_left h1 (by omega)
        omega
      · subst h; simp
      · refine mul_nonneg (by omega) (add_nonneg (mul_nonneg (by omega) (by omega)) (by omega))
    have hR : (0 : ℝ) ≤ ((q : ℝ) - k) * (n * ((q : ℝ) - k - 1) + 2 * r) := by exact_mod_cast hZ
    have hM : (M : ℝ) = n * q + r := by exact_mod_cast hdm.symm
    rw [hM]
    nlinarith

lemma kappa_self {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1) : kappa y y = 1 := by
  have hpi := pi_pos
  unfold kappa
  rw [real_inner_self_eq_norm_sq, hy]
  norm_num

lemma double_sum {n M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (hv : ∀ i, ‖v i‖ = 1) :
    ∑ i, ∑ j, kappa (v i) (v j) = 2 * (∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j)) + M := by
  rw [sum_all_eq (fun i j => kappa (v i) (v j)) (fun i j => kappa_comm _ _)]
  simp only [kappa_self (hv _), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

variable {d N : ℕ}

/-- The dimensions of pairwise orthogonal subspaces add up to at most `d`. -/
lemma sum_finrank_le {ι : Type*} [Fintype ι] (W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hW : ∀ s s', s ≠ s' → ∀ x ∈ W s, ∀ y ∈ W s', inner ℝ x y = 0) :
    ∑ s, Module.finrank ℝ (W s) ≤ d := by
  classical
  have hfam : OrthogonalFamily ℝ (fun s => W s) (fun s => (W s).subtypeₗᵢ) := by
    intro s s' hss x y
    exact hW s s' hss _ x.2 _ y.2
  have h := hfam.orthonormal_sigma_orthonormal (fun s => (stdOrthonormalBasis ℝ (W s)).orthonormal)
  have := h.linearIndependent.fintype_card_le_finrank
  simpa using this

/-- Lines inside one subspace, listed by a finite set of indices. -/
lemma bound_in_subspace (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hC : BoundInDim (Module.finrank ℝ W)) (I : Finset (Fin N)) (u : Fin N → EuclideanSpace ℝ (Fin d))
    (hu : ∀ i, ‖u i‖ = 1) (hI : ∀ i ∈ I, u i ∈ W) :
    2 * (T (Module.finrank ℝ W) I.card : ℝ) + I.card ≤ ∑ i ∈ I, ∑ j ∈ I, kappa (u i) (u j) := by
  classical
  let φ : Fin I.card ≃ I := I.equivFin.symm
  let L := (stdOrthonormalBasis ℝ W).repr
  let w : Fin I.card → EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) := fun k => L ⟨u (φ k), hI _ (φ k).2⟩
  have hw : ∀ k, ‖w k‖ = 1 := by
    intro k
    simp only [w]
    rw [LinearIsometryEquiv.norm_map]
    exact hu _
  have hk : ∀ k l, kappa (w k) (w l) = kappa (u (φ k)) (u (φ l)) := by
    intro k l
    unfold kappa
    simp only [w]
    rw [LinearIsometryEquiv.inner_map_map]
    rfl
  have h1 := hC I.card w hw
  have h2 := double_sum w hw
  simp only [hk] at h1 h2
  have h3 : ∑ k, ∑ l, kappa (u (φ k)) (u (φ l)) = ∑ i ∈ I, ∑ j ∈ I, kappa (u i) (u j) := by
    rw [← Finset.sum_coe_sort I (fun i => ∑ j ∈ I, kappa (u i) (u j)),
      ← Equiv.sum_comp φ (fun i : I => ∑ j ∈ I, kappa (u i) (u j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_coe_sort I (fun j => kappa (u (φ k)) (u j)),
      ← Equiv.sum_comp φ (fun j : I => kappa (u (φ k)) (u j))]
  rw [← h3, h2]
  linarith

/-- Lines in the union of pairwise orthogonal subspaces, if the bound is known in the dimension of each of them. -/
theorem union_of_parts {ι : Type*} [Fintype ι] (W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hW : ∀ s s', s ≠ s' → ∀ x ∈ W s, ∀ y ∈ W s', inner ℝ x y = 0)
    (hC : ∀ s, BoundInDim (Module.finrank ℝ (W s)))
    (u : Fin N → EuclideanSpace ℝ (Fin d)) (hu : ∀ i, ‖u i‖ = 1) (f : Fin N → ι) (hf : ∀ i, u i ∈ W (f i)) :
    (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (u i) (u j) := by
  classical
  let I : ι → Finset (Fin N) := fun s => univ.filter fun i => f i = s
  have hmem : ∀ s, ∀ i ∈ I s, u i ∈ W s := by
    intro s i hi
    have := (Finset.mem_filter.1 hi).2
    exact this ▸ hf i
  have h2 : ∑ i, ∑ j, kappa (u i) (u j) = ∑ s, ∑ i ∈ I s, ∑ j ∈ I s, kappa (u i) (u j) := by
    rw [← Finset.sum_fiberwise univ f (fun i => ∑ j, kappa (u i) (u j))]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i hi => ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hne : s ≠ f j := fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm⟩)
    unfold kappa
    rw [hW s (f j) hne _ (hmem s i hi) _ (hf j)]
    simp
  have h1 : ∀ s, (2 * ((N / d : ℕ) : ℝ) + 1) * (I s).card
      - (Module.finrank ℝ (W s) : ℝ) * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1))
      ≤ ∑ i ∈ I s, ∑ j ∈ I s, kappa (u i) (u j) := by
    intro s
    refine (T_tangent _ _ _ fun h0 => ?_).trans (bound_in_subspace (W s) (hC s) (I s) u hu (hmem s))
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hbot : W s = ⊥ := Submodule.finrank_eq_zero.1 h0
    have h3 := hmem s i hi
    rw [hbot, Submodule.mem_bot] at h3
    have h4 := hu i
    rw [h3, norm_zero] at h4
    norm_num at h4
  have hcard : ∑ s, ((I s).card : ℝ) = N := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (fun _ _ => by simp)
    rw [← Nat.cast_sum, ← this]
    simp
  have hdim : ∑ s, (Module.finrank ℝ (W s) : ℝ) ≤ d := by exact_mod_cast sum_finrank_le W hW
  have h3 := Finset.sum_le_sum fun s (_ : s ∈ univ) => h1 s
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hcard, ← h2, double_sum u hu] at h3
  have h4 := T_identity d N
  have h5 : (0 : ℝ) ≤ ((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by positivity
  have h6 := mul_le_mul_of_nonneg_right hdim h5
  linarith

/-- (d): the parts may have any dimension in which the bound is known for all numbers of lines. -/
theorem parts_of_known {ι : Type*} [Fintype ι] (W : ι → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hW : ∀ s s', s ≠ s' → ∀ x ∈ W s, ∀ y ∈ W s', inner ℝ x y = 0)
    (hC : ∀ s, BoundInDim (Module.finrank ℝ (W s)))
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin N → ι → EuclideanSpace ℝ (Fin d))
    (hv : ∀ i, ‖v i‖ = 1) (hx : ∀ i s, x i s ∈ W s) (hsum : ∀ i, v i = ∑ s, x i s)
    (hs : ∀ i j, i < j → (v i = v j ∨ v i = -v j) ∨
      (∀ s, 0 ≤ inner ℝ (x i s) (x j s)) ∨ (∀ s, inner ℝ (x i s) (x j s) ≤ 0)) :
    (T d N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  classical
  obtain ⟨f, hf, h⟩ := replace_all v x hv hsum
    (fun i m n hmn => hW m n hmn _ (hx i m) _ (hx i n)) (by
      intro i j hij
      have hoff : ∀ m n, m ≠ n → inner ℝ (x i m) (x j n) = 0 :=
        fun m n hmn => hW m n hmn _ (hx i m) _ (hx j n)
      rcases hs i j hij with h | h | h
      · exact Or.inl h
      · right; left
        intro m n
        by_cases hmn : m = n
        · subst hmn; exact h m
        · exact (hoff m n hmn).ge
      · right; right
        intro m n
        by_cases hmn : m = n
        · subst hmn; exact h m
        · exact (hoff m n hmn).le)
  refine le_trans (union_of_parts W hW hC (fun i => ‖x i (f i)‖⁻¹ • x i (f i)) (fun i => ?_) f (fun i => ?_)) h
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf i))]
  · exact Submodule.smul_mem _ _ (hx i (f i))

/-- The bound in the dimensions `0`, `1` and `2`. -/
theorem boundInDim_of_le_two {n : ℕ} (hn : n ≤ 2) : BoundInDim n := by
  intro M v hv
  refine parts (ι := Unit) (fun _ => ⊤) (fun s s' h => absurd rfl h) (fun _ => ?_) v (fun i _ => v i) hv
    (fun _ _ => Submodule.mem_top) (fun i => by simp) (fun i j _ => ?_)
  · rw [finrank_top]; simpa using hn
  · right
    rcases le_total 0 (inner ℝ (v i) (v j)) with h | h
    · exact Or.inl fun _ => h
    · exact Or.inr fun _ => h

end LineAngles

/-! ## Extra -/

namespace LineAngles
open Finset Real

variable {d N : ℕ}

/-- The value `T d N` is attained by the lines `e (i mod d)`. -/
theorem attained (hd : 0 < d) (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    ∑ i : Fin N, ∑ j ∈ Ioi i, kappa (e ⟨i % d, Nat.mod_lt _ hd⟩) (e ⟨j % d, Nat.mod_lt _ hd⟩) = (T d N : ℝ) := by
  classical
  have hpi := pi_pos
  let f : Fin N → Fin d := fun i => ⟨i % d, Nat.mod_lt _ hd⟩
  have hk : ∀ a b, kappa (e a) (e b) = if a = b then 1 else 0 := by
    intro a b
    split_ifs with h
    · rw [h]; exact kappa_self (e.norm_eq_one b)
    · unfold kappa; rw [e.inner_eq_zero h]; simp
  have h1 := sum_all_eq (fun i j => if f i = f j then (1 : ℝ) else 0) (fun i j => by simp only [eq_comm])
  rw [sum_eq_sq] at h1
  simp only [if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  have hcard : ∀ b : Fin d, (univ.filter fun i => f i = b).card = N / d ∨
      (univ.filter fun i => f i = b).card = N / d + 1 := by
    intro b
    have e1 : (univ.filter fun i => f i = b).card = N.count (· ≡ (b : ℕ) [MOD d]) := by
      rw [Nat.count_eq_card_filter_range, Finset.card_filter, Finset.card_filter,
        ← Fin.sum_univ_eq_sum_range (fun k => if k ≡ (b : ℕ) [MOD d] then 1 else 0) N]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : f i = b ↔ (i : ℕ) ≡ (b : ℕ) [MOD d] := by
        rw [Fin.ext_iff, Nat.ModEq, Nat.mod_eq_of_lt b.2]
      simp only [this]
    rw [e1, Nat.count_modEq_card _ hd]
    split_ifs <;> simp
  have h2 : ∀ b : Fin d, ((univ.filter fun i => f i = b).card : ℝ) ^ 2
      = (2 * ((N / d : ℕ) : ℝ) + 1) * ((univ.filter fun i => f i = b).card : ℝ)
        - ((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by
    intro b
    rcases hcard b with h | h
    · rw [h]; ring
    · rw [h]; push_cast; ring
  rw [Finset.sum_congr rfl fun b _ => h2 b, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_card] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h3 := T_identity d N
  have h4 : ∑ i : Fin N, ∑ j ∈ Ioi i, kappa (e ⟨i % d, Nat.mod_lt _ hd⟩) (e ⟨j % d, Nat.mod_lt _ hd⟩)
      = ∑ i, ∑ j ∈ Ioi i, if f i = f j then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hk _ _
  rw [h4]
  linarith

/-- Factorisation of a unit vector of the cone `x₀ x₃ = x₁ x₂`. -/
lemma cone_factor {a b c e : ℝ} (h : a * e = b * c) (h1 : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = 1) :
    ∃ z1 z2 w1 w2 : ℝ, z1 ^ 2 + z2 ^ 2 = 1 ∧ w1 ^ 2 + w2 ^ 2 = 1 ∧
      a = z1 * w1 ∧ b = z1 * w2 ∧ c = z2 * w1 ∧ e = z2 * w2 := by
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha hb
    exact ⟨0, 1, c, e, by norm_num, by linarith, by ring, by ring, by ring, by ring⟩
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    set r := √(a ^ 2 + b ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hpos
    have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    have e1 : a = r * (a / r) := by field_simp
    have e2 : b = r * (b / r) := by field_simp
    have e3 : c = (c * (a / r) + e * (b / r)) * (a / r) := by
      field_simp
      rw [hr2]
      linear_combination (-b) * h
    have e4 : e = (c * (a / r) + e * (b / r)) * (b / r) := by
      field_simp
      rw [hr2]
      linear_combination a * h
    have e5 : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
      field_simp
      rw [hr2]
    refine ⟨r, c * (a / r) + e * (b / r), a / r, b / r, ?_, e5, e1, e2, e3, e4⟩
    have e6 : c ^ 2 + e ^ 2 = (c * (a / r) + e * (b / r)) ^ 2 * ((a / r) ^ 2 + (b / r) ^ 2) := by
      calc c ^ 2 + e ^ 2 = ((c * (a / r) + e * (b / r)) * (a / r)) ^ 2
            + ((c * (a / r) + e * (b / r)) * (b / r)) ^ 2 := by rw [← e3, ← e4]
        _ = _ := by ring
    rw [e5, mul_one] at e6
    rw [← e6, hr2]
    linarith

/-- All lines of `ℝ⁴` in the cone `x₀ x₃ = x₁ x₂` (products of two vectors of the plane). -/
theorem cone (v : Fin N → EuclideanSpace ℝ (Fin 4)) (hv : ∀ i, ‖v i‖ = 1)
    (h : ∀ i, v i 0 * v i 3 = v i 1 * v i 2) :
    (T 4 N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  classical
  have hsq : ∀ i, v i 0 ^ 2 + v i 1 ^ 2 + v i 2 ^ 2 + v i 3 ^ 2 = 1 := by
    intro i
    have := EuclideanSpace.norm_sq_eq (v i)
    rw [hv i, Fin.sum_univ_four] at this
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at this
    linarith
  choose z1 z2 w1 w2 hz hw c0 c1 c2 c3 using fun i => cone_factor (h i) (hsq i)
  choose t ε ht1 ht2 hε hz1 hz2 using fun i => exists_pos (hz i)
  choose s δ hs1 hs2 hδ hw1 hw2 using fun i => exists_pos (hw i)
  obtain ⟨μ, hμ, -, -, -, hμ4⟩ := exists_plane_source (N := N) (0 : Fin 2) 1 (by decide) t ht1 ht2
  obtain ⟨ν, hν, -, -, -, hν4⟩ := exists_plane_source (N := N) (0 : Fin 2) 1 (by decide) s hs1 hs2
  let Φ : (Fin N → Fin 2) × (Fin N → Fin 2) → Fin N → Fin 4 := fun p i => finProdFinEquiv (p.1 i, p.2 i)
  have hΦ : Measurable Φ := measurable_of_countable _
  haveI : MeasureTheory.IsProbabilityMeasure ((μ.prod ν).map Φ) :=
    MeasureTheory.Measure.isProbabilityMeasure_map hΦ.aemeasurable
  refine averaging (K := Unit) (fun _ => ()) (fun _ => (μ.prod ν).map Φ) _ fun i j _ => ?_
  right; left
  refine ⟨rfl, ?_⟩
  rw [MeasureTheory.map_measureReal_apply hΦ (Set.toFinite _).measurableSet]
  have hset : Φ ⁻¹' {f | f i = f j} = {f | f i = f j} ×ˢ {f | f i = f j} := by
    ext p
    simp only [Φ, Set.mem_preimage, Set.mem_prod]
    change finProdFinEquiv (p.1 i, p.2 i) = finProdFinEquiv (p.1 j, p.2 j) ↔ p.1 i = p.1 j ∧ p.2 i = p.2 j
    rw [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  rw [hset, MeasureTheory.measureReal_prod_prod]
  have hin : inner ℝ (v i) (v j) = ((ε i * ε j) * cos ((t i - t j) * (π / 2)))
      * ((δ i * δ j) * cos ((s i - s j) * (π / 2))) := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [c0 i, c1 i, c2 i, c3 i, c0 j, c1 j, c2 j, c3 j, hz1 i, hz2 i, hw1 i, hw2 i, hz1 j, hz2 j, hw1 j,
      hw2 j, sub_mul, sub_mul, cos_sub, cos_sub]
    ring
  have habs : |inner ℝ (v i) (v j)| = |cos ((t i - t j) * (π / 2)) * cos ((s i - s j) * (π / 2))| := by
    have e1 : inner ℝ (v i) (v j) = (ε i * ε j) * (δ i * δ j)
        * (cos ((t i - t j) * (π / 2)) * cos ((s i - s j) * (π / 2))) := by rw [hin]; ring
    rw [e1, abs_mul, abs_mul (ε i * ε j), abs_mul (ε i), abs_mul (δ i), hε, hε, hδ, hδ, one_mul, one_mul, one_mul]
  have hprod := kap_mul_le (abs_cos_le_one ((t i - t j) * (π / 2))) (abs_cos_le_one ((s i - s j) * (π / 2)))
  rw [arcsin_abs_cos (by linarith [ht1 i, ht2 j]) (by linarith [ht2 i, ht1 j]),
    arcsin_abs_cos (by linarith [hs1 i, hs2 j]) (by linarith [hs2 i, hs1 j])] at hprod
  unfold kappa
  rw [habs]
  exact (mul_le_mul (hμ4 i j) (hν4 i j) MeasureTheory.measureReal_nonneg (abs_nonneg _)).trans hprod

/-- Lines of `ℝ⁴` around an axis `e`, if the bound is known in dimension three. -/
theorem around_axis (h3 : BoundInDim 3) (e : EuclideanSpace ℝ (Fin 4)) (he : ‖e‖ = 1)
    (v : Fin N → EuclideanSpace ℝ (Fin 4)) (hv : ∀ i, ‖v i‖ = 1) (h0 : ∀ i, 0 ≤ inner ℝ e (v i))
    (h : ∀ i j, i < j → 0 < inner ℝ e (v i) → 0 < inner ℝ e (v j) →
      inner ℝ e (v i) * inner ℝ e (v j) ≤ inner ℝ (v i) (v j)) :
    (T 4 N : ℝ) ≤ ∑ i, ∑ j ∈ Ioi i, kappa (v i) (v j) := by
  classical
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hne : e ≠ 0 := fun h => by simp [h] at he
  have hperp : ∀ y, inner ℝ e (y - inner ℝ e y • e) = 0 := by
    intro y
    rw [inner_sub_right, real_inner_smul_right, hee, mul_one, sub_self]
  let W : Bool → Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := fun s => if s then Submodule.span ℝ {e} else (Submodule.span ℝ {e})ᗮ
  let x : Fin N → Bool → EuclideanSpace ℝ (Fin 4) :=
    fun i s => if s then inner ℝ e (v i) • e else v i - inner ℝ e (v i) • e
  have hd1 : Module.finrank ℝ (Submodule.span ℝ {e}) = 1 := finrank_span_singleton hne
  have hd2 : Module.finrank ℝ (Submodule.span ℝ {e})ᗮ = 3 := by
    have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {e})
    rw [hd1, finrank_euclideanSpace, Fintype.card_fin] at this
    omega
  refine parts_of_known W ?_ ?_ v x hv ?_ ?_ ?_
  · intro s s' hss y hy z hz
    cases s <;> cases s'
    · exact absurd rfl hss
    · exact Submodule.inner_left_of_mem_orthogonal (K := Submodule.span ℝ {e}) hz hy
    · exact Submodule.inner_right_of_mem_orthogonal (K := Submodule.span ℝ {e}) hy hz
    · exact absurd rfl hss
  · intro s
    cases s
    · change BoundInDim (Module.finrank ℝ (Submodule.span ℝ {e})ᗮ)
      rw [hd2]; exact h3
    · change BoundInDim (Module.finrank ℝ (Submodule.span ℝ {e}))
      rw [hd1]; exact boundInDim_of_le_two (by norm_num)
  · intro i s
    cases s
    · change v i - inner ℝ e (v i) • e ∈ (Submodule.span ℝ {e})ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hperp _
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
  · intro i
    simp [x]
  · intro i j hij
    right
    have p1 : inner ℝ (x i true) (x j true) = inner ℝ e (v i) * inner ℝ e (v j) := by
      change inner ℝ (inner ℝ e (v i) • e) (inner ℝ e (v j) • e) = _
      rw [real_inner_smul_left, real_inner_smul_right, hee]; ring
    have p2 : inner ℝ (x i false) (x j false) = inner ℝ (v i) (v j) - inner ℝ e (v i) * inner ℝ e (v j) := by
      change inner ℝ (v i - inner ℝ e (v i) • e) (v j - inner ℝ e (v j) • e) = _
      rw [inner_sub_left, real_inner_smul_left, hperp, mul_zero, sub_zero, inner_sub_right, real_inner_smul_right,
        real_inner_comm e (v i)]
      ring
    simp only [Bool.forall_bool, p1, p2]
    rcases (h0 i).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul]
      rcases le_total 0 (inner ℝ (v i) (v j)) with h2 | h2
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    · rcases (h0 j).eq_or_lt with h2 | h2
      · rw [← h2, mul_zero]
        rcases le_total 0 (inner ℝ (v i) (v j)) with h2 | h2
        · left; constructor <;> linarith
        · right; constructor <;> linarith
      · left
        exact ⟨by linarith [h i j hij h1 h2], mul_nonneg h1.le h2.le⟩

end LineAngles

/-! ## Proofs -/

namespace LineAngles.Proofs
open Finset Real

theorem boundIsAttained : BoundIsAttained := by
  intro d N hd e
  rw [angleSum_eq, attained hd e]
  rfl

theorem coordinatePlanes : CoordinatePlanes := by
  intro d e M w hw hG
  exact (angleSum_le_iff w).2 (planar e w hw hG)

theorem productCone : ProductCone := by
  intro M w hw hG
  exact (angleSum_le_iff w).2 (cone w hw hG)

theorem theorem5 : Theorem5 := by
  intro d N G ι _ v x hG hv hsum horth hx hs
  obtain ⟨f, hf, h⟩ := replace_all v x hv hsum horth hs
  -- the components that were chosen, as vectors of `G`
  have hch : ∀ i, ∃ y ∈ G, ‖y‖ = 1 ∧ SameLine (‖x i (f i)‖⁻¹ • x i (f i)) y := by
    intro i
    rcases hx i (f i) with h0 | ⟨y, hy, c, hy1, hc⟩
    · exact absurd h0 (hf i)
    · refine ⟨y, hy, hy1, ?_⟩
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hf i (by rw [hc, zero_smul])
      rw [hc, norm_smul, hy1, mul_one, smul_smul, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne hc0 with h | h
      · right
        rw [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ hc0, neg_one_smul]
      · left
        rw [abs_of_pos h, inv_mul_cancel₀ hc0, one_smul]
  choose y hyG hy1 hyx using hch
  have hk : ∀ i j, kappa (‖x i (f i)‖⁻¹ • x i (f i)) (‖x j (f j)‖⁻¹ • x j (f j)) = kappa (y i) (y j) := by
    intro i j
    unfold kappa
    rcases hyx i with h1 | h1 <;> rcases hyx j with h2 | h2 <;> rw [h1, h2] <;> simp
  simp only [hk] at h
  exact (angleSum_le_iff v).2 (((angleSum_le_iff y).1 (hG N y hy1 hyG)).trans h)

theorem nonnegativeCoordinates : NonnegativeCoordinates := by
  intro d N e v hv h
  exact (angleSum_le_iff v).2 (orthant e v hv h)

lemma boundInDim_of_conjecture {n : ℕ} (h : Conjecture n) : BoundInDim n :=
  fun M w hw => (angleSum_le_iff w).1 (h M w hw fun _ => Set.mem_univ _)

theorem orthogonalParts : OrthogonalParts := by
  intro d N ι _ W v x hW hd hv hx hsum hs
  refine (angleSum_le_iff v).2 (parts_of_known W hW (fun s => ?_) v x hv hx hsum hs)
  rcases hd s with h | h
  · exact boundInDim_of_le_two h
  · exact boundInDim_of_conjecture h

theorem oneCommonPart : OneCommonPart := by
  intro d N ι _ W v x hW hd hv hx hsum hs
  exact (angleSum_le_iff v).2 (one_common_part W hW hd v x hv hx hsum hs)

theorem planesAndOneLine : PlanesAndOneLine := by
  intro d N ι E t v hE hd hv h
  exact (angleSum_le_iff v).2 (planes_and_line E t v hE hd hv h)

theorem blocksTheorem : Blocks := by
  intro d N e v hv h
  exact (angleSum_le_iff v).2 (blocks e v hv (Joined e v) (fun _ _ _ => Iff.rfl) h)

theorem aroundAnAxis : AroundAnAxis := by
  intro h3 N e v he hv h0 h
  exact (angleSum_le_iff v).2 (around_axis (boundInDim_of_conjecture h3) e he v hv h0 h)

end LineAngles.Proofs

#print axioms LineAngles.Proofs.boundIsAttained
#print axioms LineAngles.Proofs.coordinatePlanes
#print axioms LineAngles.Proofs.productCone
#print axioms LineAngles.Proofs.theorem5
#print axioms LineAngles.Proofs.nonnegativeCoordinates
#print axioms LineAngles.Proofs.orthogonalParts
#print axioms LineAngles.Proofs.oneCommonPart
#print axioms LineAngles.Proofs.planesAndOneLine
#print axioms LineAngles.Proofs.blocksTheorem
#print axioms LineAngles.Proofs.aroundAnAxis
