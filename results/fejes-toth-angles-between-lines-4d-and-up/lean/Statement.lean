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
