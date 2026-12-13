import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/- Local application of the Schanuel inequality for 2k arguments.
   OpenAI math, 0a7d702ba75db81ba09de7600adeefcd637588c1,
   lean/OAI/NumberTheory/Transcendence/Schanuel.lean, lines 12–15.
   The lower bound is an explicit input. No external axioms are declared here.
   The finite-variable dimension strategy is due to the #967 forum and LordMike.
   The maximization argument is from the R2 reduction. See the wiki credits below. -/

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Tactic.LinearCombination

/- A local consequence for the summands in Erdos 967.
   The phase dimension argument is due to the prior forum and LTS reductions.
   We use an arbitrary omitted prime. One specialization certifies that the
   obstruction polynomial is nonzero for every choice. -/

open scoped ComplexConjugate
open MvPolynomial

namespace Pair967

def independent (x y : ℂ) : Prop :=
  AlgebraicIndependent ℚ (fun b : Bool => if b then x else y)

theorem relation {x y z : ℂ} {p q r : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hx : (q : ℂ) ^ 2 * (x * conj x) = 1)
    (hy : (r : ℂ) ^ 2 * (y * conj y) = 1)
    (hz : (p : ℂ) ^ 2 * (z * conj z) = 1)
    (hind : independent x y) : 1 + x + y + z ≠ 0 := by
  intro h
  have he : z = -(1 + x + y) := by linear_combination h
  rw [he, map_neg, map_add, map_add, map_one, neg_mul_neg] at hz
  have hc : (q : ℂ)^2 * (r : ℂ)^2 * x * y * (1 + conj x + conj y) =
      (q : ℂ)^2 * (r : ℂ)^2 * x * y + (r : ℂ)^2 * y + (q : ℂ)^2 * x := by
    linear_combination (r : ℂ)^2 * y * hx + (q : ℂ)^2 * x * hy
  let F : MvPolynomial Bool ℚ :=
    (p : MvPolynomial Bool ℚ)^2 * (1 + X true + X false) *
      ((q : MvPolynomial Bool ℚ)^2 * (r : MvPolynomial Bool ℚ)^2 * X true * X false +
        (r : MvPolynomial Bool ℚ)^2 * X false + (q : MvPolynomial Bool ℚ)^2 * X true) -
        (q : MvPolynomial Bool ℚ)^2 * (r : MvPolynomial Bool ℚ)^2 * X true * X false
  have hF : F = 0 := by
    unfold independent at hind
    apply hind.eq_zero_of_aeval_eq_zero F
    simp only [F, map_mul, map_add, map_natCast, map_sub, map_pow, map_one, aeval_X,
      Bool.false_eq_true, if_true, if_false]
    rw [← hc]
    linear_combination (q : ℂ)^2 * (r : ℂ)^2 * x * y * hz
  have htest := congrArg (aeval (R := ℚ) (fun b : Bool => if b then (1 : ℚ) else 0)) hF
  simp [F, hp, hq] at htest

noncomputable def term (t : ℝ) (n : ℕ) : ℂ :=
  1 / (n : ℂ) ^ (1 + t * Complex.I : ℂ)

theorem paired (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (n : ℂ)^2 * (term t n * conj (term t n)) = 1 := by
  have ha : (n : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_pos.ne
  have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold term
  have hc := Complex.cpow_conj (n : ℂ) (1 + t * Complex.I : ℂ) ha
  rw [map_natCast] at hc
  rw [map_div₀, map_one, ← hc, div_mul_div_comm, one_mul, ← Complex.cpow_add _ _ nz, one_div]
  have e : (1 + t * Complex.I : ℂ) + conj (1 + t * Complex.I : ℂ) = 2 := by
    simp only [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [e, show (2 : ℂ) = ((2 : ℕ) : ℂ) from by norm_num, Complex.cpow_natCast]
  exact mul_inv_cancel₀ (pow_ne_zero _ nz)

theorem rank_suffices (t : ℝ)
    (rank : t ≠ 0 → independent (term t 2) (term t 3) ∨
      independent (term t 2) (term t 5) ∨ independent (term t 3) (term t 5)) :
    1 + (∑ n ∈ ({2,3,5} : Finset ℕ), term t n) ≠ 0 := by
  by_cases ht : t = 0
  · subst t
    norm_num [term, Complex.cpow_one]
  have h2 := paired t (by decide : (2 : ℕ) ≠ 0)
  have h3 := paired t (by decide : (3 : ℕ) ≠ 0)
  have h5 := paired t (by decide : (5 : ℕ) ≠ 0)
  intro h
  norm_num [Finset.sum_insert, Finset.sum_singleton] at h
  rcases rank ht with h23 | h25 | h35
  · apply relation (by decide) (by decide) h2 h3 h5 h23
    linear_combination h
  · apply relation (by decide) (by decide) h2 h5 h3 h25
    linear_combination h
  · apply relation (by decide) (by decide) h3 h5 h2 h35
    linear_combination h

end Pair967

namespace Rank967
open IntermediateField

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/reductions/Erdos967.erdos_967.variants.finite.R1.lean#L74-L116 (via LTS Wiki)
lemma trdeg_adjoin_le {S : Set ℂ} {ι : Type} [Fintype ι] (t : ι → ℂ) (hTS : Set.range t ⊆ S)
    (halg : ∀ s ∈ S, IsAlgebraic (adjoin ℚ (Set.range t)) s) :
    Algebra.trdeg ℚ (adjoin ℚ S) ≤ (Fintype.card ι : Cardinal) := by
  open IntermediateField.algebraAdjoinAdjoin in
  have h1 : Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range t)) ≤ (Fintype.card ι : Cardinal) := by
    have hB : Algebra.adjoin ℚ (Set.range t) = (MvPolynomial.aeval t).range :=
      Algebra.adjoin_range_eq_range_aeval ℚ t
    let f : MvPolynomial ι ℚ →ₐ[ℚ] Algebra.adjoin ℚ (Set.range t) :=
      (MvPolynomial.aeval t).codRestrict _ (fun p => by rw [hB]; exact ⟨p, rfl⟩)
    have hf : Function.Surjective f := by
      rintro ⟨b, hb⟩
      rw [hB] at hb
      obtain ⟨p, hp⟩ := hb
      exact ⟨p, Subtype.ext hp⟩
    have := trdeg_le_of_surjective f hf
    rw [MvPolynomial.trdeg_of_isDomain] at this
    simpa using this
  have hBK : Algebra.adjoin ℚ (Set.range t) ≤ (adjoin ℚ S).toSubalgebra :=
    Algebra.adjoin_le (fun x hx => subset_adjoin ℚ S (hTS hx))
  let _ : Algebra (Algebra.adjoin ℚ (Set.range t)) (adjoin ℚ S) :=
    (Subalgebra.inclusion hBK).toAlgebra
  have : IsScalarTower ℚ (Algebra.adjoin ℚ (Set.range t)) (adjoin ℚ S) :=
    Subalgebra.inclusion.isScalarTower_left hBK _
  have : FaithfulSMul (Algebra.adjoin ℚ (Set.range t)) (adjoin ℚ S) :=
    Subalgebra.inclusion.faithfulSMul hBK
  have hle : adjoin ℚ S ≤ (algebraicClosure (adjoin ℚ (Set.range t)) ℂ).restrictScalars ℚ := by
    rw [adjoin_le_iff]
    intro s hs
    exact mem_algebraicClosure_iff.mpr (halg s hs)
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) (adjoin ℚ S) := by
    refine ⟨fun x => ?_⟩
    have hx : IsAlgebraic (adjoin ℚ (Set.range t)) (x : ℂ) :=
      mem_algebraicClosure_iff.mp (hle x.2)
    have hx' : IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) (x : ℂ) :=
      (IsFractionRing.isAlgebraic_iff (Algebra.adjoin ℚ (Set.range t))
        (adjoin ℚ (Set.range t)) ℂ).mpr hx
    let g : (adjoin ℚ S) →ₐ[Algebra.adjoin ℚ (Set.range t)] ℂ :=
      { (adjoin ℚ S).val.toRingHom with commutes' := fun _ => rfl }
    exact (isAlgebraic_algHom_iff g Subtype.val_injective).mp hx'
  have h2 := trdeg_add_eq ℚ (Algebra.adjoin ℚ (Set.range t)) (A := adjoin ℚ S)
  rw [trdeg_eq_zero (R := Algebra.adjoin ℚ (Set.range t)) (A := adjoin ℚ S), add_zero] at h2
  rw [← h2]
  exact h1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/reductions/Erdos967.erdos_967.variants.finite.R1.lean#L119-L120 (via LTS Wiki)
lemma alg_mem (F : IntermediateField ℚ ℂ) {x : ℂ} (hx : x ∈ F) : IsAlgebraic F x :=
  isAlgebraic_algebraMap (⟨x, hx⟩ : F)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/reductions/Erdos967.erdos_967.variants.finite.R1.lean#L123-L129 (via LTS Wiki)
lemma alg_mono {E F : IntermediateField ℚ ℂ} (h : E ≤ F) {x : ℂ} (hx : IsAlgebraic E x) :
    IsAlgebraic F x := by
  obtain ⟨q, hq0, hq⟩ := hx
  refine ⟨q.map (IntermediateField.inclusion h : E →+* F), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (RingHom.injective _)).mpr hq0
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/reductions/Erdos967.erdos_967.variants.finite.R1.lean#L265-L310 (via LTS Wiki)
lemma upper {k : ℕ} (L : Fin k → ℂ) (hL0 : ∀ i, L i ≠ 0)
    (hexp : ∀ i, ∃ n : ℕ, Complex.exp (L i) = n) (c : ℂ) (I : Finset (Fin k))
    (hI : I.card + 2 ≤ k)
    (halg : ∀ l, IsAlgebraic
      (adjoin ℚ ((fun i => Complex.exp (c * L i)) '' (I : Set (Fin k))))
      (Complex.exp (c * L l))) :
    Algebra.trdeg ℚ (adjoin ℚ (Set.range (Fin.append L (fun i => c * L i)) ∪
      Set.range (Complex.exp ∘ Fin.append L (fun i => c * L i)))) ≤
      ((k + (1 + I.card) : ℕ) : Cardinal) := by
  obtain ⟨i0⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hcard : Fintype.card (Fin k ⊕ (Unit ⊕ I)) = k + (1 + I.card) := by simp
  rw [← hcard]
  refine trdeg_adjoin_le
    (Sum.elim L (Sum.elim (fun _ => c * L i0) (fun l : I => Complex.exp (c * L l)))) ?_ ?_
  · rintro _ ⟨(i | ⟨⟨⟩⟩ | l), rfl⟩
    · exact Or.inl ⟨Fin.castAdd k i, by simp⟩
    · exact Or.inl ⟨Fin.natAdd k i0, Fin.append_right L _ i0⟩
    · exact Or.inr ⟨Fin.natAdd k l, congrArg Complex.exp (Fin.append_right L _ (l : Fin k))⟩
  · set F := adjoin ℚ (Set.range
      (Sum.elim L (Sum.elim (fun _ => c * L i0) (fun l : I => Complex.exp (c * L l))))) with hF
    have mL : ∀ i, L i ∈ F := fun i => subset_adjoin ℚ _ ⟨Sum.inl i, rfl⟩
    have mM0 : c * L i0 ∈ F := subset_adjoin ℚ _ ⟨Sum.inr (Sum.inl ()), rfl⟩
    have mM : ∀ i, c * L i ∈ F := by
      intro i
      have : c * L i = c * L i0 * L i / L i0 := by
        have := hL0 i0
        field_simp
      rw [this]
      exact div_mem (mul_mem mM0 (mL i)) (mL i0)
    have hsub : adjoin ℚ ((fun i => Complex.exp (c * L i)) '' (I : Set (Fin k))) ≤ F := by
      rw [adjoin_le_iff]
      rintro _ ⟨l, hl, rfl⟩
      exact subset_adjoin ℚ _ ⟨Sum.inr (Sum.inr ⟨l, hl⟩), rfl⟩
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · induction j using Fin.addCases with
      | left i => rw [Fin.append_left]; exact alg_mem _ (mL i)
      | right i => rw [Fin.append_right]; exact alg_mem _ (mM i)
    · induction j using Fin.addCases with
      | left i =>
        rw [Function.comp_apply, Fin.append_left]
        obtain ⟨n, hn⟩ := hexp i
        rw [hn]
        exact alg_mem _ (IntermediateField.natCast_mem _ n)
      | right i =>
        rw [Function.comp_apply, Fin.append_right]
        exact alg_mono hsub (halg i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/reductions/Erdos967.erdos_967.variants.finite.R2.lean#L177-L188 (via LTS Wiki)
lemma exists_max {m : ℕ} (z : Fin m → ℂ) :
    ∃ I : Finset (Fin m), AlgebraicIndepOn ℚ z (I : Set (Fin m)) ∧
      ∀ J : Finset (Fin m), AlgebraicIndepOn ℚ z (J : Set (Fin m)) → J.card ≤ I.card := by
  classical
  have hne : (Finset.univ.filter
      (fun J : Finset (Fin m) => AlgebraicIndepOn ℚ z (J : Set (Fin m)))).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Finset.coe_empty]
    exact algebraicIndependent_empty_type
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  exact ⟨I, (Finset.mem_filter.mp hI).2,
    fun J hJ => hmax J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/reductions/Erdos967.erdos_967.variants.finite.R2.lean#L191-L210 (via LTS Wiki)
lemma alg_of_max {m : ℕ} (z : Fin m → ℂ) (I : Finset (Fin m))
    (hI : AlgebraicIndepOn ℚ z (I : Set (Fin m)))
    (hmax : ∀ J : Finset (Fin m), AlgebraicIndepOn ℚ z (J : Set (Fin m)) → J.card ≤ I.card)
    (l : Fin m) :
    IsAlgebraic (IntermediateField.adjoin ℚ (z '' (I : Set (Fin m)))) (z l) := by
  open IntermediateField.algebraAdjoinAdjoin in
  classical
  by_cases hl : l ∈ I
  · exact isAlgebraic_algebraMap (⟨z l, IntermediateField.subset_adjoin ℚ _ ⟨l, hl, rfl⟩⟩ :
      IntermediateField.adjoin ℚ (z '' (I : Set (Fin m))))
  · by_contra hna
    have htr : Transcendental (Algebra.adjoin ℚ (z '' (I : Set (Fin m)))) (z l) := by
      intro ha
      exact hna ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin ℚ (z '' (I : Set (Fin m))))
        (IntermediateField.adjoin ℚ (z '' (I : Set (Fin m)))) ℂ).mp ha)
    have h1 := hI.insert htr
    rw [← Finset.coe_insert] at h1
    have h2 := hmax _ h1
    rw [Finset.card_insert_of_notMem hl] at h2
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/proofs/ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H2.lean#L1330-L1343 (support for LTS Wiki declaration 2360398)
private lemma padicValRat_prime_zpow_self {p : ℕ} (hp : p.Prime) (n : ℤ) :
    haveI := Fact.mk hp
    padicValRat p ((p : ℚ) ^ n) = n := by
  have := Fact.mk hp
  rw [padicValRat.zpow, padicValRat.self hp.one_lt, mul_one]

private lemma padicValRat_prime_zpow_other {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℤ) :
    haveI := Fact.mk hp
    padicValRat p ((q : ℚ) ^ n) = 0 := by
  have := Fact.mk hp
  rw [padicValRat.zpow, padicValRat.of_nat, mul_eq_zero]
  right
  have : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  simp [padicValNat.eq_zero_of_not_dvd this]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/proofs/ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H2.lean#L1346-L1372 (via LTS Wiki)
lemma int_log_rel_first {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) {n₀ n₁ n₂ : ℤ}
    (h : (n₀ : ℝ) * Real.log p + n₁ * Real.log q + n₂ * Real.log r = 0) : n₀ = 0 := by
  have := Fact.mk hp
  set Q : ℚ := (p : ℚ) ^ n₀ * (q : ℚ) ^ n₁ * (r : ℚ) ^ n₂ with hQ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hz : ∀ (a : ℕ) (n : ℤ), (0 : ℝ) < a → ((a : ℝ) ^ n) = Real.exp (n * Real.log a) := by
    intro a n ha
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos ha, mul_comm]
  have hQ1 : (Q : ℝ) = 1 := by
    rw [hQ]
    push_cast
    rw [hz p n₀ hp0, hz q n₁ hq0, hz r n₂ hr0, ← Real.exp_add, ← Real.exp_add, h, Real.exp_zero]
  have hQ1' : Q = 1 := by exact_mod_cast hQ1
  have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hqne : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hrne : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hv : padicValRat p Q = n₀ := by
    rw [hQ, padicValRat.mul (mul_ne_zero (zpow_ne_zero _ hpne) (zpow_ne_zero _ hqne)) (zpow_ne_zero _ hrne),
      padicValRat.mul (zpow_ne_zero _ hpne) (zpow_ne_zero _ hqne),
      padicValRat_prime_zpow_self hp, padicValRat_prime_zpow_other hp hq hpq,
      padicValRat_prime_zpow_other hp hr hpr]
    ring
  rw [hQ1', padicValRat.one] at hv
  exact hv.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24d7486b23ef7f750e801a3fea6663daa560cf3c/proofs/ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H2.lean#L1375-L1417 (via LTS Wiki)
lemma linearIndependent_log_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    LinearIndependent ℚ ![((Real.log p : ℝ) : ℂ), ((Real.log q : ℝ) : ℂ), ((Real.log r : ℝ) : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Rat.smul_def] at hg
  have hreal : ((g 0 : ℝ) * Real.log p + (g 1 : ℝ) * Real.log q + (g 2 : ℝ) * Real.log r) = 0 := by
    have h' := congrArg Complex.re hg
    simp only [Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at h'
    exact h'
  -- clear denominators
  set d : ℕ := (g 0).den * (g 1).den * (g 2).den with hd
  have hdpos : (0 : ℚ) < d := by
    rw [hd]; push_cast; positivity
  have hint : ∀ a : ℚ, a.den ∣ d → ∃ n : ℤ, a * d = n := by
    intro a hdvd
    refine ⟨(a * d).num, ?_⟩
    have hden : (a * d).den = 1 := by
      obtain ⟨k, hk⟩ := hdvd
      rw [hk]; push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num, ← Int.cast_natCast k, ← Int.cast_mul]
      exact Rat.den_intCast _
    exact (Rat.coe_int_num_of_den_eq_one hden).symm
  obtain ⟨n₀, h₀⟩ := hint (g 0) (Dvd.intro ((g 1).den * (g 2).den) (by rw [hd]; ring))
  obtain ⟨n₁, h₁⟩ := hint (g 1) (Dvd.intro ((g 0).den * (g 2).den) (by rw [hd]; ring))
  obtain ⟨n₂, h₂⟩ := hint (g 2) (Dvd.intro_left _ (by rw [hd]))
  have hrel : (n₀ : ℝ) * Real.log p + n₁ * Real.log q + n₂ * Real.log r = 0 := by
    have e₀ : (n₀ : ℝ) = (g 0 : ℝ) * d := by exact_mod_cast h₀.symm
    have e₁ : (n₁ : ℝ) = (g 1 : ℝ) * d := by exact_mod_cast h₁.symm
    have e₂ : (n₂ : ℝ) = (g 2 : ℝ) * d := by exact_mod_cast h₂.symm
    rw [e₀, e₁, e₂]
    linear_combination (d : ℝ) * hreal
  have z₀ : n₀ = 0 := int_log_rel_first hp hq hr hpq hpr hrel
  have z₁ : n₁ = 0 := int_log_rel_first (n₀ := n₁) (n₁ := n₀) (n₂ := n₂) hq hp hr hpq.symm hqr (by linear_combination hrel)
  have z₂ : n₂ = 0 := int_log_rel_first (n₀ := n₂) (n₁ := n₀) (n₂ := n₁) hr hp hq hpr.symm hqr.symm (by linear_combination hrel)
  have hdne : (d : ℚ) ≠ 0 := hdpos.ne'
  intro i
  fin_cases i
  · simpa [z₀, hdne] using h₀
  · simpa [z₁, hdne] using h₁
  · simpa [z₂, hdne] using h₂

-- An arbitrary nonreal multiplier handles the actual summands directly.
-- Compare https://wiki.lefttosolve.com/api/decl/956865 for the imaginary case.
lemma double_independence {k : ℕ} (L : Fin k → ℂ) (hL : LinearIndependent ℚ L)
    (hr : ∀ i, (L i).im = 0) (c : ℂ) (hc : c.im ≠ 0) :
    LinearIndependent ℚ (Fin.append L (fun i => c * L i)) := by
  rw [Fintype.linearIndependent_iff] at hL ⊢
  intro g hg
  rw [Fin.sum_univ_add] at hg
  simp only [Fin.append_left, Fin.append_right, Rat.smul_def] at hg
  let A (f : Fin k → ℚ) : ℂ := ∑ i, (f i : ℂ) * L i
  have realA (f : Fin k → ℚ) : (A f).im = 0 := by
    simp [A, Complex.im_sum, Complex.mul_im, hr]
  let a := fun i => g (Fin.castAdd k i)
  let b := fun i => g (Fin.natAdd k i)
  have he : A a + c * A b = 0 := by
    unfold A
    rw [Finset.mul_sum]
    refine Eq.trans ?_ hg
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hb : A b = 0 := by
    have him := congrArg Complex.im he
    simp only [Complex.add_im, Complex.mul_im, realA, mul_zero, zero_add, Complex.zero_im] at him
    exact Complex.ext (by simpa using (mul_eq_zero.mp him).resolve_left hc)
      (by simpa using realA b)
  rw [hb, mul_zero, add_zero] at he
  intro i
  induction i using Fin.addCases with
  | left i => exact hL a (by simpa only [Rat.smul_def] using he) i
  | right i => exact hL b (by simpa only [Rat.smul_def] using hb) i

theorem independent_summands {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hli : LinearIndependent ℚ (fun i => (Real.log (p i) : ℂ)))
    (t : ℝ) (ht : t ≠ 0)
    (lower : ∀ z : Fin (k+k) → ℂ, LinearIndependent ℚ z →
      ((k+k : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪
        Set.range (Complex.exp ∘ z)))) :
    ∃ I : Finset (Fin k), k ≤ I.card + 1 ∧
      AlgebraicIndepOn ℚ (fun i => Pair967.term t (p i)) (I : Set (Fin k)) := by
  let L : Fin k → ℂ := fun i => Real.log (p i)
  let c : ℂ := -(1 + t * Complex.I)
  have hc : c.im ≠ 0 := by simp [c, ht]
  have hL : ∀ i, L i ≠ 0 := by
    intro i
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast (hp i).one_lt)).ne'
  have hex : ∀ i, ∃ n : ℕ, Complex.exp (L i) = n := by
    intro i
    refine ⟨p i, ?_⟩
    simp only [L, ← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast (hp i).pos :
      (0 : ℝ) < p i), Complex.ofReal_natCast]
  let x := fun i => Complex.exp (c * L i)
  have heq : (fun i => Pair967.term t (p i)) = x := by
    funext i
    have hn : (p i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hp i).ne_zero
    simp only [Pair967.term, Complex.cpow_def_of_ne_zero hn, one_div, x, c, L,
      Complex.ofReal_log (Nat.cast_nonneg (p i)), Complex.ofReal_natCast,
      neg_mul, Complex.exp_neg]
    rw [mul_comm]
  rw [heq]
  obtain ⟨I, hi, hmax⟩ := exists_max x
  refine ⟨I, ?_, hi⟩
  by_contra h
  have lo := lower _ (double_independence L hli (fun i => Complex.ofReal_im _) c hc)
  have up := upper L hL hex c I (by omega) (alg_of_max x I hi hmax)
  have hh : k+k ≤ k+(1+I.card) := by exact_mod_cast lo.trans up
  omega

lemma obtain_pair (x : Fin 3 → ℂ) (I : Finset (Fin 3)) (hs : 3 ≤ I.card + 1)
    (hI : AlgebraicIndepOn ℚ x (I : Set (Fin 3))) :
    Pair967.independent (x 0) (x 1) ∨ Pair967.independent (x 0) (x 2) ∨
      Pair967.independent (x 1) (x 2) := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < I.card by omega)
  have aux (a b : Fin 3) (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ b) :
      Pair967.independent (x a) (x b) := by
    let f : Bool → (I : Set (Fin 3)) := fun b' => if b' then ⟨a, ha⟩ else ⟨b, hb⟩
    have hf : Function.Injective f := by
      intro u v huv
      have hv := congrArg Subtype.val huv
      cases u <;> cases v
      · rfl
      · exact False.elim (hne hv.symm)
      · exact False.elim (hne hv)
      · rfl
    have h := hI.comp f hf
    have eq : (fun d : Bool => if d then x a else x b) =
        (fun i : (I : Set (Fin 3)) => x i) ∘ f := by funext d; cases d <;> rfl
    unfold Pair967.independent
    rw [eq]
    exact h
  obtain ⟨a, b, hab, h⟩ : ∃ a b : Fin 3, a < b ∧ Pair967.independent (x a) (x b) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, aux i j hi hj hij⟩
    · exact ⟨j, i, h, aux j i hj hi hij.symm⟩
  fin_cases a <;> fin_cases b <;> norm_num at hab
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

set_option maxHeartbeats 600000 in
theorem three_primes
    (lower : ∀ z : Fin 6 → ℂ, LinearIndependent ℚ z →
      ((6 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪
        Set.range (Complex.exp ∘ z)))) :
    ∀ t : ℝ, 1 + (∑ n ∈ ({2,3,5} : Finset ℕ), Pair967.term t n) ≠ 0 := by
  intro t
  apply Pair967.rank_suffices
  intro ht
  let p : Fin 3 → ℕ := ![2,3,5]
  have hp : ∀ i, (p i).Prime := by unfold p; decide
  have hL : LinearIndependent ℚ (fun i => (Real.log (p i) : ℂ)) := by
    have h := linearIndependent_log_three_primes (hp 0) (hp 1) (hp 2)
      (by unfold p; decide) (by unfold p; decide) (by unfold p; decide)
    have heq : (fun i => (Real.log (p i) : ℂ)) =
        ![(Real.log (p 0) : ℂ), (Real.log (p 1) : ℂ), (Real.log (p 2) : ℂ)] := by
      funext i; fin_cases i <;> rfl
    rw [heq]
    exact h
  obtain ⟨I, hs, hI⟩ := independent_summands p hp hL t ht lower
  have ha := obtain_pair (fun i => Pair967.term t (p i)) I hs hI
  simpa only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using ha

end Rank967

#print axioms Rank967.independent_summands
#print axioms Rank967.three_primes
