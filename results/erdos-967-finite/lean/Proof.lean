import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/- Local deduction of the finite Erdős–Ingham statement from the published Schanuel inequality.
   The inequality is an explicit input to all_sums below. This file is not a standalone proof.
   OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1, Schanuel.lean, lines 12–15.
   AMeiburg forum post 7834 and LordMike proposed dimension plus conjugation.
   The algebra here eliminates one prime by specializing the padded resultant modulo that prime.
   See inline credits for the dimension and factorization helpers from LTS Wiki. -/

open scoped ComplexConjugate

namespace Pair967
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

end Rank967

section
/- A specialization criterion for the two polynomials arising from a sum and its
   complex conjugate in Erdos 967. In the intended use, R is a polynomial ring over
   the integers in the other prime variables and rho reduces coefficients modulo p.
   The evaluation homomorphism need only preserve one explicit nonzero element. -/

open Polynomial

namespace Local967

variable {R S K : Type*} [CommRing R] [CommRing S] [IsDomain S] [Field K]

theorem survives_reduction (f g : R[X]) (m n : ℕ) (rho : R →+* S) (c : S)
    (hc : c ≠ 0) (hf : rho (f.coeff m) ≠ 0) (hg : g.map rho = C c) :
    rho (f.resultant g m n) ≠ 0 := by
  rw [← resultant_map_map, hg, resultant_C_right, coeff_map]
  exact mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hc)

theorem common_zero (f g : R[X]) {m n : ℕ} (hm : f.natDegree ≤ m)
    (hn : g.natDegree ≤ n) (hd : m ≠ 0 ∨ n ≠ 0) (phi : R →+* K) (z : K)
    (hf : eval₂ phi z f = 0) (hg : eval₂ phi z g = 0) :
    phi (f.resultant g m n) = 0 := by
  obtain ⟨p,q,_,_,hpq⟩ := exists_mul_add_mul_eq_C_resultant f g hm hn hd
  have h := congrArg (eval₂ phi z) hpq
  simpa only [eval₂_add, eval₂_mul, hf, hg, zero_mul, zero_add, eval₂_C] using h.symm

theorem obstruction (f g : R[X]) {m n : ℕ} (hm : f.natDegree ≤ m)
    (hn : g.natDegree ≤ n) (hd : m ≠ 0 ∨ n ≠ 0)
    (rho : R →+* S) (c : S) (hc : c ≠ 0)
    (hf : rho (f.coeff m) ≠ 0) (hg : g.map rho = C c)
    (phi : R →+* K) (hphi : Function.Injective phi) (z : K)
    (hx : eval₂ phi z f = 0) : eval₂ phi z g ≠ 0 := by
  intro hy
  have h := common_zero f g hm hn hd phi z hx hy
  have hz : f.resultant g m n = 0 := hphi (h.trans (map_zero phi).symm)
  exact survives_reduction f g m n rho c hc hf hg (by rw [hz, map_zero])


section Sums

variable {α σ : Type*}

-- Select a single monomial from the leading (or constant) coefficient after reduction.
omit [IsDomain S] in
theorem distinct_layer (s : Finset α) (e : α → ℕ) (u : α → σ →₀ ℕ) (w : α → ℤ)
    (r : ℤ →+* S) (a : α) (ha : a ∈ s)
    (hu : ∀ b ∈ s, e b = e a → u b = u a → b = a) (hw : r (w a) ≠ 0) :
    MvPolynomial.map r
      ((∑ b ∈ s, monomial (e b) (MvPolynomial.monomial (u b) (w b))).coeff (e a)) ≠ 0 := by
  classical
  intro h
  have hc := congrArg (MvPolynomial.coeff (u a)) h
  rw [finsetSum_coeff, map_sum, MvPolynomial.coeff_sum,
    Finset.sum_eq_single_of_mem a ha, MvPolynomial.coeff_zero] at hc
  · exact hw (by simpa only [coeff_monomial_same, MvPolynomial.map_monomial,
      MvPolynomial.coeff_monomial, if_true] using hc)
  · intro b hb hba
    by_cases h : e b = e a
    · have hne : u b ≠ u a := fun h' => hba (hu b hb h h')
      simp only [coeff_monomial, if_pos h, MvPolynomial.map_monomial,
        MvPolynomial.coeff_monomial, if_neg hne]
    · simp [coeff_monomial, h]

omit [IsDomain S] in
theorem constant_after (s : Finset α) (e : α → ℕ) (u : α → σ →₀ ℕ) (w : α → ℤ)
    (r : ℤ →+* S) (hw : ∀ b ∈ s, e b ≠ 0 → r (w b) = 0) :
    let g := ∑ b ∈ s, monomial (e b) (MvPolynomial.monomial (u b) (w b))
    g.map (MvPolynomial.map r) = C (MvPolynomial.map r (g.coeff 0)) := by
  classical
  intro g
  apply Polynomial.ext
  intro n
  rw [coeff_map, coeff_C]
  by_cases hn : n = 0
  · simp [hn]
  rw [if_neg hn]
  unfold g
  rw [finsetSum_coeff, map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  by_cases he : e b = n
  · rw [coeff_monomial, if_pos he, MvPolynomial.map_monomial,
      hw b hb (by rw [he]; exact hn), map_zero]
  · rw [coeff_monomial, if_neg he, map_zero]

theorem eval_inj (x : σ → ℂ) (hx : AlgebraicIndependent ℚ x) :
    Function.Injective (MvPolynomial.aeval (R := ℤ) x) := by
  intro p q hpq
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    simpa using hab)
  apply hx
  simp only [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ] at hpq ⊢
  exact hpq

theorem no_pair (s : Finset α) (e : α → ℕ) (u v : α → σ →₀ ℕ) (w : α → ℤ)
    (r : ℤ →+* S) (a : α) (ha : a ∈ s)
    (hd : e a ≠ 0) (he : ∀ b ∈ s, e b ≤ e a)
    (hu : ∀ b ∈ s, e b = e a → u b = u a → b = a)
    (hv : ∀ b ∈ s, e b = e a → v b = v a → b = a)
    (hw : r (w a) ≠ 0) (hw' : ∀ b ∈ s, e b < e a → r (w b) = 0)
    (x : σ → ℂ) (hx : AlgebraicIndependent ℚ x) (z : ℂ)
    (h : ∑ b ∈ s, (u b).prod (fun i j => x i ^ j) * z ^ e b = 0) :
    ∑ b ∈ s, (w b : ℂ) * (v b).prod (fun i j => x i ^ j) * z ^ (e a - e b) ≠ 0 := by
  let f := ∑ b ∈ s, monomial (e b) (MvPolynomial.monomial (u b) (1 : ℤ))
  let g := ∑ b ∈ s, monomial (e a - e b) (MvPolynomial.monomial (v b) (w b))
  have hf : f.natDegree ≤ e a := by
    exact natDegree_sum_le_of_forall_le s _ (fun b hb => (natDegree_monomial_le _).trans (he b hb))
  have hg : g.natDegree ≤ e a := by
    exact natDegree_sum_le_of_forall_le s _ (fun b _ =>
      (natDegree_monomial_le _).trans (Nat.sub_le _ _))
  have hl : MvPolynomial.map r (f.coeff (e a)) ≠ 0 :=
    distinct_layer s e u (fun _ => 1) r a ha hu (by simp)
  have hc : MvPolynomial.map r (g.coeff 0) ≠ 0 := by
    have H := distinct_layer s (fun b => e a - e b) v w r a ha
      (fun b hb h' hv' => hv b hb (by have := he b hb; omega) hv') hw
    rw [Nat.sub_self] at H
    exact H
  have hcg : g.map (MvPolynomial.map r) = C (MvPolynomial.map r (g.coeff 0)) :=
    constant_after s (fun b => e a - e b) v w r
      (fun b hb h' => hw' b hb (by omega))
  let phi := (MvPolynomial.aeval (R := ℤ) x).toRingHom
  have hf0 : eval₂ phi z f = 0 := by
    simpa [f, eval₂_finsetSum, eval₂_monomial, phi, MvPolynomial.aeval_monomial] using h
  have HH := obstruction f g hf hg (Or.inl hd) (MvPolynomial.map r) _ hc hl hcg
    phi (eval_inj x hx) z hf0
  simpa [g, eval₂_finsetSum, eval₂_monomial, phi, MvPolynomial.aeval_monomial] using HH

end Sums

end Local967
end

namespace Arith967
open Finset
variable {k : ℕ}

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

lemma logs (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) :
    LinearIndependent ℚ (fun i => (Real.log (p i) : ℂ)) := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro f h j
  have he : ∑ i, (f i : ℝ) * Real.log (p i) = 0 := by
    have H := congrArg Complex.re h
    simpa only [Complex.re_sum, zsmul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, mul_zero, sub_zero, Complex.zero_re] using H
  let a := fun i => (p i : ℚ) ^ f i
  have ha (i) : a i ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hp i).ne_zero)
  have heq : ∏ i, a i = 1 := by
    have eq : ((∏ i, a i : ℚ) : ℝ) = 1 := by
      rw [← Real.exp_zero, ← he, Real.exp_sum, Rat.cast_prod]
      refine prod_congr rfl fun i _ => ?_
      dsimp [a]
      rw [Rat.cast_zpow, Rat.cast_natCast, ← Real.rpow_intCast, Real.rpow_def_of_pos
        (by exact_mod_cast (hp i).pos), mul_comm]
    exact_mod_cast eq
  have : Fact (p j).Prime := ⟨hp j⟩
  have hprod (s : Finset (Fin k)) :
      padicValRat (p j) (∏ i ∈ s, a i) = ∑ i ∈ s, padicValRat (p j) (a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      rw [prod_insert hb, sum_insert hb,
        padicValRat.mul (ha b) (prod_ne_zero_iff.mpr (fun i _ => ha i)), ih]
  have hv := hprod univ
  rw [heq, padicValRat.one, sum_eq_single_of_mem j (mem_univ _)] at hv
  · exact (hv.trans (padicValRat_prime_zpow_self (hp j) _)).symm
  · intro i _ hne
    exact padicValRat_prime_zpow_other (hp j) (hp i) (fun h => hne (hi h.symm)) _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/Erdos967.erdos_967.variants.finite.R1.lean#L225-L234 (via LTS Wiki)
lemma prod_pow_eq {k : ℕ} (s : Finset ℕ) (p : Fin k → ℕ) (hinj : Function.Injective p)
    (hs : Finset.univ.image p = s) (n : ℕ) (hn : n ≠ 0) (hns : n.primeFactors ⊆ s) :
    ∏ i, p i ^ n.factorization (p i) = n := by
  have h1 : ∏ i, p i ^ n.factorization (p i) = ∏ q ∈ s, q ^ n.factorization q := by
    rw [← hs, Finset.prod_image (fun a _ b _ h => hinj h)]
  rw [h1, ← Finset.prod_subset hns (fun q _ hq => by
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hq
    rw [hq, pow_zero])]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]

noncomputable def term (t : ℝ) (n : ℕ) : ℂ :=
  1 / (n : ℂ) ^ (1 + t * Complex.I : ℂ)

theorem term_mul (t : ℝ) (a b : ℕ) : term t (a * b) = term t a * term t b := by
  have e := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
    (1 + t * Complex.I : ℂ)
  rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at e
  simp only [term, Nat.cast_mul, e, one_div, mul_inv]

theorem term_prod (t : ℝ) (p : Fin k → ℕ) (e : Fin k → ℕ) :
    term t (∏ i, p i ^ e i) = ∏ i, term t (p i) ^ e i := by
  let f : ℕ →* ℂ := { toFun := term t, map_one' := by simp [term], map_mul' := term_mul t }
  change f (∏ i, p i ^ e i) = ∏ i, f (p i) ^ e i
  simp only [map_prod, map_pow]

noncomputable def vec (p : Fin k → ℕ) (j : Fin k) (n : ℕ) : {i // i ≠ j} →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => n.factorization (p i.val))

lemma split_nat (M : ℕ) (p : Fin k → ℕ) (hi : Function.Injective p)
    (hs : univ.image p = M.primeFactors) (j : Fin k)
    (n : ℕ) (hn : n ≠ 0) (hd : n ∣ M) (hM : M ≠ 0) :
    p j ^ n.factorization (p j) * ∏ i : {i // i ≠ j}, p i.val ^ vec p j n i = n := by
  have h := prod_pow_eq _ p hi hs n hn (Nat.primeFactors_mono hd hM)
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j] at h
  exact h

lemma split_value (t : ℝ) (M : ℕ) (p : Fin k → ℕ) (hi : Function.Injective p)
    (hs : univ.image p = M.primeFactors) (j : Fin k)
    (n : ℕ) (hn : n ≠ 0) (hd : n ∣ M) (hM : M ≠ 0) :
    (vec p j n).prod (fun i a => term t (p i.val) ^ a) *
      term t (p j) ^ n.factorization (p j) = term t n := by
  have h := prod_pow_eq _ p hi hs n hn (Nat.primeFactors_mono hd hM)
  have ht := congrArg (term t) h
  rw [term_prod, Fintype.prod_eq_mul_prod_subtype_ne _ j, mul_comm] at ht
  rw [Finsupp.prod_fintype _ _ (by simp)]
  exact ht

lemma eq_number (M : ℕ) (p : Fin k → ℕ) (hi : Function.Injective p)
    (hs : univ.image p = M.primeFactors) (j : Fin k)
    (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) (hd : n ∣ M) (hd' : m ∣ M) (hM : M ≠ 0)
    (he : n.factorization (p j) = m.factorization (p j))
    (hv : vec p j n = vec p j m) : n = m := by
  have h := split_nat M p hi hs j n hn hd hM
  rw [he, hv, split_nat M p hi hs j m hm hd' hM] at h
  exact h.symm

lemma top (s : Finset ℕ) (h : ∀ n ∈ s, n ≠ 0) (hs : s.Nonempty) (q : ℕ) :
    ∃ a ∈ s, (s.lcm id).factorization q = a.factorization q := by
  rw [Finset.factorization_lcm (f := id) h]
  exact Finset.exists_mem_eq_sup s hs (fun a => a.factorization q)

lemma both (M b : ℕ) (hM : M ≠ 0) (hb : b ∣ M) :
    M / b ≠ 0 ∧ M / b ∣ M := by
  exact ⟨fun h => hM (by simpa [h] using (Nat.div_mul_cancel hb).symm),
    ⟨b, (Nat.div_mul_cancel hb).symm⟩⟩

lemma mod_test (M b q : ℕ) (hM : M ≠ 0) (hb : b ∣ M) (hq : q.Prime) :
    (algebraMap ℤ (ZMod q)) ((↑(M / b) : ℤ)^2) = 0 ↔
      b.factorization q < M.factorization q := by
  have : Fact q.Prime := ⟨hq⟩
  have hn := (both M b hM hb).1
  have hv := Nat.factorization_eq_zero_iff (M / b) q
  rw [Nat.factorization_div hb, Finsupp.tsub_apply] at hv
  simp only [hq, hn, not_true_eq_false, false_or, or_false, Nat.sub_eq_zero_iff_le] at hv
  simp only [map_pow, map_natCast, sq_eq_zero_iff,
    ZMod.natCast_eq_zero_iff]
  exact (not_iff_not.mp (hv.symm.trans (not_lt).symm))

end Arith967

namespace Arith967
open Finset IntermediateField
variable {k : ℕ}

lemma choose_missing [Nonempty (Fin k)] (x : Fin k → ℂ) (I : Finset (Fin k))
    (hcard : k ≤ I.card + 1) (hI : AlgebraicIndepOn ℚ x (I : Set (Fin k))) :
    ∃ j : Fin k, AlgebraicIndependent ℚ (fun i : {i // i ≠ j} => x i.val) := by
  have hc : (univ \ I).card ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj⟩ := card_le_one_iff_subset_singleton.mp hc
  have hi (i : {i // i ≠ j}) : i.val ∈ I := by
    by_contra h
    exact i.property (mem_singleton.mp (hj (mem_sdiff.mpr ⟨mem_univ _, h⟩)))
  let f : {i // i ≠ j} → (I : Set (Fin k)) := fun i => ⟨i.val, hi i⟩
  have hf : Function.Injective f := by
    intro a b h
    have eq := congrArg (fun z : (I : Set (Fin k)) => z.val) h
    exact Subtype.ext eq
  exact ⟨j, hI.comp f hf⟩

lemma complementary_value (t : ℝ) (M b : ℕ) (hb : b ∣ M) (hb' : b ≠ 0) :
    (↑(M / b) : ℂ)^2 * term t (M / b) =
    (M : ℂ)^2 * term t M * conj (term t b) := by
  have h : (b : ℂ)^2 * (term t b * conj (term t b)) = 1 := Pair967.paired t hb'
  have e : (M : ℂ) = (M / b : ℕ) * (b : ℂ) := by
    exact_mod_cast (Nat.div_mul_cancel hb).symm
  have e' : term t M = term t (M / b) * term t b := by
    rw [← term_mul, Nat.div_mul_cancel hb]
  rw [e, e']
  linear_combination - (↑(M / b) : ℂ)^2 * term t (M / b) * h

theorem finite_at_prime (t : ℝ) (s : Finset ℕ) (hn : ∀ b ∈ s, b ≠ 0)
    (hs : s.Nonempty) (M : ℕ) (hM : M = s.lcm id)
    (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hpM : univ.image p = M.primeFactors) (j : Fin k)
    (hI : AlgebraicIndependent ℚ (fun i : {i // i ≠ j} => term t (p i.val))) :
    ∑ b ∈ s, term t b ≠ 0 := by
  have hM0 : M ≠ 0 := by rw [hM]; exact lcm_ne_zero_iff.mpr hn
  have bd (b) (hb : b ∈ s) : b ∣ M := by rw [hM]; exact dvd_lcm (f := id) hb
  have hq : p j ∈ M.primeFactors := by rw [← hpM]; exact mem_image_of_mem p (mem_univ j)
  obtain ⟨a, ha, htop⟩ := top s hn hs (p j)
  rw [← hM] at htop
  let e (b : ℕ) := b.factorization (p j)
  let v (b : ℕ) := vec p j (M / b)
  let w (b : ℕ) := ((↑(M / b) : ℤ)^2)
  let r := algebraMap ℤ (ZMod (p j))
  have : Fact (p j).Prime := ⟨hp j⟩
  have hd : e a ≠ 0 := by
    unfold e
    rw [← htop, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hq
  have he (b) (hb : b ∈ s) : e b ≤ e a := by
    unfold e
    rw [← htop]
    exact (Nat.factorization_le_iff_dvd (hn b hb) hM0).mpr (bd b hb) _
  have aux (b) (hb : b ∈ s) := both M b hM0 (bd b hb)
  have hsub (b) (hb : b ∈ s) : (M / b).factorization (p j) = e a - e b := by
    rw [Nat.factorization_div (bd b hb), Finsupp.tsub_apply, htop]
  have hu (b) (hb : b ∈ s) (h : e b = e a) (h' : vec p j b = vec p j a) : b = a :=
    eq_number M p hi hpM j b a (hn b hb) (hn a ha) (bd b hb) (bd a ha) hM0 h h'
  have hv (b) (hb : b ∈ s) (h : e b = e a) (h' : v b = v a) : b = a := by
    have hz : M / b = M / a := eq_number M p hi hpM j _ _ (aux b hb).1 (aux a ha).1
      (aux b hb).2 (aux a ha).2 hM0 (by rw [hsub b hb, hsub a ha, h]) h'
    have hmul := Nat.div_mul_cancel (bd b hb)
    rw [hz] at hmul
    exact mul_left_cancel₀ (aux a ha).1 (hmul.trans (Nat.div_mul_cancel (bd a ha)).symm)
  have hw (b) (hb : b ∈ s) : r (w b) = 0 ↔ e b < e a := by
    have H := mod_test M b (p j) hM0 (bd b hb) (hp j)
    rw [htop] at H
    exact H
  intro hzero
  refine Local967.no_pair s e (vec p j) v w r a ha hd he hu hv
    (fun h => (lt_irrefl _ ((hw a ha).mp h))) (fun b hb => (hw b hb).mpr)
    _ hI (term t (p j)) ?_ ?_
  · refine Eq.trans (sum_congr rfl fun b hb => ?_) hzero
    exact split_value t M p hi hpM j b (hn b hb) (bd b hb) hM0
  · have H : (M : ℂ)^2 * term t M * conj (∑ b ∈ s, term t b) = 0 := by
      rw [hzero, map_zero, mul_zero]
    rw [map_sum, mul_sum] at H
    refine Eq.trans (sum_congr rfl fun b hb => ?_) H
    rw [mul_assoc, ← hsub b hb]
    unfold v w
    rw [split_value t M p hi hpM j _ (aux b hb).1 (aux b hb).2 hM0]
    push_cast
    exact complementary_value t M b (bd b hb) (hn b hb)

theorem all_sums (lower : ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))))
    (A : Finset ℕ) (hA : ∀ n ∈ A, 1 < n) (t : ℝ) :
    1 + ∑ b ∈ A, term t b ≠ 0 := by
  by_cases ht : t = 0
  · subst t
    intro h
    have hpos : 0 < 1 + ∑ b ∈ A, (b : ℝ)⁻¹ := by
      exact add_pos_of_pos_of_nonneg zero_lt_one
        (sum_nonneg (fun b _ => inv_nonneg.mpr (Nat.cast_nonneg b)))
    apply hpos.ne'
    have h' : (1 : ℂ) + ∑ b ∈ A, (b : ℂ)⁻¹ = 0 := by simpa [term] using h
    apply Complex.ofReal_injective
    push_cast
    exact h'
  by_cases h : A = ∅
  · simp [h]
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr h
  let s := insert 1 A
  have hn : ∀ b ∈ s, b ≠ 0 := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact one_ne_zero
    · exact (zero_lt_one.trans (hA b hb)).ne'
  let M := s.lcm id
  have hM : M ≠ 0 := lcm_ne_zero_iff.mpr hn
  have hdiv : a ∣ M := dvd_lcm (f := id) (mem_insert_of_mem ha)
  have hbig := (hA a ha).trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdiv)
  let k := M.primeFactors.card
  let E : Fin k ≃ M.primeFactors := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let p := fun i => (E i).val
  have hp (i) : (p i).Prime := (Nat.mem_primeFactors.mp (E i).property).1
  have hi : Function.Injective p := fun _ _ he => E.injective (Subtype.ext he)
  have hs : univ.image p = M.primeFactors := by
    ext b
    constructor
    · rintro hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact (E i).property
    · intro hb
      obtain ⟨i, hi⟩ := E.surjective ⟨b, hb⟩
      exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp
    (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hbig))
  obtain ⟨I, hcard, hI⟩ := Rank967.independent_summands p hp (logs p hp hi) t ht (lower _)
  obtain ⟨j, hj⟩ := choose_missing (fun i => term t (p i)) I hcard hI
  have hsum := finite_at_prime t s hn (insert_nonempty _ _) M rfl p hp hi hs j hj
  have hone : 1 ∉ A := fun h => (lt_irrefl _ (hA 1 h))
  have he : term t 1 = 1 := by simp [term]
  unfold s at hsum
  rw [sum_insert hone, he] at hsum
  exact hsum

end Arith967
#print axioms Arith967.all_sums
