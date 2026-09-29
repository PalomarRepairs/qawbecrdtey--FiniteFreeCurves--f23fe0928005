module

public import ToMathlib.RingTheory.Trace.Basic
public import ToMathlib.Analysis.Complex.Polynomial.Basic
public import ToMathlib.LinearAlgebra.QuadraticForm.Signature

@[expose] public section

/-!
# Sylvester's theorem: the signature of the trace form of `ℝ[X]/(f)`

Destined for a new file `Mathlib/RingTheory/Trace/Signature.lean`; the merge costs the three
`ToMathlib` modules imported above (the trace formula for `AdjoinRoot`, real interpolation of
conjugation-symmetric data, and the two `sigPos`/`sigNeg` characterisations).

For `f ∈ ℝ[X]` monic, the trace form `(x, y) ↦ Tr(xy)` of the finite `ℝ`-algebra `ℝ[X]/(f)` is a
real quadratic form of dimension `deg f`. Its inertia is read off the complex roots of `f`
(**Sylvester**, 1853; Hermite): writing `S` for the set of distinct complex roots,

* `AdjoinRoot.sigPos_traceForm`: the positive index is `#{z ∈ S | 0 ≤ Im z}`;
* `AdjoinRoot.sigNeg_traceForm`: the negative index is `#{z ∈ S | 0 < Im z}`;

so that the signature `sigPos - sigNeg` is the number of distinct *real* roots
(`AdjoinRoot.sigPos_traceForm_eq_sigNeg_add_card`) and the rank `sigPos + sigNeg` is the number
of distinct complex roots (`AdjoinRoot.sigPos_add_sigNeg_traceForm`). In particular the form is
positive semidefinite iff `f` has only real roots (`AdjoinRoot.traceForm_nonneg_iff_splits`) and
positive definite iff `f` has `deg f` distinct real roots (`AdjoinRoot.traceForm_posDef_iff`).

The proof is the classical one. `Tr(x²) = ∑_{z ∈ S} m_z · Re(x(z)²)` where `m_z` is the
multiplicity and `x(z)` the value at the root (`AdjoinRoot.traceForm_apply_self`, from the trace
formula `AdjoinRoot.algebraMap_trace_mk_eq_sum_aroots`); `Re(w²) = (Re w)² - (Im w)²`, and the
values at conjugate roots are conjugate. Each bound on the inertia is then a subspace:
the real parts of the values at the roots with `0 ≤ Im z` cut out a subspace of codimension
`≤ #{0 ≤ Im}` on which the form is `≤ 0`, the imaginary parts at the roots with `0 < Im z` one of
codimension `≤ #{0 < Im}` on which it is `≥ 0`, and real interpolation
(`Polynomial.exists_aeval_eq_of_conj_mem`) produces elements that are `1` (resp. `i`) at one root
and its conjugate and `0` at the others, spanning a positive (resp. negative) definite subspace
of the complementary dimension. Mathlib's `QuadraticForm.sigPos_add_finrank_le_of_nonpos` and
`QuadraticForm.le_sigPos_of_posDef` turn these into the equalities.
-/

open Polynomial ComplexConjugate QuadraticForm

namespace AdjoinRoot

variable {f : ℝ[X]}

/-- Evaluation at a complex root of `f`, as an `ℝ`-algebra homomorphism `ℝ[X]/(f) → ℂ`. -/
noncomputable def evalRoot (z : (f.aroots ℂ).toFinset) : AdjoinRoot f →ₐ[ℝ] ℂ :=
  liftAlgHom f (Algebra.ofId ℝ ℂ) z (mem_aroots.1 (Multiset.mem_toFinset.1 z.2)).2

/-- `evalRoot z` evaluates a representative at `z`. -/
@[simp]
theorem evalRoot_mk (z : (f.aroots ℂ).toFinset) (g : ℝ[X]) :
    evalRoot z (mk f g) = aeval (z : ℂ) g :=
  rfl

/-- Evaluation at the conjugate root is the conjugate of the evaluation. -/
theorem evalRoot_conj {z w : (f.aroots ℂ).toFinset} (h : (w : ℂ) = conj (z : ℂ))
    (x : AdjoinRoot f) :
    evalRoot w x = conj (evalRoot z x) := by
  induction x using AdjoinRoot.induction_on with
  | ih g => rw [evalRoot_mk, evalRoot_mk, h, aeval_conj]

/-- The trace form of `ℝ[X]/(f)` as a sum over the distinct complex roots of `f`: the
multiplicity of the root times the real part of the square of the value there. -/
theorem traceForm_apply_self (hf : f.Monic) (x : AdjoinRoot f) :
    Algebra.traceForm ℝ (AdjoinRoot f) x x = ∑ z : (f.aroots ℂ).toFinset,
      ((f.aroots ℂ).count (z : ℂ) : ℝ) * ((evalRoot z x).re ^ 2 - (evalRoot z x).im ^ 2) := by
  induction x using AdjoinRoot.induction_on with
  | ih g =>
  have h := algebraMap_trace_mk_eq_sum_aroots hf (IsAlgClosed.splits (f.map (algebraMap ℝ ℂ)))
    (g * g)
  rw [Complex.coe_algebraMap] at h
  rw [Algebra.traceForm_apply, ← map_mul, ← Complex.ofReal_re (Algebra.trace ℝ _ _), h,
    Finset.sum_multiset_map_count, Complex.re_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [nsmul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero, map_mul, evalRoot_mk, sq]

section bounds

variable (hf : f.Monic)
include hf

/-- Upper bound for the positive index: the real parts of the values at the roots in the closed
upper half plane cut out a subspace on which the trace form is nonpositive. -/
theorem sigPos_traceForm_le :
    sigPos (Algebra.traceForm ℝ (AdjoinRoot f)).toQuadraticMap ≤
      ((f.aroots ℂ).toFinset.filter fun z ↦ 0 ≤ z.im).card := by
  have : FiniteDimensional ℝ (AdjoinRoot f) := hf.finite_adjoinRoot
  set T := (f.aroots ℂ).toFinset.filter fun z ↦ 0 ≤ z.im with hT
  rw [← Fintype.card_coe T]
  refine sigPos_le_card_of_ker_nonpos _ (LinearMap.pi fun z : T ↦
    Complex.reLm ∘ₗ (evalRoot ⟨z, Finset.mem_of_mem_filter _ z.2⟩).toLinearMap) fun x hx ↦ ?_
  rw [LinearMap.mem_ker] at hx
  have hre : ∀ z : (f.aroots ℂ).toFinset, (evalRoot z x).re = 0 := by
    intro z
    by_cases hz : 0 ≤ (z : ℂ).im
    · simpa using congrFun hx ⟨z, Finset.mem_filter.2 ⟨z.2, hz⟩⟩
    · have hz' : conj (z : ℂ) ∈ T := Finset.mem_filter.2
        ⟨Polynomial.conj_mem_toFinset_aroots z.2, by rw [Complex.conj_im]; linarith⟩
      have := congrFun hx ⟨_, hz'⟩
      simp only [LinearMap.pi_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Complex.reLm_coe, Pi.zero_apply] at this
      rwa [evalRoot_conj (z := z) rfl, Complex.conj_re] at this
  rw [LinearMap.BilinMap.toQuadraticMap_apply, traceForm_apply_self hf]
  refine Finset.sum_nonpos fun z _ ↦ ?_
  rw [hre z]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (by nlinarith [sq_nonneg (evalRoot z x).im])

/-- Upper bound for the negative index: the imaginary parts of the values at the roots in the
open upper half plane cut out a subspace on which the trace form is nonnegative. -/
theorem sigNeg_traceForm_le :
    sigNeg (Algebra.traceForm ℝ (AdjoinRoot f)).toQuadraticMap ≤
      ((f.aroots ℂ).toFinset.filter fun z ↦ 0 < z.im).card := by
  have : FiniteDimensional ℝ (AdjoinRoot f) := hf.finite_adjoinRoot
  set T := (f.aroots ℂ).toFinset.filter fun z ↦ 0 < z.im with hT
  rw [← sigPos_neg, ← Fintype.card_coe T]
  refine sigPos_le_card_of_ker_nonpos _ (LinearMap.pi fun z : T ↦
    Complex.imLm ∘ₗ (evalRoot ⟨z, Finset.mem_of_mem_filter _ z.2⟩).toLinearMap) fun x hx ↦ ?_
  rw [LinearMap.mem_ker] at hx
  have him : ∀ z : (f.aroots ℂ).toFinset, (evalRoot z x).im = 0 := by
    intro z
    rcases lt_trichotomy 0 (z : ℂ).im with hz | hz | hz
    · simpa using congrFun hx ⟨z, Finset.mem_filter.2 ⟨z.2, hz⟩⟩
    · have h : (z : ℂ) = conj (z : ℂ) := (Complex.conj_eq_iff_im.2 hz.symm).symm
      exact Complex.conj_eq_iff_im.1 (evalRoot_conj (z := z) h x).symm
    · have hz' : conj (z : ℂ) ∈ T := Finset.mem_filter.2
        ⟨Polynomial.conj_mem_toFinset_aroots z.2, by rw [Complex.conj_im]; linarith⟩
      have := congrFun hx ⟨_, hz'⟩
      simp only [LinearMap.pi_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Complex.imLm_coe, Pi.zero_apply] at this
      rwa [evalRoot_conj (z := z) rfl, Complex.conj_im, neg_eq_zero] at this
  rw [neg_apply, LinearMap.BilinMap.toQuadraticMap_apply, traceForm_apply_self hf, neg_nonpos]
  refine Finset.sum_nonneg fun z _ ↦ ?_
  rw [him z]
  exact mul_nonneg (Nat.cast_nonneg _) (by nlinarith [sq_nonneg (evalRoot z x).re])

/-- Lower bound for the positive index: real polynomials that are `1` at one root in the closed
upper half plane and at its conjugate, and `0` at every other root, span a subspace on which
the trace form is positive definite. -/
theorem le_sigPos_traceForm :
    ((f.aroots ℂ).toFinset.filter fun z ↦ 0 ≤ z.im).card ≤
      sigPos (Algebra.traceForm ℝ (AdjoinRoot f)).toQuadraticMap := by
  have : FiniteDimensional ℝ (AdjoinRoot f) := hf.finite_adjoinRoot
  set S := (f.aroots ℂ).toFinset with hS
  set T := S.filter fun z ↦ 0 ≤ z.im with hT
  have hex : ∀ z : T, ∃ p : ℝ[X], ∀ w ∈ S,
      aeval w p = if (w = z ∨ w = conj (z : ℂ)) then 1 else 0 := by
    intro z
    refine Polynomial.exists_aeval_eq_of_conj_mem (fun _ ↦ Polynomial.conj_mem_toFinset_aroots)
      (r := fun w ↦ if (w = z ∨ w = conj (z : ℂ)) then 1 else 0) fun w _ ↦ ?_
    have h1 : conj w = z ↔ w = conj (z : ℂ) := star_eq_iff_star_eq.trans eq_comm
    have h2 : conj w = conj (z : ℂ) ↔ w = z := star_inj
    simp only [h1, h2, or_comm]
    split_ifs <;> simp
  choose p hp using hex
  let e : T → AdjoinRoot f := fun z ↦ mk f (p z)
  have hval : ∀ (a : T → ℝ) (w : S), evalRoot w (∑ z, a z • e z) =
      ((∑ z, a z * if ((w : ℂ) = z ∨ (w : ℂ) = conj (z : ℂ)) then 1 else 0 : ℝ) : ℂ) := by
    intro a w
    simp only [map_sum, map_smul, e, evalRoot_mk, hp _ _ w.2, Complex.real_smul]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Complex.ofReal_mul]
    congr 1
    split_ifs <;> simp
  have key : ∀ z w : T, ((w : ℂ) = z ∨ (w : ℂ) = conj (z : ℂ)) ↔ z = w := by
    intro z w
    constructor
    · rintro (h | h)
      · exact Subtype.ext h.symm
      · have hw := (Finset.mem_filter.1 w.2).2
        have hz := (Finset.mem_filter.1 z.2).2
        have him : (z : ℂ).im = 0 := by rw [h, Complex.conj_im] at hw; linarith
        exact Subtype.ext (by rw [h, Complex.conj_eq_iff_im.2 him])
    · rintro rfl
      exact Or.inl rfl
  have hvalT : ∀ (a : T → ℝ) (w : T),
      evalRoot ⟨w, Finset.mem_of_mem_filter _ w.2⟩ (∑ z, a z • e z) = a w := by
    intro a w
    rw [hval]
    simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Fintype.card_coe T]
  refine card_le_sigPos_of_pos _ e fun a ha ↦ ?_
  obtain ⟨w, hw⟩ := Function.ne_iff.1 ha
  rw [LinearMap.BilinMap.toQuadraticMap_apply, traceForm_apply_self hf]
  have hterm : ∀ z : S, 0 ≤ ((f.aroots ℂ).count (z : ℂ) : ℝ) *
      ((evalRoot z (∑ z, a z • e z)).re ^ 2 - (evalRoot z (∑ z, a z • e z)).im ^ 2) := by
    intro z
    rw [hval a z, Complex.ofReal_re, Complex.ofReal_im, zero_pow two_ne_zero, sub_zero]
    positivity
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun z _ ↦ hterm z)
    (Finset.mem_univ ⟨w, Finset.mem_of_mem_filter _ w.2⟩))
  rw [hvalT a w, Complex.ofReal_re, Complex.ofReal_im, zero_pow two_ne_zero, sub_zero]
  have hc : 0 < (f.aroots ℂ).count (w : ℂ) :=
    Multiset.count_pos.2 (Multiset.mem_toFinset.1 (Finset.mem_of_mem_filter _ w.2))
  exact mul_pos (Nat.cast_pos.2 hc : (0 : ℝ) < _) (sq_pos_iff.2 hw)

/-- Lower bound for the negative index: real polynomials that are `i` at one root in the open
upper half plane, `-i` at its conjugate, and `0` at every other root, span a subspace on which
the trace form is negative definite. -/
theorem le_sigNeg_traceForm :
    ((f.aroots ℂ).toFinset.filter fun z ↦ 0 < z.im).card ≤
      sigNeg (Algebra.traceForm ℝ (AdjoinRoot f)).toQuadraticMap := by
  have : FiniteDimensional ℝ (AdjoinRoot f) := hf.finite_adjoinRoot
  set S := (f.aroots ℂ).toFinset with hS
  set T := S.filter fun z ↦ 0 < z.im with hT
  have hne : ∀ z : T, conj (z : ℂ) ≠ z := fun z h ↦ by
    have hz := (Finset.mem_filter.1 z.2).2
    rw [Complex.conj_eq_iff_im] at h
    linarith
  have hex : ∀ z : T, ∃ p : ℝ[X], ∀ w ∈ S,
      aeval w p = if w = z then Complex.I else if w = conj (z : ℂ) then -Complex.I else 0 := by
    intro z
    refine Polynomial.exists_aeval_eq_of_conj_mem (fun _ ↦ Polynomial.conj_mem_toFinset_aroots)
      (r := fun w ↦ if w = z then Complex.I else if w = conj (z : ℂ) then -Complex.I else 0)
      fun w _ ↦ ?_
    have h1 : conj w = z ↔ w = conj (z : ℂ) := star_eq_iff_star_eq.trans eq_comm
    have h2 : conj w = conj (z : ℂ) ↔ w = z := star_inj
    simp only [h1, h2]
    by_cases hw : w = z
    · subst hw
      simp [(hne z).symm]
    · by_cases hw' : w = conj (z : ℂ)
      · rw [ite_eq_right hw, ite_eq_left hw', hw', ite_eq_right (hne z), ite_eq_left rfl,
          map_neg, Complex.conj_I, neg_neg]
      · simp [hw, hw']
  choose p hp using hex
  let e : T → AdjoinRoot f := fun z ↦ mk f (p z)
  have hval : ∀ (a : T → ℝ) (w : S), evalRoot w (∑ z, a z • e z) =
      ((∑ z, a z * if (w : ℂ) = z then 1 else if (w : ℂ) = conj (z : ℂ) then -1 else 0 : ℝ) : ℂ) *
        Complex.I := by
    intro a w
    simp only [map_sum, map_smul, e, evalRoot_mk, hp _ _ w.2, Complex.real_smul]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Complex.ofReal_mul, mul_assoc]
    congr 1
    split_ifs <;> simp
  have key : ∀ z w : T, (if (w : ℂ) = z then (1 : ℝ) else if (w : ℂ) = conj (z : ℂ) then -1
      else 0) = if z = w then 1 else 0 := by
    intro z w
    have hw := (Finset.mem_filter.1 w.2).2
    have hz := (Finset.mem_filter.1 z.2).2
    have h' : (w : ℂ) ≠ conj (z : ℂ) := fun h ↦ by
      rw [h, Complex.conj_im] at hw
      linarith
    by_cases h : z = w
    · subst h
      simp
    · have : (w : ℂ) ≠ z := fun h'' ↦ h (Subtype.ext h''.symm)
      simp [this, h', h]
  have hvalT : ∀ (a : T → ℝ) (w : T),
      evalRoot ⟨w, Finset.mem_of_mem_filter _ w.2⟩ (∑ z, a z • e z) = (a w : ℂ) * Complex.I := by
    intro a w
    rw [hval]
    simp only [key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← sigPos_neg, ← Fintype.card_coe T]
  refine card_le_sigPos_of_pos _ e fun a ha ↦ ?_
  obtain ⟨w, hw⟩ := Function.ne_iff.1 ha
  rw [neg_apply, LinearMap.BilinMap.toQuadraticMap_apply, traceForm_apply_self hf,
    ← Finset.sum_neg_distrib]
  have hterm : ∀ z : S, 0 ≤ -(((f.aroots ℂ).count (z : ℂ) : ℝ) *
      ((evalRoot z (∑ z, a z • e z)).re ^ 2 - (evalRoot z (∑ z, a z • e z)).im ^ 2)) := by
    intro z
    rw [hval a z, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_pow two_ne_zero, zero_sub, mul_neg, neg_neg]
    positivity
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun z _ ↦ hterm z)
    (Finset.mem_univ ⟨w, Finset.mem_of_mem_filter _ w.2⟩))
  rw [hvalT a w, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_pow two_ne_zero, zero_sub, mul_neg, neg_neg]
  have hc : 0 < (f.aroots ℂ).count (w : ℂ) :=
    Multiset.count_pos.2 (Multiset.mem_toFinset.1 (Finset.mem_of_mem_filter _ w.2))
  exact mul_pos (Nat.cast_pos.2 hc : (0 : ℝ) < _) (sq_pos_iff.2 hw)

end bounds

/-- **Sylvester's theorem**, positive part: the positive index of the trace form of `ℝ[X]/(f)`
is the number of distinct complex roots of `f` in the closed upper half plane. -/
theorem sigPos_traceForm (hf : f.Monic) :
    sigPos (Algebra.traceForm ℝ (AdjoinRoot f)).toQuadraticMap =
      ((f.aroots ℂ).toFinset.filter fun z ↦ 0 ≤ z.im).card :=
  le_antisymm (sigPos_traceForm_le hf) (le_sigPos_traceForm hf)

/-- **Sylvester's theorem**, negative part: the negative index of the trace form of `ℝ[X]/(f)`
is the number of distinct complex roots of `f` in the open upper half plane. -/
theorem sigNeg_traceForm (hf : f.Monic) :
    sigNeg (Algebra.traceForm ℝ (AdjoinRoot f)).toQuadraticMap =
      ((f.aroots ℂ).toFinset.filter fun z ↦ 0 < z.im).card :=
  le_antisymm (sigNeg_traceForm_le hf) (le_sigNeg_traceForm hf)

/-- The distinct real complex roots of a real polynomial are its distinct real roots. -/
theorem card_filter_aroots_im_eq_zero :
    ((f.aroots ℂ).toFinset.filter fun z ↦ z.im = 0).card = f.roots.toFinset.card := by
  rw [← Finset.card_image_of_injective _ Complex.ofReal_injective]
  congr 1
  ext z
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_image]
  rw [mem_aroots]
  simp only [mem_roots', IsRoot.def]
  constructor
  · rintro ⟨⟨hf0, hz⟩, him⟩
    have hz' : z = (z.re : ℝ) := Complex.ext rfl (by simp [him])
    refine ⟨z.re, ⟨hf0, ?_⟩, hz'.symm⟩
    rw [hz', ← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval,
      Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hz
    exact hz
  · rintro ⟨x, ⟨hf0, hx⟩, rfl⟩
    refine ⟨⟨hf0, ?_⟩, Complex.ofReal_im x⟩
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, hx, map_zero]

/-- Conjugation pairs the distinct roots in the lower half plane with those in the upper one. -/
theorem card_filter_aroots_im_neg :
    ((f.aroots ℂ).toFinset.filter fun z ↦ z.im < 0).card =
      ((f.aroots ℂ).toFinset.filter fun z ↦ 0 < z.im).card := by
  have hmem : ∀ {p q : ℂ → Prop} [DecidablePred p] [DecidablePred q],
      (∀ z, p z → q (conj z)) →
      Set.MapsTo conj ((f.aroots ℂ).toFinset.filter p : Set ℂ)
        ((f.aroots ℂ).toFinset.filter q : Set ℂ) := by
    intro p q _ _ hpq z hz
    rw [Finset.coe_filter] at hz ⊢
    exact ⟨Polynomial.conj_mem_toFinset_aroots hz.1, hpq z hz.2⟩
  exact Finset.card_nbij' conj conj (hmem fun z hz ↦ by rw [Complex.conj_im]; linarith)
    (hmem fun z hz ↦ by rw [Complex.conj_im]; linarith) (fun z _ ↦ Complex.conj_conj z)
    (fun z _ ↦ Complex.conj_conj z)

/-- **Sylvester's theorem** (Hanselka, Lemma 1.1): the signature of the trace form of
`ℝ[X]/(f)` is the number of distinct real roots of `f`. -/
theorem sigPos_traceForm_eq_sigNeg_add_card (hf : f.Monic) :
    sigPos (Algebra.traceForm ℝ (AdjoinRoot f)).toQuadraticMap =
      sigNeg (Algebra.traceForm ℝ (AdjoinRoot f)).toQuadraticMap + f.roots.toFinset.card := by
  rw [sigPos_traceForm hf, sigNeg_traceForm hf, ← card_filter_aroots_im_eq_zero,
    ← Finset.card_filter_add_card_filter_not (fun z : ℂ ↦ 0 < z.im)
      (s := (f.aroots ℂ).toFinset.filter fun z ↦ 0 ≤ z.im), Finset.filter_filter,
    Finset.filter_filter]
  congr 2
  · exact Finset.filter_congr fun z _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
  · exact Finset.filter_congr fun z _ ↦ ⟨fun h ↦ le_antisymm (not_lt.1 h.2) h.1,
      fun h ↦ ⟨h.ge, not_lt.2 h.le⟩⟩

/-- The rank of the trace form of `ℝ[X]/(f)` is the number of distinct complex roots of `f`. -/
theorem sigPos_add_sigNeg_traceForm (hf : f.Monic) :
    sigPos (Algebra.traceForm ℝ (AdjoinRoot f)).toQuadraticMap +
      sigNeg (Algebra.traceForm ℝ (AdjoinRoot f)).toQuadraticMap =
      (f.aroots ℂ).toFinset.card := by
  rw [sigPos_traceForm hf, sigNeg_traceForm hf, ← card_filter_aroots_im_neg,
    ← Finset.card_filter_add_card_filter_not (fun z : ℂ ↦ 0 ≤ z.im)
      (s := (f.aroots ℂ).toFinset)]
  congr 2
  exact Finset.filter_congr fun z _ ↦ not_le.symm

/-- Hanselka's Corollary 3.1 at the real point: `f` has only real roots iff the trace form of
`ℝ[X]/(f)` is positive semidefinite. -/
theorem traceForm_nonneg_iff_splits (hf : f.Monic) :
    (∀ x, 0 ≤ Algebra.traceForm ℝ (AdjoinRoot f) x x) ↔ f.Splits := by
  have : FiniteDimensional ℝ (AdjoinRoot f) := hf.finite_adjoinRoot
  have h1 := sigNeg_eq_zero_iff (Algebra.traceForm ℝ (AdjoinRoot f)).toQuadraticMap
  simp only [LinearMap.BilinMap.toQuadraticMap_apply] at h1
  rw [← h1, sigNeg_traceForm hf, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Polynomial.splits_iff_forall_aroots_im_eq_zero]
  constructor
  · intro h z hz
    have h₁ := h (Multiset.mem_toFinset.2 hz)
    have h₂ := h (Multiset.mem_toFinset.2 (Polynomial.conj_mem_aroots hz))
    rw [Complex.conj_im] at h₂
    linarith
  · intro h z hz
    rw [h z (Multiset.mem_toFinset.1 hz)]
    exact lt_irrefl 0

/-- The trace form of `ℝ[X]/(f)` is positive definite iff `f` has `deg f` distinct real roots:
the constant-coefficient model of Hanselka's theorem. -/
theorem traceForm_posDef_iff (hf : f.Monic) :
    (Algebra.traceForm ℝ (AdjoinRoot f)).toQuadraticMap.PosDef ↔ f.Splits ∧ f.roots.Nodup := by
  have : FiniteDimensional ℝ (AdjoinRoot f) := hf.finite_adjoinRoot
  rw [← sigPos_eq_finrank_iff, (powerBasis' hf).finrank, powerBasis'_dim, sigPos_traceForm hf]
  have hcard : Multiset.card (f.aroots ℂ) = f.natDegree := by
    rw [aroots_def, splits_iff_card_roots.1 (IsAlgClosed.splits _), hf.natDegree_map]
  have h1 := Finset.card_filter_le (f.aroots ℂ).toFinset fun z ↦ 0 ≤ z.im
  have h2 := Multiset.toFinset_card_le (f.aroots ℂ)
  constructor
  · intro h
    have hall : ∀ z ∈ f.aroots ℂ, z.im = 0 := by
      have hT := Finset.card_filter_eq_iff.1 (le_antisymm h1 (by lia))
      intro z hz
      have h₁ := hT z (Multiset.mem_toFinset.2 hz)
      have h₂ := hT _ (Multiset.mem_toFinset.2 (Polynomial.conj_mem_aroots hz))
      rw [Complex.conj_im] at h₂
      linarith
    have hs := (Polynomial.splits_iff_forall_aroots_im_eq_zero).2 hall
    refine ⟨hs, Multiset.Nodup.of_map (algebraMap ℝ ℂ) ?_⟩
    rw [roots_map_of_injective_of_card_eq_natDegree (algebraMap ℝ ℂ).injective
      (splits_iff_card_roots.1 hs), ← aroots_def]
    exact Multiset.toFinset_card_eq_card_iff_nodup.1 (by lia)
  · rintro ⟨hs, hnd⟩
    have hall := (Polynomial.splits_iff_forall_aroots_im_eq_zero).1 hs
    have hnd' : (f.aroots ℂ).Nodup := by
      rw [aroots_def, ← roots_map_of_injective_of_card_eq_natDegree (algebraMap ℝ ℂ).injective
        (splits_iff_card_roots.1 hs)]
      exact hnd.map (algebraMap ℝ ℂ).injective
    rw [Finset.filter_true_of_mem fun z hz ↦ (hall z (Multiset.mem_toFinset.1 hz)).ge,
      Multiset.toFinset_card_of_nodup hnd', hcard]

end AdjoinRoot
