module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
public import ToMathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import ToMathlib.RingTheory.Algebraic.Basic
public import ToMathlib.RingTheory.IntegralClosure.IsIntegral.Basic

@[expose] public section

/-!
# The affine charts of a function field of one variable

Destined for a new file `Mathlib/NumberTheory/FunctionField/Chart.lean`. Mathlib's
`Mathlib/NumberTheory/FunctionField.lean` treats only the chart attached to a *chosen*
transcendental element, because `FunctionField.ringOfIntegers F K` is the integral closure of
`F[X]` in `K` for a fixed `Algebra F[X] K` instance. Everything below is about the chart attached
to an arbitrary `t : F`, which needs no such instance. The new file would import, besides
`Mathlib/RingTheory/DedekindDomain/IntegralClosure.lean` and
`Mathlib/RingTheory/Jacobson/Ring.lean`, `Mathlib/FieldTheory/IntermediateField/Adjoin/Algebra.lean`
and `Mathlib/RingTheory/Adjoin/Polynomial/Transcendental.lean` (the home of
`Polynomial.algEquivOfTranscendental`, the isomorphism `k[X] ≃ k[t]`).

For a field extension `F/k` and `t : F`, `FunctionField.chart k t` is the set of elements of `F`
integral over `k[t]`. When `t` is transcendental and `F` is finite over `k(t)` — that is, when
`F/k` is a function field of one variable and `t` is not a constant — it is a Dedekind domain
with fraction field `F`: the coordinate ring of the affine curve on which `t` is regular.

* `FunctionField.isFractionRing_chart` and `FunctionField.isDedekindDomain_chart`: those two
  facts. The first needs no transcendence hypothesis.
* `FunctionField.finiteDimensional_adjoin_inv` and `FunctionField.isSeparable_adjoin_inv`: the
  transport of the two hypotheses from `t` to `t⁻¹`, since `k⟮t⁻¹⟯ = k⟮t⟯`
  (`IntermediateField.adjoin_simple_inv`). Every consumer of the two-chart cover wants them, so
  the transport is done once here and not at each call site.
* `FunctionField.isFractionRing_chart_inv` and `FunctionField.isDedekindDomain_chart_inv`: the
  same two facts for the chart of `t⁻¹`, under the hypotheses on `t` alone.
* `FunctionField.chart_le`: an integrally closed `k`-subalgebra of `F` containing `t` contains
  the whole chart of `t`. Since a valuation subring contains `t` or `t⁻¹`, and both are
  integrally closed, the two charts of `t` and `t⁻¹` between them cover the places of `F/k`.
* `FunctionField.finiteType_chart`: a chart is a finitely generated `k`-algebra, so Zariski's
  lemma applies to it.

The hypotheses are `Transcendental k t` together with `FiniteDimensional k⟮t⟯ F` and
`Algebra.IsSeparable k⟮t⟯ F` as instance arguments, rather than a function-field hypothesis on
`F/k`: they are exactly what the proofs use, and in a function field of one variable they hold
for every transcendental `t` by `FiniteDimensional.adjoin_of_transcendental`
(`ToMathlib/NumberTheory/FunctionField.lean`: Mathlib's
`FunctionField.finiteDimensional_of_adjoin_transcendental`, which needs a chosen rational
subfield, freed of that choice), separability being automatic in characteristic zero.
-/

open IntermediateField

open scoped IntermediateField.algebraAdjoinAdjoin

namespace FunctionField

variable (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F]

/-- The affine chart of `F` over `k` cut out by `t`: the elements of `F` integral over `k[t]`.
For `t` transcendental in a function field of one variable this is a Dedekind domain with
fraction field `F`; see `FunctionField.isDedekindDomain_chart`. -/
def chart (t : F) : Subalgebra k F :=
  (integralClosure (Algebra.adjoin k {t}) F).restrictScalars k

variable {k} {t x : F}

theorem mem_chart : x ∈ chart k t ↔ IsIntegral (Algebra.adjoin k {t}) x := Iff.rfl

variable (k t) in
theorem self_mem_chart : t ∈ chart k t :=
  isIntegral_algebraMap (R := Algebra.adjoin k {t})
    (x := ⟨t, Algebra.self_mem_adjoin_singleton k t⟩)

variable (k t) in
theorem adjoin_le_chart : Algebra.adjoin k {t} ≤ chart k t :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (self_mem_chart k t))

/-- An integrally closed `k`-subalgebra of `F` containing `t` contains the whole chart of `t`. -/
theorem chart_le {S : Subalgebra k F} (ht : t ∈ S) (hcl : ∀ y : F, IsIntegral S y → y ∈ S) :
    chart k t ≤ S := fun x hx ↦
  hcl x ((mem_chart.1 hx).mono (Algebra.adjoin_le (Set.singleton_subset_iff.2 ht)))

/-- Every element of `F` algebraic over `k` lies in every chart: it is integral over `k`, hence
over `k[t]`. -/
theorem algebraicClosure_le_chart : (algebraicClosure k F).toSubalgebra ≤ chart k t :=
  fun _ hx ↦ (mem_algebraicClosure_iff'.1 hx).tower_top

/-- If `F` is finite over `k(t)` then the chart of `t` has fraction field `F`: every element of
`F` is a ratio of elements integral over `k[t]`. No transcendence hypothesis is needed. -/
theorem isFractionRing_chart [FiniteDimensional (↥k⟮t⟯) F] : IsFractionRing (chart k t) F :=
  integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {t}) (↥k⟮t⟯) F

variable (k t) in
/-- `F` is finite over `k⟮t⁻¹⟯` as soon as it is finite over `k⟮t⟯`, the two simple extensions
being equal (`IntermediateField.adjoin_simple_inv`). A theorem and not an instance, which would
loop; every statement about the chart at infinity goes through this one. -/
theorem finiteDimensional_adjoin_inv [FiniteDimensional (↥k⟮t⟯) F] :
    FiniteDimensional (↥k⟮t⁻¹⟯) F := by
  rw [adjoin_simple_inv]; infer_instance

variable (k t) in
/-- `F` is separable over `k⟮t⁻¹⟯` as soon as it is separable over `k⟮t⟯`, the two simple
extensions being equal. A theorem and not an instance, which would loop. -/
theorem isSeparable_adjoin_inv [Algebra.IsSeparable (↥k⟮t⟯) F] :
    Algebra.IsSeparable (↥k⟮t⁻¹⟯) F := by
  rw [adjoin_simple_inv]; infer_instance

/-- The chart of `t⁻¹` has fraction field `F` under the hypothesis on `t` alone, the two simple
extensions `k⟮t⁻¹⟯` and `k⟮t⟯` being equal. -/
theorem isFractionRing_chart_inv [FiniteDimensional (↥k⟮t⟯) F] : IsFractionRing (chart k t⁻¹) F :=
  have := finiteDimensional_adjoin_inv k t
  isFractionRing_chart

section Curve

variable (ht : Transcendental k t)

include ht in
/-- For `t` transcendental, `k[t]` is a polynomial ring, hence a principal ideal ring. -/
theorem isPrincipalIdealRing_adjoin_singleton : IsPrincipalIdealRing (Algebra.adjoin k {t}) :=
  IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k t ht)
    (Polynomial.algEquivOfTranscendental k t ht).surjective

include ht in
/-- For `t` transcendental with `F` finite and separable over `k(t)`, the chart of `t` is a
Dedekind domain. -/
theorem isDedekindDomain_chart [FiniteDimensional (↥k⟮t⟯) F]
    [Algebra.IsSeparable (↥k⟮t⟯) F] : IsDedekindDomain (chart k t) :=
  haveI := isPrincipalIdealRing_adjoin_singleton ht
  integralClosure.isDedekindDomain (Algebra.adjoin k {t}) (↥k⟮t⟯) F

include ht in
/-- The chart of `t⁻¹` is a Dedekind domain under the hypotheses on `t` alone, the two simple
extensions `k⟮t⁻¹⟯` and `k⟮t⟯` being equal. -/
theorem isDedekindDomain_chart_inv [FiniteDimensional (↥k⟮t⟯) F]
    [Algebra.IsSeparable (↥k⟮t⟯) F] : IsDedekindDomain (chart k t⁻¹) :=
  have := finiteDimensional_adjoin_inv k t
  have := isSeparable_adjoin_inv k t
  isDedekindDomain_chart ht.inv

end Curve

/-! ### The chart as an AKLB extension of the polynomial subring

`chart k t` is by definition the integral closure of `k[t] = Algebra.adjoin k {t}` in `F`, so it
carries every instance of that integral closure; instance search does not see through the
definition, so they are restated here. With them the tower `k[t] ⊆ chart k t ⊆ F` is an AKLB
extension and `Ideal.sum_ramification_inertia_eq_finrank` applies to it. -/

instance instAlgebraAdjoinChart : Algebra ↥(Algebra.adjoin k {t}) ↥(chart k t) :=
  inferInstanceAs (Algebra ↥(Algebra.adjoin k {t}) ↥(integralClosure (Algebra.adjoin k {t}) F))

instance instIsScalarTowerAdjoinChart : IsScalarTower ↥(Algebra.adjoin k {t}) ↥(chart k t) F :=
  inferInstanceAs
    (IsScalarTower ↥(Algebra.adjoin k {t}) ↥(integralClosure (Algebra.adjoin k {t}) F) F)

instance instIsScalarTowerChart : IsScalarTower k ↥(Algebra.adjoin k {t}) ↥(chart k t) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance instIsIntegralClosureChart : IsIntegralClosure ↥(chart k t) ↥(Algebra.adjoin k {t}) F :=
  inferInstanceAs
    (IsIntegralClosure ↥(integralClosure (Algebra.adjoin k {t}) F) ↥(Algebra.adjoin k {t}) F)

instance instIsIntegralChart : Algebra.IsIntegral ↥(Algebra.adjoin k {t}) ↥(chart k t) :=
  inferInstanceAs
    (Algebra.IsIntegral ↥(Algebra.adjoin k {t}) ↥(integralClosure (Algebra.adjoin k {t}) F))

theorem algebraMap_adjoin_chart_injective :
    Function.Injective (algebraMap ↥(Algebra.adjoin k {t}) ↥(chart k t)) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥(chart k t) ↦ (z : F)) h)

instance instFaithfulSMulAdjoinChart : FaithfulSMul ↥(Algebra.adjoin k {t}) ↥(chart k t) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 algebraMap_adjoin_chart_injective

variable (k t) in
/-- The coordinate `t`, as an element of the polynomial subring `k[t]`. -/
def adjoinGen : ↥(Algebra.adjoin k {t}) := ⟨t, Algebra.self_mem_adjoin_singleton k t⟩

@[simp] theorem coe_adjoinGen : (adjoinGen k t : F) = t := rfl

variable (k t) in
/-- The coordinate `t`, as an element of its own chart. -/
def chartGen : ↥(chart k t) := ⟨t, self_mem_chart k t⟩

@[simp] theorem coe_chartGen : (chartGen k t : F) = t := rfl

@[simp] theorem algebraMap_chartGen : algebraMap ↥(chart k t) F (chartGen k t) = t := rfl

@[simp] theorem algebraMap_adjoinGen :
    algebraMap ↥(Algebra.adjoin k {t}) ↥(chart k t) (adjoinGen k t) = chartGen k t := rfl

variable (k t) in
/-- The origin of the chart of `t`: the maximal ideal `(t)` of `k[t]`. The places of `F/k` lying
over it are exactly the zeros of `t`. -/
def adjoinOrigin : Ideal ↥(Algebra.adjoin k {t}) := Ideal.span {adjoinGen k t}

theorem map_adjoinOrigin :
    (adjoinOrigin k t).map (algebraMap ↥(Algebra.adjoin k {t}) ↥(chart k t))
      = Ideal.span {chartGen k t} := by
  rw [adjoinOrigin, Ideal.map_span]
  simp

section Origin

variable (ht : Transcendental k t)

include ht in
theorem irreducible_adjoinGen : Irreducible (adjoinGen k t) := by
  rw [show adjoinGen k t
      = (Polynomial.algEquivOfTranscendental k t ht).toRingEquiv.toMulEquiv Polynomial.X from
    (Polynomial.algEquivOfTranscendental_apply_X t ht).symm, MulEquiv.irreducible_iff]
  exact Polynomial.irreducible_X

include ht in
theorem isMaximal_adjoinOrigin : (adjoinOrigin k t).IsMaximal :=
  haveI := isPrincipalIdealRing_adjoin_singleton ht
  PrincipalIdealRing.isMaximal_of_irreducible (irreducible_adjoinGen ht)

include ht in
/-- The residue field of `k[t]` at the origin is `k` itself: the origin is a rational point. -/
theorem finrank_quotient_adjoinOrigin :
    Module.finrank k (↥(Algebra.adjoin k {t}) ⧸ adjoinOrigin k t) = 1 := by
  have hmax := isMaximal_adjoinOrigin ht
  have : Nontrivial (↥(Algebra.adjoin k {t}) ⧸ adjoinOrigin k t) :=
    Ideal.Quotient.nontrivial_iff.2 hmax.ne_top
  have hsurj : Function.Surjective
      (algebraMap k (↥(Algebra.adjoin k {t}) ⧸ adjoinOrigin k t)) := by
    rintro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, rfl⟩ := (Polynomial.algEquivOfTranscendental k t ht).surjective a
    refine ⟨f.coeff 0, ?_⟩
    rw [IsScalarTower.algebraMap_apply k ↥(Algebra.adjoin k {t}) _,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have hC : (Polynomial.algEquivOfTranscendental k t ht) (Polynomial.C (f.coeff 0))
        = algebraMap k _ (f.coeff 0) := by simp
    rw [← hC, ← map_sub, ← neg_sub, map_neg, Ideal.neg_mem_iff]
    obtain ⟨g, hg⟩ := Polynomial.X_dvd_sub_C (p := f)
    rw [hg, map_mul, adjoinOrigin]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by
      simp [Polynomial.algEquivOfTranscendental_apply_X t ht, adjoinGen]))
  have e : k ≃ₐ[k] (↥(Algebra.adjoin k {t}) ⧸ adjoinOrigin k t) :=
    AlgEquiv.ofBijective (Algebra.ofId k _) ⟨(algebraMap k _).injective, hsurj⟩
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]

include ht in
/-- A prime of the chart of `t` lying over the origin is nonzero, `t` being transcendental. -/
theorem ne_bot_of_mem_primesOver {q : Ideal ↥(chart k t)}
    (hq : q ∈ (adjoinOrigin k t).primesOver ↥(chart k t)) : q ≠ ⊥ := by
  rintro rfl
  have h0 : adjoinOrigin k t = ⊥ := by
    have h := hq.2.over
    rwa [Ideal.under, Ideal.comap_bot_of_injective _ algebraMap_adjoin_chart_injective] at h
  rw [adjoinOrigin, Ideal.span_singleton_eq_bot] at h0
  have ht0 : t = 0 := by
    simpa [adjoinGen] using congrArg (fun z : ↥(Algebra.adjoin k {t}) ↦ (z : F)) h0
  exact ht (ht0 ▸ isAlgebraic_zero)

end Origin

section Aklb

variable (ht : Transcendental k t) [FiniteDimensional (↥k⟮t⟯) F] [Algebra.IsSeparable (↥k⟮t⟯) F]

include ht in
theorem module_finite_chart : Module.Finite ↥(Algebra.adjoin k {t}) ↥(chart k t) :=
  haveI := isPrincipalIdealRing_adjoin_singleton ht
  IsIntegralClosure.finite (A := ↥(Algebra.adjoin k {t})) (K := ↥k⟮t⟯) (L := F) _

omit [FiniteDimensional (↥k⟮t⟯) F] [Algebra.IsSeparable (↥k⟮t⟯) F] in
theorem isTorsionFree_chart : Module.IsTorsionFree ↥(Algebra.adjoin k {t}) ↥(chart k t) :=
  have : Module.IsTorsionFree ↥(Algebra.adjoin k {t}) F :=
    .trans_faithfulSMul ↥(Algebra.adjoin k {t}) (↥k⟮t⟯) F
  IsIntegralClosure.isTorsionFree (A := ↥(chart k t)) (R := ↥(Algebra.adjoin k {t})) (B := F)

include ht in
/-- A chart is free over its polynomial subring, the latter being a principal ideal ring. -/
theorem module_free_chart : Module.Free ↥(Algebra.adjoin k {t}) ↥(chart k t) :=
  haveI := isPrincipalIdealRing_adjoin_singleton ht
  IsIntegralClosure.module_free ↥(Algebra.adjoin k {t}) (↥k⟮t⟯) F ↥(chart k t)

include ht in
/-- The rank of a chart over its polynomial subring is the degree of the function field over the
rational subfield the coordinate generates. -/
theorem finrank_chart :
    Module.finrank ↥(Algebra.adjoin k {t}) ↥(chart k t) = Module.finrank (↥k⟮t⟯) F :=
  haveI := isPrincipalIdealRing_adjoin_singleton ht
  haveI : Module.IsTorsionFree ↥(Algebra.adjoin k {t}) F :=
    .trans_faithfulSMul ↥(Algebra.adjoin k {t}) (↥k⟮t⟯) F
  IsIntegralClosure.rank ↥(Algebra.adjoin k {t}) (↥k⟮t⟯) F ↥(chart k t)

include ht in
/-- A chart is a finitely generated `k`-algebra: it is a finite module over the polynomial
subring `k[t]`, which is generated by one element. This is what makes Zariski's lemma
applicable to its residue fields. -/
theorem finiteType_chart : Algebra.FiniteType k ↥(chart k t) :=
  have h₁ : Algebra.FiniteType k ↥(Algebra.adjoin k {t}) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  have := module_finite_chart ht
  h₁.trans inferInstance

include ht in
/-- The chart of `t⁻¹` is a finitely generated `k`-algebra under the hypotheses on `t` alone,
the two simple extensions `k⟮t⁻¹⟯` and `k⟮t⟯` being equal. -/
theorem finiteType_chart_inv : Algebra.FiniteType k ↥(chart k t⁻¹) :=
  have := finiteDimensional_adjoin_inv k t
  have := isSeparable_adjoin_inv k t
  finiteType_chart ht.inv

include ht in
/-- **The field of constants is a finite extension of `k`.** The elements of `F` algebraic over
`k` lie in every chart, and a chart is a finitely generated `k`-algebra, so Zariski's lemma
bounds the subfield they form. -/
theorem finiteDimensional_algebraicClosure_of_transcendental :
    FiniteDimensional k ↥(algebraicClosure k F) :=
  have := finiteType_chart ht
  finite_of_algHom_finiteType_of_isJacobsonRing
    (A := ↥(chart k t)) (Subalgebra.inclusion (algebraicClosure_le_chart (t := t)))

end Aklb

end FunctionField
