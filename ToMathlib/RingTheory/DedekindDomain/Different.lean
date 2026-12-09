module

public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.LinearAlgebra.FreeModule.PID
public import ToMathlib.LinearAlgebra.Dimension.Localization

@[expose] public section

/-!
# Scaled trace forms and the codifferent

Destined for `Mathlib/RingTheory/DedekindDomain/Different.lean`, next to
`FractionalIdeal.dual_eq_mul_inv`. The merge costs no import: the two modules the proofs add,
`Mathlib/LinearAlgebra/FreeModule/PID.lean` (for the last two lemmas) and
`Mathlib/LinearAlgebra/Dimension/Localization.lean` (for the rank, with
`Submodule.finrank_eq_finrank_of_span_eq_top` from
`ToMathlib/LinearAlgebra/Dimension/Localization.lean`), are both already transitive imports of
that file, through `RingTheory/Trace/Quotient.lean` and `RingTheory/Conductor.lean`.

This is Hanselka's Lemma 2.1 (arXiv:1610.06634, a variant of Bender's observation) on the
side of fractional ideals. In the AKLB setting, for `c ∈ L` the *scaled trace form* is
`(x, y) ↦ Tr(x * y * c)`, i.e. `(traceForm K L).compLeft (LinearMap.mulLeft K c)`.

* `Submodule.dualSubmodule_traceForm_compLeft_mulLeft`: the dual of `N` under the scaled trace
  form is the trace dual of `c • N`.
* `Submodule.span_eq_top_of_ne_bot`, `FractionalIdeal.span_eq_top`: a nonzero `B`-submodule of
  `L` spans `L` over `K`, so it is a lattice; hence `FractionalIdeal.finrank_eq`, its `A`-rank
  is `[L : K]`.
* `FractionalIdeal.dual_eq_spanSingleton_mul_iff`: for `B` a Dedekind domain, `c • I` is the
  trace dual of `I` iff `c I² = Δ(B|A)`, where the codifferent `Δ(B|A)` is `dual A K 1`
  (its inverse is `differentIdeal A B`, `coeIdeal_differentIdeal`).
* `FractionalIdeal.dualSubmodule_eq_self_iff`: Bender's lemma: the scaled trace form is
  unimodular on `I` — `I` is its own dual — iff `c I² = Δ(B|A)`; and the direction a user
  starts from, `dualSubmodule_eq_self_of_spanSingleton_mul_sq_eq`, with `I ≠ 0` and `c ≠ 0`
  derived from the equation (`ne_zero_of_spanSingleton_mul_sq_eq_dual_one`).
* `FractionalIdeal.module_finite`, `FractionalIdeal.module_free`: a fractional ideal of `B` is
  finite over `A`, and free when `A` is a principal ideal domain.
* `algebraMap_discr_mem_differentIdeal`: the discriminant of an `A`-integral basis of `L` lies in
  the different ideal. Mathlib proves this over `ℤ` only, through the absolute norm.
* `differentIdeal_eq_top_of_isUnit_aeval_derivative`,
  `FractionalIdeal.dual_one_eq_one_of_differentIdeal_eq_top`: an extension `L = K[x]` whose
  minimal polynomial has a unit derivative at `x` is everywhere unramified, and is then its own
  codifferent. This is how `A[i] | A` with `2` invertible is recognized.
* `FractionalIdeal.dual_eq_iff_mul_eq_dual_one`: the trace dual of a nonzero `I` is `J` exactly
  when `J I = Δ(B|A)`. Stated so that a user never has to unfold the `I⁻¹` of `dual_eq_mul_inv`
  over a concrete ring, where identifying `FractionalIdeal.instInvNonZeroDivisors` with the
  inverse of the semifield structure is expensive.
-/

open Algebra Submodule Module Pointwise
open scoped nonZeroDivisors

variable (A K : Type*) {L B : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
variable [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
variable [IsScalarTower A K L] [IsScalarTower A B L]

/-- The dual of `N` under the scaled trace form `(x, y) ↦ Tr(x * y * c)` is the trace dual
of `c • N`. -/
theorem Submodule.dualSubmodule_traceForm_compLeft_mulLeft (c : L) (N : Submodule B L) :
    ((traceForm K L).compLeft (LinearMap.mulLeft K c)).dualSubmodule (N.restrictScalars A) =
      (traceDual A K (c • N)).restrictScalars A := by
  ext x
  simp only [LinearMap.BilinForm.mem_dualSubmodule, restrictScalars_mem, mem_traceDual,
    LinearMap.BilinForm.compLeft_apply, LinearMap.mulLeft_apply, traceForm_apply,
    mem_smul_pointwise_iff_exists, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    smul_eq_mul, mem_one, RingHom.mem_range]
  refine forall₂_congr fun y _ ↦ ?_
  rw [show c * x * y = x * (c * y) by ring]

/-- A fractional ideal of a Noetherian domain `B` finite over `A` is finite over `A`. -/
theorem FractionalIdeal.module_finite [IsDomain B] [IsTorsionFree B L] [IsNoetherianRing B]
    [Module.Finite A B] (I : FractionalIdeal B⁰ L) :
    Module.Finite A ((I : Submodule B L).restrictScalars A) :=
  Module.Finite.iff_fg.2 (I.fg_of_isNoetherianRing le_rfl).restrictScalars

/-- A fractional ideal of a Noetherian domain `B` finite over a principal ideal domain `A` is a
free `A`-module. -/
theorem FractionalIdeal.module_free [IsDomain A] [IsPrincipalIdealRing A] [IsDomain B]
    [IsTorsionFree B L] [IsNoetherianRing B] [Module.Finite A B] [IsTorsionFree A L]
    (I : FractionalIdeal B⁰ L) :
    Module.Free A ((I : Submodule B L).restrictScalars A) :=
  haveI := I.module_finite A
  Module.free_of_finite_type_torsion_free'

variable [IsDomain A] [IsFractionRing A K]

/-- A nonzero `B`-submodule of `L` spans `L` over `K = Frac A` when `L` is the localization of
`B` at `A⁰`. -/
theorem Submodule.span_eq_top_of_ne_bot
    [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L] {N : Submodule B L} (hN : N ≠ ⊥) :
    Submodule.span K (N : Set L) = ⊤ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff N).1 hN
  refine eq_top_iff.2 fun y _ ↦ ?_
  obtain ⟨⟨b, s⟩, hb⟩ :=
    IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid B A⁰) (y / x)
  obtain ⟨a, ha, hs⟩ := s.2
  dsimp only at hb
  have hy : y = (algebraMap A K a)⁻¹ • (b • x) := by
    have h := IsLocalization.mk'_spec L b s
    rw [hb, ← hs, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A K L] at h
    have ha' : algebraMap A K a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (nonZeroDivisors.ne_zero ha)
    rw [Algebra.smul_def, Algebra.smul_def, map_inv₀,
      eq_inv_mul_iff_mul_eq₀ (by rwa [map_ne_zero_iff _ (algebraMap K L).injective]),
      ← h, div_mul_eq_mul_div, div_mul_cancel₀ _ hx0, mul_comm]
  rw [hy]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (N.smul_mem b hx))

/-- A nonzero fractional ideal of the integral closure `B` of `A` in `L` spans `L` over `K`. -/
theorem FractionalIdeal.span_eq_top [Algebra.IsAlgebraic K L] [IsIntegralClosure B A L]
    {I : FractionalIdeal B⁰ L} (hI : I ≠ 0) :
    Submodule.span K ((I : Submodule B L) : Set L) = ⊤ :=
  have := IsIntegralClosure.isLocalization A K L B
  Submodule.span_eq_top_of_ne_bot A K (FractionalIdeal.coeToSubmodule_ne_bot.2 hI)

/-- The `A`-rank of a nonzero fractional ideal of the integral closure `B` of `A` in `L` is
`[L : K]`. -/
theorem FractionalIdeal.finrank_eq [Algebra.IsAlgebraic K L] [IsIntegralClosure B A L]
    {I : FractionalIdeal B⁰ L} (hI : I ≠ 0) :
    finrank A ((I : Submodule B L).restrictScalars A) = finrank K L :=
  Submodule.finrank_eq_finrank_of_span_eq_top (FractionalIdeal.span_eq_top A K hI)

variable [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsFractionRing B L] [IsIntegrallyClosed A] [IsDedekindDomain B]

open FractionalIdeal in
/-- Hanselka's Lemma 2.1(c) in fractional ideals: `c • I` is the trace dual of `I` iff
`c I² = Δ(B|A)`, the codifferent `dual A K 1`. -/
theorem FractionalIdeal.dual_eq_spanSingleton_mul_iff {I : FractionalIdeal B⁰ L} (hI : I ≠ 0)
    (c : L) :
    dual A K I = spanSingleton B⁰ c * I ↔ spanSingleton B⁰ c * I ^ 2 = dual A K 1 := by
  rw [dual_eq_mul_inv, pow_two, ← mul_assoc, eq_comm, eq_mul_inv_iff_mul_eq₀ hI, eq_comm]

open FractionalIdeal in
/-- The trace dual of a nonzero fractional ideal `I` is `J` exactly when `J I = Δ(B|A)`. Stated
here so that the `I⁻¹` of `dual_eq_mul_inv` never has to be unfolded over a concrete ring, where
identifying `FractionalIdeal.instInvNonZeroDivisors` with the inverse of the semifield structure
is expensive. -/
theorem FractionalIdeal.dual_eq_iff_mul_eq_dual_one {I J : FractionalIdeal B⁰ L} (hI : I ≠ 0) :
    dual A K I = J ↔ J * I = dual A K 1 := by
  rw [dual_eq_mul_inv, mul_inv_eq_iff_eq_mul₀ hI, eq_comm]

open FractionalIdeal in
/-- Bender's lemma (Hanselka's Lemma 2.1): the scaled trace form `(x, y) ↦ Tr(x * y * c)` is
unimodular on the fractional ideal `I` — `I` is its own dual — iff `c I² = Δ(B|A)`. -/
theorem FractionalIdeal.dualSubmodule_eq_self_iff {I : FractionalIdeal B⁰ L} (hI : I ≠ 0)
    {c : L} (hc : c ≠ 0) :
    ((traceForm K L).compLeft (LinearMap.mulLeft K c)).dualSubmodule
        ((I : Submodule B L).restrictScalars A) = (I : Submodule B L).restrictScalars A ↔
      spanSingleton B⁰ c * I ^ 2 = dual A K 1 := by
  have hcI : spanSingleton B⁰ c * I ≠ 0 := mul_ne_zero (spanSingleton_ne_zero_iff.2 hc) hI
  rw [Submodule.dualSubmodule_traceForm_compLeft_mulLeft, ← span_singleton_mul,
    ← coeToSubmodule_spanSingleton B⁰ c, ← coeToSubmodule_mul, ← coeToSubmodule_dual A K hcI,
    (Submodule.restrictScalars_injective A _ _).eq_iff, coeToSubmodule_inj,
    ← dual_eq_spanSingleton_mul_iff A K hI c]
  exact ⟨fun h ↦ by conv_lhs => rw [← h, dual_dual], fun h ↦ by rw [← h, dual_dual]⟩

open FractionalIdeal in
/-- If `c I² = Δ(B|A)` then `I ≠ 0` and `c ≠ 0`. -/
theorem FractionalIdeal.ne_zero_of_spanSingleton_mul_sq_eq_dual_one
    {I : FractionalIdeal B⁰ L} {c : L} (h : spanSingleton B⁰ c * I ^ 2 = dual A K 1) :
    I ≠ 0 ∧ c ≠ 0 := by
  have hΔ : dual A K (1 : FractionalIdeal B⁰ L) ≠ 0 := dual_ne_zero A K one_ne_zero
  constructor
  · rintro rfl
    exact hΔ (by rw [← h, zero_pow two_ne_zero, mul_zero])
  · rintro rfl
    exact hΔ (by rw [← h, map_zero, zero_mul])

open FractionalIdeal in
/-- Bender's lemma, the direction that produces a unimodular form: if `c I² = Δ(B|A)` then `I`
is its own dual for the scaled trace form `(x, y) ↦ Tr(x * y * c)`. -/
theorem FractionalIdeal.dualSubmodule_eq_self_of_spanSingleton_mul_sq_eq
    {I : FractionalIdeal B⁰ L} {c : L} (h : spanSingleton B⁰ c * I ^ 2 = dual A K 1) :
    ((traceForm K L).compLeft (LinearMap.mulLeft K c)).dualSubmodule
        ((I : Submodule B L).restrictScalars A) = (I : Submodule B L).restrictScalars A :=
  (dualSubmodule_eq_self_iff A K (ne_zero_of_spanSingleton_mul_sq_eq_dual_one A K h).1
    (ne_zero_of_spanSingleton_mul_sq_eq_dual_one A K h).2).2 h

omit [IsFractionRing B L] in
/-- **A trivial different.** If `L = K[x]` and the derivative of the minimal polynomial of `x`
is a unit at `x`, then `B | A` is everywhere unramified: `𝔡(B|A) = ⊤`. This is how one
recognizes an extension such as `A[i] | A` with `2` invertible, where the derivative is `2i`. -/
theorem differentIdeal_eq_top_of_isUnit_aeval_derivative [IsTorsionFree A B] (x : B)
    (hx : Algebra.adjoin K {algebraMap B L x} = ⊤)
    (hu : IsUnit (Polynomial.aeval x (Polynomial.derivative (minpoly A x)))) :
    differentIdeal A B = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (aeval_derivative_mem_differentIdeal A K L x hx) hu

open FractionalIdeal in
/-- An extension with trivial different is its own codifferent. -/
theorem FractionalIdeal.dual_one_eq_one_of_differentIdeal_eq_top [IsTorsionFree A B]
    (h : differentIdeal A B = ⊤) : dual A K (1 : FractionalIdeal B⁰ L) = 1 := by
  have hc := coeIdeal_differentIdeal (B := B) A K L
  rw [h, coeIdeal_top] at hc
  rw [← inv_inv (dual A K (1 : FractionalIdeal B⁰ L)), ← hc, inv_one]

/-- The discriminant of an `A`-integral `K`-basis of `L` lies in the different ideal: it makes
every element of the codifferent integral (`isIntegral_discr_mul_of_mem_traceDual`). Mathlib has
this over `ℤ` only, through the absolute norm (`NumberField.discr_mem_differentIdeal`). -/
theorem algebraMap_discr_mem_differentIdeal [IsTorsionFree A B]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι K L} (hb : ∀ i, IsIntegral A (b i))
    {D : A} (hD : algebraMap A K D = Algebra.discr K b) :
    algebraMap A B D ∈ differentIdeal A B := by
  have hmem : algebraMap B L (algebraMap A B D) ∈
      (1 : Submodule B L) / Submodule.traceDual A K 1 := by
    rw [Submodule.mem_div_iff_forall_mul_mem]
    intro y hy
    have hint := isIntegral_discr_mul_of_mem_traceDual (A := A) (K := K) (B := B) 1 hb
      (Submodule.one_le.1 le_rfl) hy
    rw [← hD, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_one] at hint
    rw [← IsScalarTower.algebraMap_apply]
    exact Submodule.mem_one.2 ((IsIntegralClosure.isIntegral_iff (A := B)).1 hint)
  rw [← coeSubmodule_differentIdeal (A := A) K (B := B) (L := L)] at hmem
  obtain ⟨d, hd, hd2⟩ := hmem
  rwa [IsIntegralClosure.algebraMap_injective B A L hd2] at hd
