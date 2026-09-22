module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import ToMathlib.LinearAlgebra.BilinearForm.DualLattice
public import ToMathlib.RingTheory.DedekindDomain.Different
public import ToMathlib.RingTheory.Trace.Basic

@[expose] public section

/-!
# Scaled trace forms and the codifferent, in Hanselka's setting

The book's Milestone `ms:hv-codifferent`: Hanselka's §2 (arXiv:1610.06634) for the rings his
proof of Theorem 1 works with. For `f ∈ ℝ[x][t]` monic and irreducible over `K = ℝ(x)`, he
writes `L = K[t]/(f)` for the function field of the plane curve `f = 0`, `A = ℝ[x]`, `B` for the
integral closure of `A` in `L` (the coordinate ring of the normalized curve), `Δ = Δ(B|A)` for
the codifferent — the dual of `B` under the trace form of `L|K` — and, for a fractional ideal
`I` of `B` and `c ∈ L`, `β(a, b) = Tr_{L|K}(abc)` for the scaled trace form on `I`.

* `CurveField f`, `Normalization f`: `L` and `B`, with the instances that make Mathlib's
  AKLB machinery apply (`B` is a Dedekind domain, finite and free over `ℝ[x]`, `L` its fraction
  field; `[L : K] = deg_t f`, `finrank_curveField`).
* `eval₂_algebraMap_root`, `isIntegral_root`: `f` kills the root `t̄`, which is therefore an
  element of `B` — the element both assemblies take the characteristic polynomial of.
* `codifferent f`: `Δ`, as Mathlib's `FractionalIdeal.dual ℝ[X] (RatFunc ℝ) 1`; it is the
  inverse of Mathlib's `differentIdeal` (`codifferent_eq_inv_differentIdeal`).
* Every fractional ideal of `B` is a free `ℝ[x]`-module, of rank `deg_t f` when nonzero
  (`finrank_fractionalIdeal`) — Hanselka's "since `A` is a principal ideal domain and `I` is
  finitely generated and torsion free, it is already free".
* `scaledTraceForm h`: for `c I² = Δ`, the scaled trace form on `I` with values in `ℝ[x]`
  (`algebraMap_scaledTraceForm_apply`); it is symmetric (`scaledTraceForm_comm`),
  multiplication by an element of `B` is self-adjoint for it (`scaledTraceForm_smul_left`),
  and — Bender's lemma, Hanselka's Lemma 2.1(c) — it is unimodular: it induces a bijection of
  `I` onto its `ℝ[x]`-dual (`bijective_scaledTraceForm`).

Bender's lemma itself is a fact about Mathlib's objects and lives in `ToMathlib/`:
`LinearMap.BilinForm.bijective_dualSubmoduleToDual_comp_inclusion_iff` (a lattice is
unimodular for a nondegenerate form iff it is its own dual; this resolves a TODO in Mathlib's
`DualLattice.lean`) and `FractionalIdeal.dualSubmodule_eq_self_iff` (for the scaled trace form
and a fractional ideal `I` of a Dedekind domain, `I` is its own dual iff `c I² = Δ`, through
Mathlib's `FractionalIdeal.dual_eq_mul_inv`), with
`dualSubmodule_eq_self_of_spanSingleton_mul_sq_eq` the direction used here and
`Algebra.traceForm_compLeft_mulLeft_nondegenerate` the nondegeneracy of the scaled form on `L`.
Hanselka's Lemma 2.3 — a prime at which `B|A` is unramified does not divide the different — is
Mathlib's `not_dvd_differentIdeal_iff` and is not restated.

The assembly of Hanselka's theorem (`HeltonVinnikov/Main.lean`, Milestone `ms:hv-main`) feeds
`scaledTraceForm h` to the Harder–Djoković theorem (Milestone `ms:hv-harder`), with `h` supplied
by the class-group milestone; Sylvester's theorem (Milestone `ms:hv-sylvester`) then makes the
diagonal constants positive, and the matrix of multiplication by `t̄` in the resulting
orthonormal basis is the symmetric matrix Hanselka's theorem asks for.
-/

namespace HeltonVinnikov

open Polynomial Module FractionalIdeal
open scoped nonZeroDivisors

variable (f : ℝ[X][X]) [Fact (Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))))]

/-- Hanselka's `L = K[t]/(f)` with `K = ℝ(x)`: the function field of the plane curve `f = 0`,
for `f` irreducible over `ℝ(x)`. -/
noncomputable abbrev CurveField : Type := AdjoinRoot (f.map (algebraMap ℝ[X] (RatFunc ℝ)))

/-- Hanselka's `B`: the integral closure of `A = ℝ[x]` in `L`, the coordinate ring of the
normalization of the curve. -/
noncomputable abbrev Normalization : Subalgebra ℝ[X] (CurveField f) :=
  integralClosure ℝ[X] (CurveField f)

instance : FiniteDimensional (RatFunc ℝ) (CurveField f) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible _).ne_zero).finite

instance : IsTorsionFree ℝ[X] (CurveField f) :=
  .trans_faithfulSMul ℝ[X] (RatFunc ℝ) (CurveField f)

instance : IsTorsionFree ℝ[X] (Normalization f) :=
  IsIntegralClosure.isTorsionFree (A := Normalization f) (R := ℝ[X]) (B := CurveField f)

instance : IsDedekindDomain (Normalization f) :=
  integralClosure.isDedekindDomain ℝ[X] (RatFunc ℝ) (CurveField f)

instance : IsFractionRing (Normalization f) (CurveField f) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc ℝ) (CurveField f)

instance : Module.Finite ℝ[X] (Normalization f) :=
  IsIntegralClosure.finite ℝ[X] (RatFunc ℝ) (CurveField f) (Normalization f)

instance : IsLocalization (Algebra.algebraMapSubmonoid (Normalization f) ℝ[X]⁰) (CurveField f) :=
  IsIntegralClosure.isLocalization ℝ[X] (RatFunc ℝ) (CurveField f) (Normalization f)

/-- `2` is invertible in `B`: it is the image of the unit `2` of `ℝ[x]`. -/
theorem isUnit_two : IsUnit (2 : Normalization f) := by
  rw [show (2 : Normalization f) = algebraMap ℝ[X] (Normalization f) 2 from (map_ofNat _ 2).symm,
    show (2 : ℝ[X]) = C 2 from (map_ofNat C 2).symm]
  exact (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 two_ne_zero)).map _

/-- `[L : K] = deg_t f`. -/
theorem finrank_curveField : finrank (RatFunc ℝ) (CurveField f) = f.natDegree := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (Fact.out : Irreducible _).ne_zero),
    AdjoinRoot.powerBasis_dim,
    natDegree_map_eq_of_injective (IsFractionRing.injective ℝ[X] (RatFunc ℝ))]

section Root

/-- `f`, read over `ℝ[x]`, kills the root `t̄` of its image in `ℝ(x)[t]`. -/
theorem eval₂_algebraMap_root :
    Polynomial.eval₂ (algebraMap ℝ[X] (CurveField f))
      (AdjoinRoot.root (f.map (algebraMap ℝ[X] (RatFunc ℝ)))) f = 0 := by
  rw [IsScalarTower.algebraMap_eq ℝ[X] (RatFunc ℝ) (CurveField f), ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

variable {f}

/-- The root of `f` in `L` is integral over `ℝ[x]`, because `f` is monic in `t`: it is an
element `t̄` of the normalization `B`. -/
theorem isIntegral_root (hf : f.Monic) :
    IsIntegral ℝ[X] (AdjoinRoot.root (f.map (algebraMap ℝ[X] (RatFunc ℝ)))) :=
  ⟨f, hf, eval₂_algebraMap_root f⟩

end Root

/-- Hanselka's codifferent `Δ = Δ(B|A)`: the dual of `B` under the trace form of `L|K`, a
fractional ideal of `B`. -/
noncomputable abbrev codifferent : FractionalIdeal (Normalization f)⁰ (CurveField f) :=
  dual ℝ[X] (RatFunc ℝ) 1

/-- The codifferent is the inverse of Mathlib's different ideal. -/
theorem codifferent_eq_inv_differentIdeal :
    codifferent f = (differentIdeal ℝ[X] (Normalization f) : FractionalIdeal _ _)⁻¹ := by
  rw [coeIdeal_differentIdeal ℝ[X] (RatFunc ℝ)]
  exact (inv_inv (dual ℝ[X] (RatFunc ℝ)
    (1 : FractionalIdeal (Normalization f)⁰ (CurveField f)))).symm

variable {f}

section FractionalIdeal

variable (I : FractionalIdeal (Normalization f)⁰ (CurveField f))

instance :
    Module.Finite ℝ[X] ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]) :=
  FractionalIdeal.module_finite ℝ[X] I

instance :
    Module.Free ℝ[X] ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]) :=
  FractionalIdeal.module_free ℝ[X] I

/-- A nonzero fractional ideal of `B` is a free `ℝ[x]`-module of rank `deg_t f`. -/
theorem finrank_fractionalIdeal (hI : I ≠ 0) :
    finrank ℝ[X] ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]) =
      f.natDegree := by
  rw [FractionalIdeal.finrank_eq ℝ[X] (RatFunc ℝ) hI, finrank_curveField f]

end FractionalIdeal

section ScaledTraceForm

variable {I : FractionalIdeal (Normalization f)⁰ (CurveField f)} {c : CurveField f}

/-- The scaled trace form `(x, y) ↦ Tr_{L|K}(xyc)` restricted to `I`, with values in `ℝ[x]`,
when `c I² = Δ`. Hanselka's `β`. -/
noncomputable def scaledTraceForm (h : spanSingleton _ c * I ^ 2 = codifferent f) :
    ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]) →ₗ[ℝ[X]]
      ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]) →ₗ[ℝ[X]] ℝ[X] :=
  (((Algebra.traceForm (RatFunc ℝ) (CurveField f)).compLeft
    (LinearMap.mulLeft (RatFunc ℝ) c)).dualSubmoduleToDual _).comp
    (Submodule.inclusion (dualSubmodule_eq_self_of_spanSingleton_mul_sq_eq ℝ[X] (RatFunc ℝ) h).ge)

/-- The scaled trace form lifts the trace of `c * x * y`: its value in `ℝ[x]`, read in `ℝ(x)`,
is `Tr_{L|K}(cxy)`. -/
theorem algebraMap_scaledTraceForm_apply (h : spanSingleton _ c * I ^ 2 = codifferent f)
    (x y : (I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]) :
    algebraMap ℝ[X] (RatFunc ℝ) (scaledTraceForm h x y) =
      Algebra.trace (RatFunc ℝ) (CurveField f) (c * x * y) := by
  simp [scaledTraceForm, LinearMap.BilinForm.dualSubmoduleToDual_apply_apply]

/-- The scaled trace form is symmetric. -/
theorem scaledTraceForm_comm (h : spanSingleton _ c * I ^ 2 = codifferent f) (x y) :
    scaledTraceForm h x y = scaledTraceForm h y x := by
  apply IsFractionRing.injective ℝ[X] (RatFunc ℝ)
  rw [algebraMap_scaledTraceForm_apply, algebraMap_scaledTraceForm_apply, mul_right_comm]

/-- Multiplication by an element of `B` is self-adjoint for the scaled trace form. -/
theorem scaledTraceForm_smul_left (h : spanSingleton _ c * I ^ 2 = codifferent f)
    (b : Normalization f) (x y) :
    scaledTraceForm h (b • x) y = scaledTraceForm h x (b • y) := by
  apply IsFractionRing.injective ℝ[X] (RatFunc ℝ)
  rw [algebraMap_scaledTraceForm_apply, algebraMap_scaledTraceForm_apply]
  change Algebra.trace (RatFunc ℝ) (CurveField f) (c * (b • (x : CurveField f)) * y) =
    Algebra.trace (RatFunc ℝ) (CurveField f) (c * x * (b • (y : CurveField f)))
  rw [Algebra.smul_def, Algebra.smul_def]
  ring_nf

/-- Bender's lemma (Hanselka Lemma 2.1(c)): if `c I² = Δ`, the scaled trace form is unimodular
on `I`: it induces a bijection of `I` onto its `ℝ[x]`-dual. -/
theorem bijective_scaledTraceForm (h : spanSingleton _ c * I ^ 2 = codifferent f) :
    Function.Bijective (scaledTraceForm h) := by
  obtain ⟨hI, hc⟩ := ne_zero_of_spanSingleton_mul_sq_eq_dual_one ℝ[X] (RatFunc ℝ) h
  exact (LinearMap.BilinForm.bijective_dualSubmoduleToDual_comp_inclusion_iff _
    (Algebra.traceForm_compLeft_mulLeft_nondegenerate (RatFunc ℝ) (CurveField f) hc)
    (N := (I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X])
    (FractionalIdeal.span_eq_top ℝ[X] (RatFunc ℝ) hI) _).2
    (dualSubmodule_eq_self_of_spanSingleton_mul_sq_eq ℝ[X] (RatFunc ℝ) h)

end ScaledTraceForm

end HeltonVinnikov
