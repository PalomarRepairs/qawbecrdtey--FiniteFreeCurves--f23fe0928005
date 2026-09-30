module

public import HeltonVinnikov.HermitianSquare
public import ToMathlib.Algebra.Polynomial.Derivative
public import ToMathlib.FieldTheory.RatFunc.Complex

@[expose] public section

/-!
# The complexified curve over the complex line

`HeltonVinnikov/HermitianSquare.lean` defines `complexCodifferent f` as `Δ(B|ℝ[x]) · B[i]`, the
extension of the codifferent along `B ⊆ B[i]`, without identifying it with the codifferent of
`B[i] | ℂ[x]`, which is what the Hermitian trace form of `HeltonVinnikov/HermitianCodifferent.lean`
is dual for. This module installs `ℂ[x]` and `ℂ(x)` in the picture and closes that gap.

* `complexEmbedding`: `ℂ → L(i)`, sending `i` to the adjoined square root of `-1`
  (Mathlib's `Complex.liftAux`); it makes `L(i)` a `ℂ[x]`-algebra and, `ℂ[x] → L(i)` being
  injective, a `ℂ(x)`-algebra. The map is pinned by `algebraMap_complexPolynomial_C` and
  `algebraMap_complexPolynomial_X`: `ℂ ∋ z ↦ z` and `X ↦ x`.
* `finrank_complexCurveField_complex`: `[L(i) : ℂ(x)] = deg_t f`. The complexification doubles
  both `[L(i) : ℝ(x)]` and `[ℂ(x) : ℝ(x)]`, so the quotient is the old degree.
* the AKLB instances for `(ℂ[x], ℂ(x), L(i), B[i])`: `B[i]` is the integral closure of `ℂ[x]`
  in `L(i)` — it is the integral closure of `ℝ[x]`, and `ℂ[x]` is integral over `ℝ[x]`.
* `differentIdeal_complexNormalization_eq_top`: **`B[i] | B` is everywhere unramified**, because
  `L(i) = L[i]` and the derivative of `X² + 1` at `i` is `2i`, a unit of `B[i]`.
* `complexCodifferent_eq_dual`: **`Δ · B[i] = Δ(B[i] | ℂ[x])`**. Transitivity of the codifferent
  (Mathlib's `FractionalIdeal.dual_eq_dual_mul_dual`) computes `Δ(B[i] | ℝ[x])` along the two
  towers `ℝ[x] ⊆ B ⊆ B[i]` and `ℝ[x] ⊆ ℂ[x] ⊆ B[i]`; the intermediate codifferents are `1`,
  by the previous item and by `Polynomial.differentIdeal_real_complex_eq_top` in `ToMathlib/`.

The `ℝ[x] ⊆ ℂ[x] ⊆ ℂ(x)` half of the picture is about Mathlib's own objects only and lives in
`ToMathlib/FieldTheory/RatFunc/Complex.lean`.

Instance search through the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` costs several
seconds per query, so most declarations here raise the heartbeat limits.
-/

namespace HeltonVinnikov

open Polynomial Module FractionalIdeal IsDedekindDomain
open scoped nonZeroDivisors

variable (f : ℝ[X][X]) [Fact (Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))))]
  [Fact (Irreducible (X ^ 2 + 1 : (CurveField f)[X]))]

section Tower

/-- `ℂ` inside `L(i)`, sending `i` to the adjoined square root of `-1`. -/
noncomputable def complexEmbedding : ℂ →ₐ[ℝ] ComplexCurveField f :=
  Complex.liftAux (AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X])) (root_mul_root f)

@[simp] theorem complexEmbedding_I :
    complexEmbedding f Complex.I = AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X]) :=
  Complex.liftAux_apply_I _ _

/-- `ℂ[x]` inside `L(i)`: `x` goes to `x` and `i` to the adjoined square root of `-1`. -/
noncomputable instance : Algebra ℂ[X] (ComplexCurveField f) :=
  (Polynomial.eval₂RingHom (complexEmbedding f : ℂ →+* ComplexCurveField f)
    (algebraMap ℝ[X] (ComplexCurveField f) X)).toAlgebra

theorem algebraMap_complexPolynomial (p : ℂ[X]) :
    algebraMap ℂ[X] (ComplexCurveField f) p
      = Polynomial.eval₂ (complexEmbedding f : ℂ →+* ComplexCurveField f)
        (algebraMap ℝ[X] (ComplexCurveField f) X) p := rfl

@[simp] theorem algebraMap_complexPolynomial_C (z : ℂ) :
    algebraMap ℂ[X] (ComplexCurveField f) (C z) = complexEmbedding f z :=
  Polynomial.eval₂_C _ _

@[simp] theorem algebraMap_complexPolynomial_X :
    algebraMap ℂ[X] (ComplexCurveField f) X = algebraMap ℝ[X] (ComplexCurveField f) X :=
  Polynomial.eval₂_X _ _

/-- `ℝ[x] → L(i)` is injective: it factors through the field `ℝ(x)`. -/
theorem algebraMap_realPolynomial_injective :
    Function.Injective (algebraMap ℝ[X] (ComplexCurveField f)) := by
  rw [IsScalarTower.algebraMap_eq ℝ[X] (RatFunc ℝ) (ComplexCurveField f)]
  exact (algebraMap (RatFunc ℝ) (ComplexCurveField f)).injective.comp
    (IsFractionRing.injective ℝ[X] (RatFunc ℝ))

instance : IsScalarTower ℝ[X] ℂ[X] (ComplexCurveField f) :=
  IsScalarTower.of_algebraMap_eq fun p ↦ by
    have h : (Polynomial.aeval (algebraMap ℝ[X] (ComplexCurveField f) X) : ℝ[X] →ₐ[ℝ] _)
        = IsScalarTower.toAlgHom ℝ ℝ[X] (ComplexCurveField f) := Polynomial.algHom_ext (by simp)
    rw [algebraMap_complexPolynomial, Polynomial.algebraMap_real_complex, Polynomial.eval₂_map,
      show ((complexEmbedding f : ℂ →+* ComplexCurveField f).comp (algebraMap ℝ ℂ))
        = algebraMap ℝ (ComplexCurveField f) from (complexEmbedding f).comp_algebraMap,
      ← Polynomial.aeval_def]
    exact (DFunLike.congr_fun h p).symm

/-- `ℂ[x] → L(i)` is injective: if `p ≠ 0` then `p · p̄` is a nonzero *real* polynomial with the
same image up to a nonzero factor, and `ℝ[x] → L(i)` is injective. -/
theorem algebraMap_complexPolynomial_injective :
    Function.Injective (algebraMap ℂ[X] (ComplexCurveField f)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have hcp : p.map (starRingEnd ℂ) ≠ 0 := fun h ↦
    hp0 ((Polynomial.map_eq_zero_iff (starRingEnd ℂ).injective).1 h)
  obtain ⟨q, hq⟩ := Polynomial.exists_map_of_conj_eq (p := p * p.map (starRingEnd ℂ)) (by
    rw [Polynomial.map_mul, Polynomial.map_map, starRingEnd_comp_starRingEnd,
      Polynomial.map_id, mul_comm])
  refine mul_ne_zero hp0 hcp ?_
  rw [← hq, ← Polynomial.map_zero (algebraMap ℝ ℂ)]
  refine congrArg _ (algebraMap_realPolynomial_injective f ?_)
  rw [map_zero, IsScalarTower.algebraMap_apply ℝ[X] ℂ[X] (ComplexCurveField f),
    Polynomial.algebraMap_real_complex, hq, map_mul, hp, zero_mul]

/-- `ℂ(x)` inside `L(i)`. -/
noncomputable instance : Algebra (RatFunc ℂ) (ComplexCurveField f) :=
  (IsFractionRing.lift (algebraMap_complexPolynomial_injective f)).toAlgebra

instance : IsScalarTower ℂ[X] (RatFunc ℂ) (ComplexCurveField f) :=
  IsScalarTower.of_algebraMap_eq fun p ↦
    (IsFractionRing.lift_algebraMap (algebraMap_complexPolynomial_injective f) p).symm

instance : IsScalarTower ℝ[X] (RatFunc ℂ) (ComplexCurveField f) :=
  IsScalarTower.of_algebraMap_eq fun p ↦ by
    rw [IsScalarTower.algebraMap_apply ℝ[X] ℂ[X] (RatFunc ℂ),
      ← IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) (ComplexCurveField f),
      ← IsScalarTower.algebraMap_apply ℝ[X] ℂ[X] (ComplexCurveField f)]

instance : IsScalarTower (RatFunc ℝ) (RatFunc ℂ) (ComplexCurveField f) :=
  IsScalarTower.of_algebraMap_eq' (IsLocalization.ringHom_ext ℝ[X]⁰ (RingHom.ext fun p ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply ℝ[X] (RatFunc ℝ) (ComplexCurveField f),
      ← IsScalarTower.algebraMap_apply ℝ[X] (RatFunc ℝ) (RatFunc ℂ),
      ← IsScalarTower.algebraMap_apply ℝ[X] (RatFunc ℂ) (ComplexCurveField f)]))

instance : FiniteDimensional (RatFunc ℝ) (ComplexCurveField f) :=
  Module.Finite.trans (CurveField f) (ComplexCurveField f)

instance : FiniteDimensional (RatFunc ℂ) (ComplexCurveField f) :=
  Module.Finite.of_restrictScalars_finite (RatFunc ℝ) (RatFunc ℂ) (ComplexCurveField f)

/-- `[L(i) : ℂ(x)] = deg_t f`: the complexification doubles the degree over the line and the
degree of the line, so the quotient is unchanged. -/
theorem finrank_complexCurveField_complex :
    finrank (RatFunc ℂ) (ComplexCurveField f) = f.natDegree := by
  have h1 : finrank (RatFunc ℝ) (RatFunc ℂ) * finrank (RatFunc ℂ) (ComplexCurveField f)
      = finrank (RatFunc ℝ) (ComplexCurveField f) :=
    finrank_mul_finrank (RatFunc ℝ) (RatFunc ℂ) (ComplexCurveField f)
  have h2 : finrank (RatFunc ℝ) (CurveField f) * finrank (CurveField f) (ComplexCurveField f)
      = finrank (RatFunc ℝ) (ComplexCurveField f) :=
    finrank_mul_finrank (RatFunc ℝ) (CurveField f) (ComplexCurveField f)
  rw [RatFunc.finrank_complex] at h1
  rw [finrank_curveField, finrank_complexCurveField] at h2
  lia

theorem isIntegral_algebraMap_complexPolynomial (p : ℂ[X]) :
    IsIntegral (Normalization f) (algebraMap ℂ[X] (ComplexCurveField f) p) :=
  IsIntegral.tower_top (A := Normalization f)
    ((Algebra.IsIntegral.isIntegral (R := ℝ[X]) p).map
      (IsScalarTower.toAlgHom ℝ[X] ℂ[X] (ComplexCurveField f)))

/-- `ℂ[x]` sits inside `B[i]`: it is integral over `ℝ[x]`, hence over `B`. -/
noncomputable instance : Algebra ℂ[X] (ComplexNormalization f) :=
  ((algebraMap ℂ[X] (ComplexCurveField f)).codRestrict (ComplexNormalization f)
    (isIntegral_algebraMap_complexPolynomial f)).toAlgebra

instance : IsScalarTower ℂ[X] (ComplexNormalization f) (ComplexCurveField f) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance : IsScalarTower ℝ[X] ℂ[X] (ComplexNormalization f) :=
  IsScalarTower.of_algebraMap_eq fun p ↦ Subtype.ext (by
    change algebraMap ℝ[X] (ComplexCurveField f) p
      = algebraMap ℂ[X] (ComplexCurveField f) (algebraMap ℝ[X] ℂ[X] p)
    rw [← IsScalarTower.algebraMap_apply ℝ[X] ℂ[X] (ComplexCurveField f)])

instance : Algebra.IsIntegral ℂ[X] (ComplexNormalization f) :=
  ⟨fun b ↦ IsIntegral.tower_top (A := ℂ[X])
    (isIntegral_trans (R := ℝ[X]) b
      (IsIntegralClosure.isIntegral (Normalization f) (ComplexCurveField f) b))⟩

instance : Algebra.IsIntegral ℝ[X] (ComplexNormalization f) :=
  ⟨fun b ↦ isIntegral_trans (R := ℝ[X]) b
    (IsIntegralClosure.isIntegral (Normalization f) (ComplexCurveField f) b)⟩

instance : IsTorsionFree ℂ[X] (ComplexCurveField f) :=
  .trans_faithfulSMul ℂ[X] (RatFunc ℂ) (ComplexCurveField f)

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
instance : IsTorsionFree ℂ[X] (ComplexNormalization f) :=
  IsIntegralClosure.isTorsionFree (A := ComplexNormalization f) (R := ℂ[X])
    (B := ComplexCurveField f)

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
instance : Module.Finite ℂ[X] (ComplexNormalization f) :=
  IsIntegralClosure.finite ℂ[X] (RatFunc ℂ) (ComplexCurveField f) (ComplexNormalization f)

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
instance : IsLocalization
    (Algebra.algebraMapSubmonoid (ComplexNormalization f) ℂ[X]⁰) (ComplexCurveField f) :=
  IsIntegralClosure.isLocalization ℂ[X] (RatFunc ℂ) (ComplexCurveField f) (ComplexNormalization f)

end Tower

section Codifferent

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
theorem minpoly_sqrtNegOne : minpoly (Normalization f) (sqrtNegOne f) = X ^ 2 + 1 := by
  have hs : IsIntegral (Normalization f) (sqrtNegOne f) :=
    IsIntegralClosure.isIntegral (Normalization f) (ComplexCurveField f) _
  have h := minpoly.isIntegrallyClosed_eq_field_fractions (R := Normalization f)
    (CurveField f) (ComplexCurveField f) hs
  have hroot : algebraMap (ComplexNormalization f) (ComplexCurveField f) (sqrtNegOne f)
      = AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X]) := rfl
  have hmin : minpoly (CurveField f) (AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X]))
      = X ^ 2 + 1 :=
    (minpoly.eq_of_irreducible_of_monic (Fact.out : Irreducible (X ^ 2 + 1 : (CurveField f)[X]))
      (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) (monic_X_pow_add_C 1 two_ne_zero)).symm
  rw [hroot, hmin] at h
  refine Polynomial.map_injective (algebraMap (Normalization f) (CurveField f))
    (FaithfulSMul.algebraMap_injective _ _) ?_
  rw [← h]
  simp

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
/-- **`B[i] | B` is everywhere unramified**: `L(i) = L[i]` and the derivative of `X² + 1` at `i`
is `2i`, a unit of `B[i]`. -/
theorem differentIdeal_complexNormalization_eq_top :
    differentIdeal (Normalization f) (ComplexNormalization f) = ⊤ := by
  refine differentIdeal_eq_top_of_isUnit_aeval_derivative (Normalization f) (CurveField f)
    (L := ComplexCurveField f) (sqrtNegOne f) AdjoinRoot.adjoinRoot_eq_top ?_
  rw [minpoly_sqrtNegOne, Polynomial.aeval_derivative_X_pow_add_one,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
  exact isUnit_two_mul_sqrtNegOne f

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
/-- **`Δ · B[i]` is the codifferent of `B[i] | ℂ[x]`.** Both intermediate differents are
trivial — `B[i] | B` and `ℂ[x] | ℝ[x]` are unramified — so the two towers
`ℝ[x] ⊆ B ⊆ B[i]` and `ℝ[x] ⊆ ℂ[x] ⊆ B[i]` compute the same codifferent of `B[i] | ℝ[x]`. -/
theorem complexCodifferent_eq_dual : complexCodifferent f = dual ℂ[X] (RatFunc ℂ)
    (1 : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)) := by
  have h1 := FractionalIdeal.dual_eq_dual_mul_dual ℝ[X] (RatFunc ℝ) (CurveField f)
    (Normalization f) (ComplexNormalization f) (ComplexCurveField f)
  have h2 := FractionalIdeal.dual_eq_dual_mul_dual ℝ[X] (RatFunc ℝ) (RatFunc ℂ) ℂ[X]
    (ComplexNormalization f) (ComplexCurveField f)
  rw [FractionalIdeal.dual_one_eq_one_of_differentIdeal_eq_top (Normalization f) (CurveField f)
    (L := ComplexCurveField f) (differentIdeal_complexNormalization_eq_top f), one_mul] at h1
  rw [FractionalIdeal.dual_one_eq_one_of_differentIdeal_eq_top ℝ[X] (RatFunc ℝ)
    (L := RatFunc ℂ) Polynomial.differentIdeal_real_complex_eq_top, map_one, mul_one] at h2
  exact h1.symm.trans h2

end Codifferent

end HeltonVinnikov
