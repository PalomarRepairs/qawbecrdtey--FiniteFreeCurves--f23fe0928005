module

public import ToMathlib.NumberTheory.FunctionField.Affine
public import ToMathlib.NumberTheory.FunctionField.Picard
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import ToMathlib.RingTheory.ClassGroup.Basic
public import ToMathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

/-!
# The class group of an affine chart is a quotient of the Picard group

Destined for a new file `Mathlib/NumberTheory/FunctionField/ClassGroup.lean`, above
`Mathlib/NumberTheory/FunctionField/Picard.lean` and `.../Affine.lean`. Being a new file it costs
no import of an existing one.

A place of `F/k` containing a Dedekind subalgebra `B` with fraction field `F` is a height-one
prime of `B` (`FunctionField.Place.equivHeightOneSpectrum`), so a divisor of `F/k` restricts to a
formal combination of height-one primes of `B`, and that is the exponent vector of a fractional
ideal (`FractionalIdeal.ofDivisor`). The restriction carries principal divisors to principal
ideals — that is `FunctionField.ofDivisor_restrictDivisor_divisor`, which rests on the
identification `FunctionField.count_spanSingleton` of the order of a principal fractional ideal
with the order of vanishing. So a relation between divisor classes becomes a relation between
ideal classes; and over an algebraically closed field of constants every place has degree one, so
a place *outside* `Spec B` lets the class of any prime be paired with it into a class of degree
zero, which is where the divisibility of `Pic⁰` is applied.

* `FunctionField.count_spanSingleton`: the order of `(x)` at a height-one prime of `B` is the
  order of vanishing of `x` at the corresponding place;
* `FunctionField.restrictDivisor`: restriction of divisors to `Spec B`;
* `FunctionField.exists_pow_eq_of_isPicZeroDivisible`: **if `Pic⁰` is divisible then so is the
  class group of `B`**;
* `ClassGroup.exists_pow_eq_of_isPicZeroDivisible`: the same for an abstract Dedekind domain of
  finite type over `k`, which `FunctionField.exists_chart_eq_range` presents as a chart. Its
  hypothesis is discharged in `Mathlib/NumberTheory/FunctionField/Divisible.lean`, where
  `ClassGroup.exists_pow_eq_of_isAlgClosed` is Hanselka's Theorem 4.1 in its ring-theoretic form.
-/

open scoped nonZeroDivisors
open IsDedekindDomain FractionalIdeal

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

section Chart

variable {B : Subalgebra k F} [IsDedekindDomain B] [IsFractionRing B F]

/-- **The order of a principal fractional ideal is the order of vanishing.** At the place of a
height-one prime `v` of a Dedekind subalgebra `B` with fraction field `F`, the exponent of `v` in
the factorization of `(x)` is `ord_v x`. Both sides vanish at `x = 0`. -/
theorem count_spanSingleton (v : HeightOneSpectrum B) (x : F) :
    count F v (spanSingleton (↥B)⁰ x) = (Place.ofHeightOneSpectrum (k := k) v).ord x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, count_zero, Place.ord_zero]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ↥B) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hbF : algebraMap (↥B) F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (↥B) F)).2 hb0
  have haF : algebraMap (↥B) F a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (↥B) F)).2 ha0
  rw [div_eq_mul_inv, map_mul, ← spanSingleton_inv,
    count_mul F v (spanSingleton_ne_zero_iff.2 haF)
      (inv_ne_zero (spanSingleton_ne_zero_iff.2 hbF)),
    count_inv, count_spanSingleton_algebraMap F v ha0, count_spanSingleton_algebraMap F v hb0,
    (Place.ofHeightOneSpectrum (k := k) v).ord_mul haF (inv_ne_zero hbF),
    (Place.ofHeightOneSpectrum (k := k) v).ord_inv,
    Place.ord_ofHeightOneSpectrum_algebraMap v ha0,
    Place.ord_ofHeightOneSpectrum_algebraMap v hb0]

variable (B) in
/-- Restriction of a divisor of `F/k` to the points of `Spec B`: the places containing `B` are
the height-one primes of `B`, and the rest are forgotten. -/
noncomputable def restrictDivisor : Divisor k F →+ (HeightOneSpectrum B →₀ ℤ) :=
  Finsupp.comapDomain.addMonoidHom Place.ofHeightOneSpectrum_injective

omit [Algebra.IsFunctionField k F] in
@[simp]
theorem restrictDivisor_apply (D : Divisor k F) (v : HeightOneSpectrum B) :
    restrictDivisor B D v = D (Place.ofHeightOneSpectrum v) := rfl

omit [Algebra.IsFunctionField k F] in
@[simp]
theorem restrictDivisor_single_ofHeightOneSpectrum (v : HeightOneSpectrum B) (n : ℤ) :
    restrictDivisor B (Finsupp.single (Place.ofHeightOneSpectrum (k := k) v) n)
      = Finsupp.single v n :=
  Finsupp.ext fun w ↦
    Finsupp.single_apply_left Place.ofHeightOneSpectrum_injective v w n

omit [Algebra.IsFunctionField k F] in
/-- A place that does not contain `B` contributes nothing to `Spec B`. -/
@[simp]
theorem restrictDivisor_single_of_not_le {p : Place k F} (hp : ¬ B ≤ p.toSubalgebra) (n : ℤ) :
    restrictDivisor B (Finsupp.single p n) = 0 :=
  Finsupp.ext fun w ↦ by
    refine (Finsupp.single_eq_of_ne fun h ↦ hp ?_).trans (Finsupp.zero_apply).symm
    rw [← h]
    exact Place.le_toSubalgebra_ofHeightOneSpectrum w

/-- **The restriction of a principal divisor is a principal fractional ideal.** -/
theorem ofDivisor_restrictDivisor_divisor {x : F} (hx : x ≠ 0) :
    ofDivisor F (restrictDivisor B (divisor k x)) = spanSingleton (↥B)⁰ x :=
  eq_of_forall_count_eq F (ofDivisor_ne_zero F _) (spanSingleton_ne_zero_iff.2 hx) fun v ↦ by
    rw [count_ofDivisor, count_spanSingleton, restrictDivisor_apply, divisor_apply]

/-- **If the Jacobian is divisible then so is the class group of an affine chart.** The chart is
a Dedekind `k`-subalgebra `B` of `F` with fraction field `F`, and `hq` asks that at least one
place of `F/k` lie outside `Spec B` — the point at infinity, which is what allows a class of
arbitrary degree to be corrected to degree zero. -/
theorem exists_pow_eq_of_isPicZeroDivisible [CharZero k] [IsAlgClosed k]
    (H : IsPicZeroDivisible k F) {q : Place k F} (hq : ¬ B ≤ q.toSubalgebra)
    {n : ℕ} (hn : n ≠ 0) (C : ClassGroup B) : ∃ D, D ^ n = C := by
  refine ClassGroup.exists_pow_eq_of_forall_prime (fun P hP ↦ ?_) C
  have hP0 : (P : Ideal ↥B) ≠ ⊥ := hP.ne_zero
  set v : HeightOneSpectrum ↥B := ⟨P, (Ideal.prime_iff_isPrime hP0).1 hP, hP0⟩
  set p : Place k F := Place.ofHeightOneSpectrum v
  -- the degree-zero class of `p - q`
  set D₀ : Divisor k F := Finsupp.single p 1 - Finsupp.single q 1 with hD₀
  have hdeg : Divisor.deg D₀ = 0 := by
    rw [hD₀, map_sub, Divisor.deg_single, Divisor.deg_single, p.degree_eq_one, q.degree_eq_one,
      sub_self]
  obtain ⟨b, hb⟩ := H n hn (Pic.mk k F D₀) (by rw [Pic.deg_mk]; exact hdeg)
  obtain ⟨E, rfl⟩ := Pic.mk_surjective b
  rw [← map_nsmul] at hb
  obtain ⟨x, hx0, hx⟩ := Pic.mk_eq_mk_iff.1 hb
  -- restrict the relation to `Spec B` and read it as an equation of fractional ideals
  have hrestrict : restrictDivisor B (divisor k x) + Finsupp.single v 1
      = n • restrictDivisor B E := by
    rw [hx, map_sub, map_nsmul, hD₀, map_sub, restrictDivisor_single_ofHeightOneSpectrum,
      restrictDivisor_single_of_not_le hq, sub_zero, sub_add_cancel]
  refine ClassGroup.exists_pow_eq_mk0 F (x := x)
    (ofDivisor_ne_zero F (restrictDivisor B E)) ?_
  rw [← ofDivisor_nsmul, ← hrestrict, ofDivisor_add, ofDivisor_restrictDivisor_divisor hx0,
    ofDivisor_single, zpow_one, mul_comm]

end Chart

end FunctionField

/-- **If the Jacobian of `F/k` is divisible then so is the class group of every Dedekind domain
of finite type over `k` with fraction field `F`.** The domain is presented as an affine chart by
`FunctionField.exists_chart_eq_range`. A field is excluded, its class group being trivial
anyway; the hypothesis is no restriction under `[Algebra.IsFunctionField k F]`, since a field of
finite type over `k` would make `F` algebraic over `k`. -/
theorem ClassGroup.exists_pow_eq_of_isPicZeroDivisible (k : Type*) {R F : Type*} [Field k]
    [IsAlgClosed k] [CharZero k] [CommRing R] [IsDedekindDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [Field F] [Algebra R F] [IsFractionRing R F] [Algebra k F]
    [IsScalarTower k R F] [Algebra.IsFunctionField k F] (hR : ¬ IsField R)
    (H : FunctionField.IsPicZeroDivisible k F) {n : ℕ} (hn : n ≠ 0) (C : ClassGroup R) :
    ∃ D, D ^ n = C := by
  obtain ⟨t, ht, hfd, hchart⟩ := FunctionField.exists_chart_eq_range (F := F) k hR
  have := hfd
  have : IsDedekindDomain ↥(FunctionField.chart k t) := FunctionField.isDedekindDomain_chart ht
  have : IsFractionRing ↥(FunctionField.chart k t) F := FunctionField.isFractionRing_chart
  obtain ⟨q, hqord⟩ := FunctionField.exists_ord_neg_of_transcendental ht
  have hq : ¬ FunctionField.chart k t ≤ q.toSubalgebra := fun h ↦
    absurd (h (FunctionField.self_mem_chart k t)) ((FunctionField.Place.ord_neg_iff q).1 hqord)
  have hRB : R ≃+* ↥(FunctionField.chart k t) :=
    (AlgEquiv.ofInjective (IsScalarTower.toAlgHom k R F)
      (IsFractionRing.injective R F)).toRingEquiv.trans
      (Subalgebra.equivOfEq _ _ hchart).toRingEquiv
  obtain ⟨D, hD⟩ := FunctionField.exists_pow_eq_of_isPicZeroDivisible H hq hn
    (ClassGroup.mulEquiv hRB C)
  exact ⟨(ClassGroup.mulEquiv hRB).symm D, by rw [← map_pow, hD, MulEquiv.symm_apply_apply]⟩
