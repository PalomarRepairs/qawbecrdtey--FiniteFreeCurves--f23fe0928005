module

public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import ToMathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

@[expose] public section

/-!
# The order of vanishing of a discrete valuation ring, as an integer

Destined for `Mathlib/RingTheory/OrderOfVanishing/Noetherian.lean`, at the end of its
`IsDiscreteValuationRing` section. The merge costs nothing once
`IsDedekindDomain.HeightOneSpectrum.valuation_maximalIdeal_valuationSubringAtPrime` is merged
into `Mathlib/RingTheory/Valuation/Discrete/IsDiscreteValuationRing.lean`, which the destination
already imports.

Mathlib's ring-level order of vanishing `Ring.ordFrac R : K →*₀ ℤᵐ⁰` is multiplicatively
written, and `AlgebraicGeometry.Scheme.ord` unwraps it to `ℤ` for a stalk of a scheme. A theory
of divisors on a curve wants that unwrapping without a scheme, so this file performs it at the
ring level: `Ring.ordFracInt R x` is `Ring.ordFrac R x` read through `WithZero.log`, which is
the unwrapping `AlgebraicGeometry.Scheme.ord` performs for the stalk at a codimension-one point
(it spells it `WithZero.unzeroD 1`, which agrees with `WithZero.log` but carries none of its
API). The two are not yet identified — `Scheme.ord` is built from `Scheme.ordHom` and guards
itself with a `dif` on `coheight z = 1` — and on merge it would be worth redefining it through
this one.

* `Ring.ordFracInt`: the order of vanishing as an integer, `0` at `x = 0` by convention;
* `Ring.ordFracInt_eq_neg_log_valuation`: the order is minus the logarithm of the adic valuation,
  which is where all the arithmetic below comes from;
* `Ring.ordFracInt_eq_iff`, `Ring.le_ordFracInt_iff`: the translation back to `Ring.ordFrac`;
* `Ring.ordFracInt_nonneg_iff` and its variants: the order is nonnegative exactly on `R`, so it
  determines `R` inside `K`;
* `Ring.ordFracInt_valuationSubringAtPrime`: for a Dedekind domain, the order of vanishing in
  the local ring at a height-one prime is the adic valuation of that prime — the statement that
  a multiplicity may be computed in any affine chart containing the point.
-/

open WithZero IsDedekindDomain

namespace Ring

section IsDiscreteValuationRing

variable (R : Type*) {K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The order of vanishing at a discrete valuation ring `R` of an element of its fraction field,
as an integer: the exponent of a uniformizer, negative at a pole. By convention
`ordFracInt R 0 = 0`. This is `Ring.ordFrac` read additively, the same unwrapping
`AlgebraicGeometry.Scheme.ord` performs for the stalk of a scheme. -/
noncomputable def ordFracInt (x : K) : ℤ :=
  (ordFrac R (K := K) x).log

theorem ordFracInt_def (x : K) : ordFracInt R x = (ordFrac R (K := K) x).log := rfl

variable {R}

theorem ordFrac_ne_zero {x : K} (hx : x ≠ 0) : ordFrac R (K := K) x ≠ 0 :=
  (map_ne_zero (ordFrac R (K := K))).2 hx

variable (R)

/-- The order of vanishing is minus the logarithm of the adic valuation. -/
theorem ordFracInt_eq_neg_log_valuation (x : K) :
    ordFracInt R x = -((IsDiscreteValuationRing.maximalIdeal R).valuation K x).log := by
  rw [ordFracInt_def, ordFrac_eq_valuation_inv, log_inv]

theorem ordFracInt_eq_iff {x : K} (hx : x ≠ 0) {n : ℤ} :
    ordFracInt R x = n ↔ ordFrac R x = exp n := by
  rw [ordFracInt_def]
  exact ⟨fun hn ↦ by rw [← hn, exp_log (ordFrac_ne_zero hx)], fun hn ↦ by rw [hn, log_exp]⟩

theorem le_ordFracInt_iff {x : K} (hx : x ≠ 0) {n : ℤ} :
    n ≤ ordFracInt R x ↔ exp n ≤ ordFrac R (K := K) x := by
  rw [ordFracInt_def, le_log_iff_exp_le (ordFrac_ne_zero hx)]

@[simp]
theorem ordFracInt_zero : ordFracInt R (0 : K) = 0 := by simp [ordFracInt_def]

@[simp]
theorem ordFracInt_one : ordFracInt R (1 : K) = 0 := by simp [ordFracInt_def]

theorem ordFracInt_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordFracInt R (x * y) = ordFracInt R x + ordFracInt R y := by
  rw [ordFracInt_def, ordFracInt_def, ordFracInt_def, map_mul,
    log_mul (ordFrac_ne_zero hx) (ordFrac_ne_zero hy)]

@[simp]
theorem ordFracInt_inv (x : K) : ordFracInt R x⁻¹ = -ordFracInt R x := by
  rw [ordFracInt_def, ordFracInt_def, map_inv₀, log_inv]

/-- The order of vanishing is nonnegative exactly on the ring. -/
theorem ordFracInt_nonneg_iff {x : K} : 0 ≤ ordFracInt R x ↔ x ∈ (algebraMap R K).range := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hv : (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≠ 0 :=
    ((IsDiscreteValuationRing.maximalIdeal R).valuation K).ne_zero_iff.2 hx
  rw [ordFracInt_eq_neg_log_valuation, neg_nonneg, log_le_iff_le_exp hv, exp_zero]
  exact ⟨fun h ↦ RingHom.mem_range.2 (IsDiscreteValuationRing.exists_lift_of_le_one h),
    by rintro ⟨a, rfl⟩; exact HeightOneSpectrum.valuation_le_one _ a⟩

theorem ordFracInt_neg_iff {x : K} : ordFracInt R x < 0 ↔ x ∉ (algebraMap R K).range := by
  rw [← not_le, ordFracInt_nonneg_iff]

theorem ordFracInt_pos_iff {x : K} : 0 < ordFracInt R x ↔ x⁻¹ ∉ (algebraMap R K).range := by
  rw [← ordFracInt_neg_iff (R := R) (x := x⁻¹), ordFracInt_inv]
  lia

theorem ordFracInt_eq_zero_iff {x : K} :
    ordFracInt R x = 0 ↔ x ∈ (algebraMap R K).range ∧ x⁻¹ ∈ (algebraMap R K).range := by
  rw [← ordFracInt_nonneg_iff (R := R) (x := x), ← ordFracInt_nonneg_iff (R := R) (x := x⁻¹),
    ordFracInt_inv]
  lia

/-- The order of vanishing is unchanged by a sign: `-1` is a unit. -/
@[simp]
theorem ordFracInt_neg (x : K) : ordFracInt R (-x) = ordFracInt R x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hmem : (-1 : K) ∈ (algebraMap R K).range := ⟨-1, by simp⟩
  have h1 : ordFracInt R (-1 : K) = 0 :=
    (ordFracInt_eq_zero_iff R).2 ⟨hmem, by simp⟩
  have h2 : ordFracInt R ((-1 : K) * x) = ordFracInt R (-1 : K) + ordFracInt R x :=
    ordFracInt_mul R (by simp) hx
  rw [← neg_one_mul, h2, h1, zero_add]

/-- The order of vanishing is ultrametric. -/
theorem ordFracInt_add {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (ordFracInt R x) (ordFracInt R y) ≤ ordFracInt R (x + y) := by
  have hax := ordFrac_ne_zero (R := R) (K := K) hx
  have hay := ordFrac_ne_zero (R := R) (K := K) hy
  have haxy := ordFrac_ne_zero (R := R) (K := K) hxy
  have h := ordFrac_add (R := R) (K := K) x y hxy
  simp only [ordFracInt_def]
  rcases le_total (ordFrac R (K := K) x) (ordFrac R (K := K) y) with hle | hle
  · rw [min_eq_left hle] at h
    exact le_trans (min_le_left _ _) ((log_le_log hax haxy).2 h)
  · rw [min_eq_right hle] at h
    exact le_trans (min_le_right _ _) ((log_le_log hay haxy).2 h)

/-- **The ultrametric equality**: when the orders of two nonzero elements differ, the order of
their sum is the smaller one. -/
theorem ordFracInt_add_eq_of_lt {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ordFracInt R x < ordFracInt R y) : ordFracInt R (x + y) = ordFracInt R x := by
  have hxy : x + y ≠ 0 := fun h0 ↦ by
    have : y = -x := eq_neg_of_add_eq_zero_right h0
    rw [this, ordFracInt_neg] at h
    exact lt_irrefl _ h
  refine le_antisymm ?_ (le_trans (min_eq_left h.le).ge (ordFracInt_add R hx hy hxy))
  have hx' : x = (x + y) + -y := by ring
  have := ordFracInt_add R hxy (neg_ne_zero.2 hy) (by rw [← hx']; exact hx)
  rw [← hx', ordFracInt_neg] at this
  rcases le_or_gt (ordFracInt R (x + y)) (ordFracInt R y) with hle | hlt
  · rwa [min_eq_left hle] at this
  · rw [min_eq_right hlt.le] at this
    exact absurd this (not_le.2 h)

/-- A uniformizer has order one. -/
theorem ordFracInt_algebraMap_eq_one {ϖ : R} (hϖ : Irreducible ϖ) :
    ordFracInt R (algebraMap R K ϖ) = 1 :=
  (ordFracInt_eq_iff R (by simpa using hϖ.ne_zero)).2 (ordFrac_irreducible hϖ)

theorem ordFracInt_zpow (x : K) (n : ℤ) : ordFracInt R (x ^ n) = n * ordFracInt R x := by
  rw [ordFracInt_def, ordFracInt_def, map_zpow₀, log_zpow, zsmul_eq_mul, Int.cast_id]

/-- The order of vanishing takes every integer value: the powers of a uniformizer. -/
theorem exists_ordFracInt_eq (n : ℤ) : ∃ x : K, x ≠ 0 ∧ ordFracInt R x = n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hne : algebraMap R K ϖ ≠ 0 := by
    simpa [IsFractionRing.to_map_eq_zero_iff (K := K)] using hϖ.ne_zero
  exact ⟨algebraMap R K ϖ ^ n, zpow_ne_zero _ hne, by
    rw [ordFracInt_zpow, ordFracInt_algebraMap_eq_one R hϖ, mul_one]⟩

/-- A nonzero element of the ring has order zero exactly when it is a unit. -/
theorem ordFracInt_algebraMap_eq_zero_iff {r : R} (hr : r ≠ 0) :
    ordFracInt R (algebraMap R K r) = 0 ↔ IsUnit r := by
  rw [isUnit_iff_ordFrac_one_of_isDiscreteValuationRing (K := K),
    ordFracInt_eq_iff R (by simpa [IsFractionRing.to_map_eq_zero_iff (K := K)] using hr),
    exp_zero]

/-- A nonzero element of the ring has positive order exactly when it lies in the maximal
ideal. -/
theorem ordFracInt_algebraMap_pos_iff {r : R} (hr : r ≠ 0) :
    0 < ordFracInt R (algebraMap R K r) ↔ r ∈ IsLocalRing.maximalIdeal R := by
  have h0 : 0 ≤ ordFracInt R (algebraMap R K r) := (ordFracInt_nonneg_iff R).2 ⟨r, rfl⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    ← ordFracInt_algebraMap_eq_zero_iff R (K := K) hr]
  lia

end IsDiscreteValuationRing

section DedekindDomain

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- The order of vanishing in the local ring of a Dedekind domain at a height-one prime is the
adic valuation of that prime: a multiplicity may be computed in any affine chart containing the
point. -/
theorem ordFracInt_valuationSubringAtPrime (v : HeightOneSpectrum A) (x : K) :
    ordFracInt ↥(v.valuationSubringAtPrime K) x = -(v.valuation K x).log := by
  rw [ordFracInt_eq_neg_log_valuation, v.valuation_maximalIdeal_valuationSubringAtPrime]

end DedekindDomain

end Ring
