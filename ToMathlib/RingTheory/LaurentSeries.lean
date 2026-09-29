module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.LaurentSeries
public import ToMathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import ToMathlib.RingTheory.PowerSeries.Expand

@[expose] public section

/-!
# Rational functions as Laurent series, and the ramified substitution `X ↦ X ^ e`

Destined for `Mathlib/RingTheory/LaurentSeries.lean`. The merge costs one import,
`Mathlib/RingTheory/PowerSeries/Expand.lean`, which does not import Laurent series, so there is
no cycle; the polynomial files used below are already reachable from there.

* `LaurentSeries.mem_range_ofPowerSeries_iff`, `LaurentSeries.mul_single_mem_range_ofPowerSeries`,
  `LaurentSeries.exists_nonneg_natCast_mul_add_order`:
  a Laurent series is a power series exactly when it has no coefficients in negative degrees, and
  multiplying by a large enough power of `X` — one whose exponent may be taken to be a multiple
  of any given `e ≠ 0` — always makes it one.
* `LaurentSeries.exists_scaleRoots_single_mem_lifts`: clearing denominators. Scaling the roots of
  a monic polynomial over `R⸨X⸩` by a large enough power of `X` makes it one over `R⟦X⟧`.
* `LaurentSeries.expand`: the substitution `X ↦ X ^ e`, that is, `∑ aₙ Xⁿ ↦ ∑ aₙ Xⁿᵉ`. It is
  `HahnSeries.embDomainRingHom` along multiplication by `e` on the value group `ℤ`.
* `LaurentSeries.expand_ofPowerSeries`: it extends `PowerSeries.expand`.
* `RatFunc.toLaurentSeries`: the embedding `K(X) → K⸨X⸩`. Mathlib's `RatFunc.coeToLaurentSeries`
  is a coercion for an `Algebra (RatFunc K) K⸨X⸩` instance that is not in scope outside
  `Mathlib/RingTheory/LaurentSeries.lean` itself, so the map has to be built by hand from the
  universal property of the fraction field.

`expand` is a ring homomorphism rather than an `R`-algebra homomorphism, unlike
`PowerSeries.expand`, because `R⸨X⸩` carries two `Algebra R` instances that are equal but not
definitionally so: `HahnSeries.instAlgebra`, through `HahnSeries.C`, and
`HahnSeries.powerSeriesAlgebra`, through `HahnSeries.ofPowerSeries`. `LaurentSeries.expand_C`
records that the substitution fixes the constants either way. A ring homomorphism is also what
`Polynomial.map` consumes, which is how the substitution is used.
-/

open scoped Polynomial PowerSeries

namespace LaurentSeries

open HahnSeries

variable {R : Type*}

section Range

variable [Semiring R]

/-- A Laurent series comes from a power series exactly when its negative coefficients vanish. -/
theorem mem_range_ofPowerSeries_iff {x : R⸨X⸩} :
    x ∈ Set.range (ofPowerSeries ℤ R) ↔ ∀ n < 0, x.coeff n = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩ n hn
    simp [PowerSeries.coeff_coe, hn]
  · intro h
    refine ⟨PowerSeries.mk fun n ↦ x.coeff n, ?_⟩
    ext n
    obtain hn | hn := lt_or_ge n 0
    · simp [PowerSeries.coeff_coe, hn, h n hn]
    · simp [PowerSeries.coeff_coe, hn.not_gt, Int.natAbs_of_nonneg hn]

/-- Multiplying a Laurent series by a large enough power of `X` turns it into a power series. -/
theorem mul_single_mem_range_ofPowerSeries (x : R⸨X⸩) {k : ℤ} (hk : 0 ≤ k + x.order) :
    x * single k (1 : R) ∈ Set.range (ofPowerSeries ℤ R) := by
  rw [mem_range_ofPowerSeries_iff]
  intro n hn
  rw [coeff_mul_single, mul_one]
  exact coeff_eq_zero_of_lt_order (by lia)

/-- A large enough multiple of a nonzero `e` dominates the pole order of a Laurent series. This
is the hypothesis of `LaurentSeries.mul_single_mem_range_ofPowerSeries` for a shift by a
multiple of `e`, which is what the substitution `X ↦ X ^ e` needs. -/
theorem exists_nonneg_natCast_mul_add_order {e : ℕ} (he : e ≠ 0) (x : R⸨X⸩) :
    ∃ N : ℕ, 0 ≤ ((e * N : ℕ) : ℤ) + x.order := by
  refine ⟨x.order.natAbs, ?_⟩
  push_cast
  rw [x.order.abs_eq_natAbs]
  have : (x.order.natAbs : ℤ) ≤ (e : ℤ) * (x.order.natAbs : ℤ) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he)
  lia

end Range

section ClearDenominators

variable [Semiring R]

open Finset Polynomial in
/-- **Clearing denominators.** Scaling the roots of a monic polynomial over `R⸨X⸩` by a large
enough power of `X` turns its coefficients into power series: the `j`-th coefficient is
multiplied by `X ^ ((n - j) * N)`, and `n - j` is positive below the degree. -/
theorem exists_scaleRoots_single_mem_lifts {f : R⸨X⸩[X]} (hf : f.Monic) :
    ∃ N : ℕ, f.scaleRoots (single (N : ℤ) 1) ∈ lifts (ofPowerSeries ℤ R) := by
  refine ⟨(range (f.natDegree + 1)).sup fun j ↦ (f.coeff j).order.natAbs, ?_⟩
  rw [lifts_iff_coeff_lifts]
  intro j
  rw [coeff_scaleRoots, single_pow, one_pow, nsmul_eq_mul]
  refine mul_single_mem_range_ofPowerSeries _ ?_
  obtain hj | hj := lt_or_ge j f.natDegree
  · set N : ℕ := (range (f.natDegree + 1)).sup fun j ↦ (f.coeff j).order.natAbs
    have hle : (f.coeff j).order.natAbs ≤ N :=
      le_sup (f := fun j ↦ (f.coeff j).order.natAbs) (mem_range.mpr (by lia))
    have hmul : (N : ℤ) ≤ ((f.natDegree - j : ℕ) : ℤ) * (N : ℤ) :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.sub_pos_of_lt hj)
    lia
  · have hz : (f.coeff j).order = 0 := by
      obtain rfl | hj' := eq_or_lt_of_le hj
      · rw [hf.coeff_natDegree, order_one]
      · rw [f.coeff_eq_zero_of_natDegree_lt hj', order_zero]
    simp [hz, Nat.sub_eq_zero_of_le hj]

end ClearDenominators

section Expand

variable (R) in
/-- The ramified substitution `X ↦ X ^ e` on Laurent series: `∑ aₙ Xⁿ ↦ ∑ aₙ Xⁿᵉ`. It is the
extension of `PowerSeries.expand` (`LaurentSeries.expand_ofPowerSeries`), and it multiplies the
`X`-adic valuation by `e`. -/
noncomputable def expand [Semiring R] (e : ℕ) (he : e ≠ 0) : R⸨X⸩ →+* R⸨X⸩ :=
  embDomainRingHom (AddMonoidHom.mulLeft (e : ℤ))
    (fun a b h ↦ by
      simpa using mul_left_cancel₀ (a := (e : ℤ)) (Int.natCast_ne_zero.2 he) (by simpa using h))
    (fun g g' ↦ by
      simpa using mul_le_mul_iff_of_pos_left (a := (e : ℤ)) (b := g) (c := g')
        (Int.natCast_pos.mpr (Nat.pos_of_ne_zero he)))

variable [Semiring R] (e : ℕ) (he : e ≠ 0)

@[simp]
theorem expand_single (g : ℤ) (r : R) :
    expand R e he (single g r) = single ((e : ℤ) * g) r :=
  embDomain_single

@[simp]
theorem coeff_expand_mul (x : R⸨X⸩) (n : ℤ) :
    (expand R e he x).coeff ((e : ℤ) * n) = x.coeff n :=
  embDomain_coeff (a := n)

theorem coeff_expand_of_not_dvd (x : R⸨X⸩) {n : ℤ} (h : ¬ (e : ℤ) ∣ n) :
    (expand R e he x).coeff n = 0 := by
  refine embDomain_of_notMem_range ?_
  rintro ⟨m, rfl⟩
  exact h ⟨m, rfl⟩

theorem expand_C (r : R) : expand R e he (C r) = C r :=
  embDomainRingHom_C

/-- The ramified substitution is injective. -/
theorem expand_injective : Function.Injective (expand R e he) := fun x y h ↦ by
  ext n
  simpa using congrArg (fun z ↦ HahnSeries.coeff z ((e : ℤ) * n)) h

/-- Two ramified substitutions compose to one. -/
theorem expand_expand (f : ℕ) (hf : f ≠ 0) (x : R⸨X⸩) :
    expand R e he (expand R f hf x) = expand R (e * f) (Nat.mul_ne_zero he hf) x := by
  ext n
  by_cases hef : ((e * f : ℕ) : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hef
    rw [coeff_expand_mul, show ((e * f : ℕ) : ℤ) * m = (e : ℤ) * ((f : ℤ) * m) by push_cast; ring,
      coeff_expand_mul, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ hef]
    by_cases hd : (e : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := hd
      rw [coeff_expand_mul, coeff_expand_of_not_dvd]
      exact fun ⟨k, hk⟩ ↦ hef ⟨k, by rw [hk, Nat.cast_mul, mul_assoc]⟩
    · rw [coeff_expand_of_not_dvd _ _ _ hd]

/-- `LaurentSeries.expand_expand` as an equation of ring homomorphisms. That is the form
`Polynomial.map_map` needs, since `Polynomial.map` takes a ring homomorphism. -/
theorem expand_comp_expand (f : ℕ) (hf : f ≠ 0) :
    (expand R e he).comp (expand R f hf) = expand R (e * f) (Nat.mul_ne_zero he hf) :=
  RingHom.ext (expand_expand e he f hf)

/-- Two ramified substitutions with equal exponents agree. This is the form in which
`LaurentSeries.expand_expand` is usually applied, since the exponent there is a product. -/
theorem expand_congr {f : ℕ} (hf : f ≠ 0) (h : e = f) (x : R⸨X⸩) :
    expand R e he x = expand R f hf x := by subst h; rfl

/-- `LaurentSeries.expand_congr` as an equation of ring homomorphisms. -/
theorem expand_eq_expand {f : ℕ} (hf : f ≠ 0) (h : e = f) :
    (expand R e he : R⸨X⸩ →+* R⸨X⸩) = expand R f hf :=
  RingHom.ext (expand_congr e he hf h)

/-- The powers `1, X, …, X ^ (e-1)` are independent over the Laurent series in `X ^ e`. -/
theorem eq_zero_of_sum_expand_mul_single_eq_zero {c : Fin e → R⸨X⸩}
    (hc : ∑ j : Fin e, expand R e he (c j) * single (j : ℤ) 1 = 0) (j : Fin e) : c j = 0 := by
  ext t
  have hco := congrArg (fun z : R⸨X⸩ ↦ z.coeff ((e : ℤ) * t + (j : ℤ))) hc
  simp only [coeff_zero, HahnSeries.coeff_sum, coeff_mul_single, mul_one] at hco
  rw [Finset.sum_eq_single j (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)] at hco
  · simpa using hco
  · refine coeff_expand_of_not_dvd _ _ _ fun hd ↦ hk (Fin.ext ?_)
    have hjk : (e : ℤ) ∣ ((j : ℤ) - (k : ℤ)) := by
      simpa [add_sub_assoc, add_comm] using hd.sub (Dvd.intro t rfl)
    have hjlt : ((j : ℕ) : ℤ) < (e : ℤ) := by exact_mod_cast j.isLt
    have hklt : ((k : ℕ) : ℤ) < (e : ℤ) := by exact_mod_cast k.isLt
    have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
    have hk0 : (0 : ℤ) ≤ ((k : ℕ) : ℤ) := Int.natCast_nonneg _
    have := Int.eq_zero_of_abs_lt_dvd hjk (by rw [abs_lt]; constructor <;> lia)
    exact_mod_cast (sub_eq_zero.1 this).symm

section Map

variable {S : Type*} [Semiring S] (f : R →+* S)

/-- The coefficientwise map of Laurent series commutes with the substitution `X ↦ X ^ e`. -/
theorem mapRingHom_expand (x : R⸨X⸩) :
    HahnSeries.mapRingHom f (expand R e he x) = expand S e he (HahnSeries.mapRingHom f x) := by
  ext n
  by_cases hd : (e : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hd
    simp
  · simp [coeff_expand_of_not_dvd _ _ _ hd]

end Map

end Expand

section Rescale

variable [CommSemiring R] (u : Rˣ)

/-- The substitution `X ↦ u * X` on Laurent series: `∑ aₙ Xⁿ ↦ ∑ uⁿ aₙ Xⁿ`. It is the
Laurent-series analogue of `PowerSeries.rescale`, whose scalar is an arbitrary element of `R`;
here it has to be a unit, because the exponents are integers.

Together with `LaurentSeries.expand` this describes the ramified extensions of `K⸨X⸩`: the
rescalings by the `e`-th roots of unity are exactly the automorphisms fixing the image of
`LaurentSeries.expand K e` (`LaurentSeries.rescale_eq_self_iff`). -/
noncomputable def rescale : R⸨X⸩ →+* R⸨X⸩ where
  toFun x :=
    { coeff := fun n ↦ ((u ^ n : Rˣ) : R) * x.coeff n
      isPWO_support' := x.isPWO_support.mono fun _ ↦ right_ne_zero_of_mul }
  map_one' := by
    ext n
    obtain h | h := eq_or_ne n 0 <;> simp [coeff_one, h]
  map_mul' x y := by
    ext n
    change ((u ^ n : Rˣ) : R) * (x * y).coeff n = _
    rw [coeff_mul, coeff_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun ij hij ↦ ?_).trans
      (Finset.sum_subset (fun ij hij ↦ ?_) fun ij hij hij' ↦ ?_).symm
    · rw [show ((u ^ n : Rˣ) : R) = ((u ^ ij.1 : Rˣ) : R) * ((u ^ ij.2 : Rˣ) : R) by
        rw [← Units.val_mul, ← zpow_add, (Finset.mem_antidiagonal.mp hij).2.2]]
      ring
    · simp only [Finset.mem_antidiagonal, mem_support, Units.mul_right_eq_zero, ne_eq] at hij ⊢
      exact hij
    · exact absurd (Finset.mem_antidiagonal.mpr (by
        simpa only [mem_support, Units.mul_right_eq_zero, ne_eq] using
          Finset.mem_antidiagonal.mp hij)) hij'
  map_zero' := by ext n; simp
  map_add' x y := by ext n; exact mul_add _ _ _

@[simp]
theorem coeff_rescale (x : R⸨X⸩) (n : ℤ) :
    (rescale u x).coeff n = ((u ^ n : Rˣ) : R) * x.coeff n :=
  rfl

@[simp]
theorem rescale_single (g : ℤ) (r : R) :
    rescale u (single g r) = single g (((u ^ g : Rˣ) : R) * r) := by
  ext n
  obtain h | h := eq_or_ne n g <;> simp [h]

@[simp]
theorem rescale_one : rescale (1 : Rˣ) = RingHom.id R⸨X⸩ := by
  ext x n
  simp

/-- Rescalings compose. -/
theorem rescale_rescale (v : Rˣ) (x : R⸨X⸩) :
    rescale u (rescale v x) = rescale (u * v) x := by
  ext n
  simp [mul_zpow, mul_assoc]

/-- The rescaling by `u` is an automorphism: rescaling by `u⁻¹` undoes it. -/
noncomputable def rescaleEquiv : R⸨X⸩ ≃+* R⸨X⸩ :=
  RingEquiv.ofRingHom (rescale u) (rescale u⁻¹)
    (by ext x; rw [RingHom.comp_apply, rescale_rescale, mul_inv_cancel, rescale_one])
    (by ext x; rw [RingHom.comp_apply, rescale_rescale, inv_mul_cancel, rescale_one])

@[simp]
theorem coe_rescaleEquiv : ⇑(rescaleEquiv u) = rescale u := rfl

/-- Rescaling by an `e`-th root of unity fixes every Laurent series in `X ^ e`. -/
theorem rescale_expand {e : ℕ} (he : e ≠ 0) (he' : u ^ e = 1) (x : R⸨X⸩) :
    rescale u (expand R e he x) = expand R e he x := by
  ext n
  rw [coeff_rescale]
  by_cases hd : (e : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [zpow_mul, zpow_natCast, he', one_zpow, Units.val_one, one_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ hd, mul_zero]

/-- The substitution `X ↦ X ^ e` turns the rescaling by `u ^ e` into the rescaling by `u`. Over
`ℂ` with `e = 2` and `u = I` this is the passage from one square root of `X` to the other. -/
theorem expand_rescale {e : ℕ} (he : e ≠ 0) (x : R⸨X⸩) :
    expand R e he (rescale (u ^ e) x) = rescale u (expand R e he x) := by
  ext n
  by_cases hd : (e : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [coeff_expand_mul, coeff_rescale, coeff_rescale, coeff_expand_mul, zpow_mul, zpow_natCast]
  · rw [coeff_expand_of_not_dvd _ _ _ hd, coeff_rescale, coeff_expand_of_not_dvd _ _ _ hd,
      mul_zero]

/-- The coefficientwise map of Laurent series commutes with the rescalings. -/
theorem mapRingHom_rescale {S : Type*} [CommSemiring S] (f : R →+* S) (x : R⸨X⸩) :
    HahnSeries.mapRingHom f (rescale u x)
      = rescale (Units.map (f : R →* S) u) (HahnSeries.mapRingHom f x) := by
  ext n
  rw [coeff_mapRingHom, coeff_rescale, coeff_rescale, coeff_mapRingHom, map_mul, ← map_zpow,
    Units.coe_map, MonoidHom.coe_coe]

end Rescale

section CommRing

variable [CommRing R] (e : ℕ) (he : e ≠ 0)

/-- The substitution `X ↦ X ^ e` on Laurent series extends the one on power series. -/
theorem expand_ofPowerSeries (φ : R⟦X⟧) :
    expand R e he (ofPowerSeries ℤ R φ)
      = ofPowerSeries ℤ R (PowerSeries.expand (R := R) e he φ) := by
  ext n
  by_cases hdvd : (e : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hdvd
    rw [coeff_expand_mul]
    rcases lt_or_ge m 0 with hm | hm
    · rw [PowerSeries.coeff_coe, ite_eq_left hm, PowerSeries.coeff_coe,
        ite_eq_left (mul_neg_of_pos_of_neg (Int.natCast_pos.2 (Nat.pos_of_ne_zero he)) hm)]
    · lift m to ℕ using hm with k
      rw [PowerSeries.coeff_coe, ite_eq_right (not_lt.2 (Int.natCast_nonneg k)),
        PowerSeries.coeff_coe, ite_eq_right (not_lt.2 (by positivity))]
      simp [Int.natAbs_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ hdvd]
    rcases lt_or_ge n 0 with hn | hn
    · rw [PowerSeries.coeff_coe, ite_eq_left hn]
    · rw [PowerSeries.coeff_coe, ite_eq_right hn.not_gt]
      refine (PowerSeries.coeff_expand_of_not_dvd e he φ fun hd ↦ hdvd ?_).symm
      rw [← Int.natAbs_of_nonneg hn]
      exact Int.natCast_dvd_natCast.2 hd

/-- A Laurent series is a series in `X ^ e` exactly when its coefficients away from the multiples
of `e` vanish. Multiplying by a large power of `X` reduces this to the power series statement
`PowerSeries.mem_range_expand_iff`. -/
theorem mem_range_expand_iff {x : R⸨X⸩} :
    x ∈ Set.range (expand R e he) ↔ ∀ n : ℤ, ¬ (e : ℤ) ∣ n → x.coeff n = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ n hn
    exact coeff_expand_of_not_dvd _ _ _ hn
  · intro h
    obtain ⟨N, hN⟩ := exists_nonneg_natCast_mul_add_order he x
    obtain ⟨φ, hφ⟩ := mul_single_mem_range_ofPowerSeries x hN
    have hcoeff : ∀ m : ℕ, ¬ e ∣ m → φ.coeff m = 0 := by
      intro m hm
      have hm' : ¬ (e : ℤ) ∣ ((m : ℤ) - (e : ℤ) * (N : ℤ)) := fun hd ↦ hm <| by
        have : (e : ℤ) ∣ (m : ℤ) := by simpa using hd.add (dvd_rfl.mul_right (N : ℤ))
        exact_mod_cast this
      have hco := congrArg (fun z : R⸨X⸩ ↦ z.coeff (m : ℤ)) hφ
      simp only [PowerSeries.coeff_coe, ite_eq_right (not_lt.2 (Int.natCast_nonneg m)),
        Int.natAbs_natCast, coeff_mul_single, mul_one, Nat.cast_mul] at hco
      rw [hco, h _ hm']
    obtain ⟨ψ, hψ⟩ := (PowerSeries.mem_range_expand_iff he).2 hcoeff
    refine ⟨ofPowerSeries ℤ R ψ * single (-(N : ℤ)) 1, ?_⟩
    rw [map_mul, expand_ofPowerSeries, hψ, expand_single, hφ, mul_assoc, single_mul_single,
      one_mul, show ((e * N : ℕ) : ℤ) + (e : ℤ) * -(N : ℤ) = 0 by push_cast; ring,
      single_zero_one, mul_one]

/-- Every Laurent series is the sum, over the residue classes `j` of the exponent modulo `e`, of a
series in `X ^ e` times `X ^ j`. With `LaurentSeries.eq_zero_of_sum_expand_mul_single_eq_zero`
this exhibits `R⸨X⸩` as a free module of rank `e` over the Laurent series in `X ^ e`. -/
theorem exists_sum_expand_mul_single (x : R⸨X⸩) :
    ∃ c : Fin e → R⸨X⸩, x = ∑ j : Fin e, expand R e he (c j) * single (j : ℤ) 1 := by
  obtain ⟨M, hM⟩ := exists_nonneg_natCast_mul_add_order he x
  obtain ⟨φ, hφ⟩ := mul_single_mem_range_ofPowerSeries x hM
  obtain ⟨ψ, hψ⟩ := PowerSeries.exists_sum_expand_mul_X_pow he φ
  refine ⟨fun j ↦ ofPowerSeries ℤ R (ψ j) * single (-(M : ℤ)) 1, ?_⟩
  have hx : x = ofPowerSeries ℤ R φ * single (-((e * M : ℕ) : ℤ)) 1 := by
    rw [hφ, mul_assoc, single_mul_single, add_neg_cancel, mul_one, single_zero_one, mul_one]
  rw [hx, hψ, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, ← expand_ofPowerSeries, ofPowerSeries_X_pow, expand_single, mul_assoc,
    mul_assoc, single_mul_single, single_mul_single, one_mul]
  rw [show (e : ℤ) * -(M : ℤ) + ((j : ℕ) : ℤ) = ((j : ℕ) : ℤ) + -((e * M : ℕ) : ℤ) by
    push_cast; ring]

/-- The coefficients of the Laurent series of a polynomial. -/
theorem coeff_algebraMap (f : R[X]) (n : ℤ) :
    (algebraMap R[X] R⸨X⸩ f).coeff n = if n < 0 then 0 else f.coeff n.natAbs := by
  change ((ofPowerSeries ℤ R) ((f : R[X]) : R⟦X⟧)).coeff n = _
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_coe]

/-- The substitution `X ↦ X ^ e` on Laurent series extends the one on polynomials. -/
theorem expand_algebraMap (f : R[X]) :
    expand R e he (algebraMap R[X] R⸨X⸩ f) = algebraMap R[X] R⸨X⸩ (Polynomial.expand R e f) := by
  change expand R e he (ofPowerSeries ℤ R (f : R⟦X⟧)) = ofPowerSeries ℤ R _
  rw [expand_ofPowerSeries, PowerSeries.expand_coe_polynomial]
  rfl

/-- The rescaling by a unit `u` extends the substitution `X ↦ u * X` on polynomials. -/
theorem rescale_algebraMap (u : Rˣ) (f : R[X]) :
    rescale u (algebraMap R[X] R⸨X⸩ f)
      = algebraMap R[X] R⸨X⸩ (f.comp (Polynomial.C (u : R) * Polynomial.X)) := by
  ext n
  rw [coeff_rescale, coeff_algebraMap, coeff_algebraMap]
  rcases lt_or_ge n 0 with hn | hn
  · rw [ite_eq_left hn, ite_eq_left hn, mul_zero]
  · lift n to ℕ using hn with m
    rw [ite_eq_right (not_lt.mpr (Int.natCast_nonneg m)),
      ite_eq_right (not_lt.mpr (Int.natCast_nonneg m)), Int.natAbs_natCast,
      Polynomial.comp_C_mul_X_coeff, zpow_natCast, Units.val_pow_eq_pow_val, mul_comm]

/-- `LaurentSeries.expand_ofPowerSeries` as an equation of ring homomorphisms, the form
`Polynomial.map_map` needs. -/
theorem expand_comp_ofPowerSeries :
    (expand R e he).comp (ofPowerSeries ℤ R)
      = (ofPowerSeries ℤ R).comp (PowerSeries.expand (R := R) e he : R⟦X⟧ →+* R⟦X⟧) :=
  RingHom.ext (expand_ofPowerSeries e he)

end CommRing

end LaurentSeries

open scoped LaurentSeries

/-- The embedding of the field of rational functions into the field of Laurent series, from the
universal property of the fraction field: `K(X)` is `Frac K[X]` and `K[X] → K⸨X⸩` is injective. -/
noncomputable def RatFunc.toLaurentSeries (F : Type*) [Field F] : RatFunc F →+* F⸨X⸩ :=
  IsFractionRing.lift ((faithfulSMul_iff_algebraMap_injective F[X] F⸨X⸩).mp inferInstance)

@[simp]
theorem RatFunc.toLaurentSeries_algebraMap {F : Type*} [Field F] (p : F[X]) :
    RatFunc.toLaurentSeries F (algebraMap F[X] (RatFunc F) p) = algebraMap F[X] F⸨X⸩ p :=
  IsFractionRing.lift_algebraMap _ p
