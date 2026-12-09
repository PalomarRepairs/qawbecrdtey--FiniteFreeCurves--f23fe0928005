module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

@[expose] public section

/-!
# The valuation subrings of `K` containing a Dedekind domain `R`

Destined for `Mathlib/RingTheory/DedekindDomain/AdicValuation/Valuation.lean`, after
`IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer` — not immediately after
`valuationSubringAtPrime_eq_valuationSubring`, since `exists_valuationSubringAtPrime_eq` uses
that later lemma. The merge costs nothing: everything used is already in that file or in a file
it imports.

Let `R` be a Dedekind domain with fraction field `K`. Mathlib associates to every height-one
prime `v` of `R` the valuation subring `v.valuationSubringAtPrime K`, the localization of `R`
at `v` seen inside `K`. This file shows that this is *all* of them:

* `IsDedekindDomain.HeightOneSpectrum.exists_valuationSubringAtPrime_eq`: a valuation subring of
  `K` that contains `R` and is not `K` itself is `v.valuationSubringAtPrime K` for some `v`;
* `IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_injective`: and for only one `v`;
* `IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrimeEquiv`: the resulting bijection.
* `IsDedekindDomain.HeightOneSpectrum.isDiscreteValuationRing_valuationSubringAtPrime`: and each
  of them is a discrete valuation ring.
* `IsDedekindDomain.HeightOneSpectrum.inv_algebraMap_mem_valuationSubringAtPrime_iff`: a nonzero
  `r : R` becomes a unit of `v.valuationSubringAtPrime K` exactly when it avoids `v`.
* `IsDedekindDomain.HeightOneSpectrum.residueFieldEquivQuotient`: its residue field is `R ⧸ v`.

The existence proof is the classical one. The candidate prime is the contraction `v` of the
maximal ideal of the valuation subring `O`; it is nonzero because otherwise every nonzero element
of `R` would be a unit of `O`, forcing `O = K`. The localization at `v` is then contained in `O`,
and a valuation subring of Krull dimension at most one has no proper coarsening but `K`
(`ValuationSubring.eq_of_le_of_ne_top`), so the containment is an equality.

This is the algebraic half of the statement that the points of a smooth affine curve, together
with the points at infinity, are the places of its function field.
-/

open IsDedekindDomain

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

@[simp]
theorem mem_valuationSubringAtPrime_iff (x : K) :
    x ∈ v.valuationSubringAtPrime K ↔ v.valuation K x ≤ 1 := by
  rw [valuationSubringAtPrime_eq_valuationSubring]
  exact Iff.rfl

theorem algebraMap_mem_valuationSubringAtPrime (r : R) :
    algebraMap R K r ∈ v.valuationSubringAtPrime K :=
  (mem_valuationSubringAtPrime_iff v _).2 (v.valuation_le_one r)

/-- The localization of a Dedekind domain at a height-one prime is a discrete valuation ring. -/
instance isDiscreteValuationRing_valuationSubringAtPrime :
    IsDiscreteValuationRing (v.valuationSubringAtPrime K) :=
  haveI := v.isPrime
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot _

/-- For `r : R` nonzero, `r⁻¹` lies in the localization of `R` at `v` exactly when `r` avoids
`v`. -/
theorem inv_algebraMap_mem_valuationSubringAtPrime_iff {r : R} (hr : r ≠ 0) :
    (algebraMap R K r)⁻¹ ∈ v.valuationSubringAtPrime K ↔ r ∉ v.asIdeal := by
  rw [mem_valuationSubringAtPrime_iff, map_inv₀, ← valuation_eq_one_iff_notMem (K := K) (r := r),
    inv_le_one₀ ((v.valuation K).pos_iff.2 (by simpa using hr))]
  exact ⟨fun h ↦ le_antisymm (v.valuation_le_one r) h, le_of_eq ∘ Eq.symm⟩

/-- The residue field of the localization of `R` at a height-one prime `v` is `R ⧸ v`. -/
noncomputable def residueFieldEquivQuotient :
    (R ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField ↥(v.valuationSubringAtPrime K) :=
  have := v.isMaximal
  (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal _).toRingEquiv

@[simp]
theorem residueFieldEquivQuotient_apply_mk (r : R) :
    v.residueFieldEquivQuotient (K := K) (Ideal.Quotient.mk _ r)
      = Ideal.Quotient.mk _ (algebraMap R ↥(v.valuationSubringAtPrime K) r) := rfl

theorem valuationSubringAtPrime_ne_top : v.valuationSubringAtPrime K ≠ ⊤ := by
  rw [valuationSubringAtPrime_eq_valuationSubring, Ne, Valuation.valuationSubring_eq_top_iff,
    not_not]
  infer_instance

variable (K) in
theorem valuationSubringAtPrime_injective :
    Function.Injective fun v : HeightOneSpectrum R ↦ v.valuationSubringAtPrime K := by
  intro p q h
  refine eq_of_valuation_isEquiv_valuation (K := K) ?_
  rw [Valuation.isEquiv_iff_valuationSubring, ← valuationSubringAtPrime_eq_valuationSubring,
    ← valuationSubringAtPrime_eq_valuationSubring]
  exact h

/-- A valuation subring of `K` that contains the Dedekind domain `R` and is not all of `K` is the
localization of `R` at one of its height-one primes. -/
theorem exists_valuationSubringAtPrime_eq {O : ValuationSubring K}
    (hR : ∀ r : R, algebraMap R K r ∈ O) (hO : O ≠ ⊤) :
    ∃ v : HeightOneSpectrum R, v.valuationSubringAtPrime K = O := by
  -- `unit r` records that `r : R` lands outside the maximal ideal of `O` exactly when its image
  -- is nonzero and invertible in `O`.
  have unit : ∀ r : R, (algebraMap R K r ∉ O.nonunits) ↔
      (algebraMap R K r ≠ 0 ∧ (algebraMap R K r)⁻¹ ∈ O) := by
    intro r
    rw [ValuationSubring.mem_nonunits_iff_or]
    tauto
  set φ : R →+* O := (algebraMap R K).codRestrict O hR
  have hφ' : ∀ r : R, ((φ r : O) : K) = algebraMap R K r := fun _ ↦ rfl
  set p : Ideal R := Ideal.comap φ (IsLocalRing.maximalIdeal O) with hp
  have hmem : ∀ r : R, r ∉ p ↔ algebraMap R K r ∉ O.nonunits := by
    intro r
    rw [hp, Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff, hφ']
  -- `p` is not zero: otherwise every nonzero element of `R` is invertible in `O`, so `O = K`.
  have hp0 : p ≠ ⊥ := by
    intro h
    refine hO (eq_top_iff.2 fun x _ ↦ ?_)
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    have hb' : b ∉ p := by
      rw [h, Ideal.mem_bot]
      exact nonZeroDivisors.ne_zero hb
    obtain ⟨-, hinv⟩ := (unit b).1 ((hmem b).1 hb')
    rw [div_eq_mul_inv]
    exact O.mul_mem _ _ (hR a) hinv
  refine ⟨⟨p, Ideal.IsPrime.comap _, hp0⟩, ?_⟩
  refine ValuationSubring.eq_of_le_of_ne_top _ (fun x hx ↦ ?_) hO
  obtain ⟨n, d, hnd⟩ := exists_primeCompl_mul_eq_of_integer _ x
    ((mem_valuationSubringAtPrime_iff _ x).1 hx)
  obtain ⟨hd0, hdinv⟩ := (unit d).1 ((hmem d).1 d.2)
  have : x = algebraMap R K n * (algebraMap R K d)⁻¹ := by
    field_simp
    exact hnd
  rw [this]
  exact O.mul_mem _ _ (hR n) hdinv

variable (R K) in
/-- The height-one primes of a Dedekind domain `R` are in bijection with the valuation subrings
of its fraction field `K` that contain `R` and are not `K` itself: the valuation subring attached
to a prime is the localization of `R` there. -/
noncomputable def valuationSubringAtPrimeEquiv :
    HeightOneSpectrum R ≃ {O : ValuationSubring K // (∀ r : R, algebraMap R K r ∈ O) ∧ O ≠ ⊤} :=
  Equiv.ofBijective
    (fun v ↦ ⟨v.valuationSubringAtPrime K, v.algebraMap_mem_valuationSubringAtPrime,
      v.valuationSubringAtPrime_ne_top⟩)
    ⟨fun _ _ h ↦ valuationSubringAtPrime_injective K (congrArg Subtype.val h),
      fun O ↦ (exists_valuationSubringAtPrime_eq O.2.1 O.2.2).imp fun _ hv ↦ Subtype.ext hv⟩

@[simp]
theorem valuationSubringAtPrimeEquiv_apply :
    (valuationSubringAtPrimeEquiv R K v : ValuationSubring K) = v.valuationSubringAtPrime K :=
  rfl

end IsDedekindDomain.HeightOneSpectrum
