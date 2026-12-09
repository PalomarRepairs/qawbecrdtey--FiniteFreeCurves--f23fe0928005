module

public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import ToMathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import ToMathlib.RingTheory.Valuation.Discrete.Basic

@[expose] public section

/-!
# The adic valuation of a localization is the adic valuation

Destined for `Mathlib/RingTheory/Valuation/Discrete/IsDiscreteValuationRing.lean`, after
`IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring`. It cannot go in
`Mathlib/RingTheory/DedekindDomain/AdicValuation/Valuation.lean` beside
`valuationSubringAtPrime`, because `IsDiscreteValuationRing.maximalIdeal` is defined in the
destination, which imports that file. The merge costs nothing once the two lemmas this file
imports are merged into
`Mathlib/RingTheory/Valuation/Discrete/Basic.lean` and
`Mathlib/RingTheory/DedekindDomain/AdicValuation/Valuation.lean`, both of which the destination
imports.

Let `R` be a Dedekind domain with fraction field `K` and `v` a height-one prime. The
localization `R_v` sits inside `K` as `v.valuationSubringAtPrime K`, and it is a discrete
valuation ring, so it carries an adic valuation of its own. This file says that valuation is the
`v`-adic valuation of `R`:

* `IsDiscreteValuationRing.valuationSubring_valuation_maximalIdeal`: a discrete valuation subring
  of `K` is the valuation subring of its own adic valuation;
* `IsDedekindDomain.HeightOneSpectrum.valuation_maximalIdeal_valuationSubringAtPrime`: hence the
  two valuations have the same valuation subring, and being surjective they are equal.

This is the statement that *localization does not change a multiplicity*, in the form a theory of
divisors needs it: the order of vanishing measured in the local ring at a point of a curve is the
exponent of that point in the divisor of the function, computed in any affine chart containing
it.
-/

open WithZero IsDedekindDomain

variable {K : Type*} [Field K]

/-- A discrete valuation subring of `K` is the valuation subring of its own adic valuation. -/
theorem IsDiscreteValuationRing.valuationSubring_valuation_maximalIdeal (O : ValuationSubring K)
    [IsDiscreteValuationRing ↥O] :
    ((IsDiscreteValuationRing.maximalIdeal ↥O).valuation K).valuationSubring = O := by
  refine ValuationSubring.toSubring_injective ?_
  rw [← IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring (A := ↥O) (K := K)]
  ext x
  simp [Subring.mem_map]

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)

/-- The adic valuation of the localization of a Dedekind domain at a height-one prime is the
adic valuation of that prime. -/
theorem valuation_maximalIdeal_valuationSubringAtPrime :
    (IsDiscreteValuationRing.maximalIdeal ↥(v.valuationSubringAtPrime K)).valuation K
      = v.valuation K :=
  Valuation.eq_of_valuationSubring_eq (valuation_surjective K _) (valuation_surjective K v) <| by
    rw [IsDiscreteValuationRing.valuationSubring_valuation_maximalIdeal,
      valuationSubringAtPrime_eq_valuationSubring]

end IsDedekindDomain.HeightOneSpectrum
