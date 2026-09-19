module

public import Mathlib.RingTheory.Localization.Module

@[expose] public section

/-!
# Lattices in a vector space over the fraction field are localized modules

Destined for `Mathlib/RingTheory/Localization/Module.lean`, next to
`span_eq_top_of_isLocalizedModule`, of which this lemma is the converse. The merge costs
nothing. (Its consequence for ranks, `Submodule.finrank_eq_finrank_of_span_eq_top`, is in
`ToMathlib/LinearAlgebra/Dimension/Localization.lean`, because
`Mathlib/LinearAlgebra/Dimension/Localization.lean` imports this file through
`RingTheory/Localization/BaseChange.lean`.)

* `Submodule.isLocalizedModule_subtype`: an `R`-submodule `N` of an `S`-vector space `M`,
  `S = Frac R`, that spans `M` over `S` is a lattice in the sense that `M` is the localization
  of `N` at `R⁰`.
-/

open Module
open scoped nonZeroDivisors

namespace Submodule

variable {R S M : Type*} [CommRing R] [Field S] [AddCommGroup M]
variable [Algebra R S] [Module R M] [Module S M] [IsScalarTower R S M]

/-- An `R`-submodule of an `S`-vector space that spans it over `S = Frac R` is a localized
module: `M` is the localization of `N` at `R⁰`. -/
theorem isLocalizedModule_subtype [IsDomain R] [IsFractionRing R S] {N : Submodule R M}
    (hN : span S (N : Set M) = ⊤) : IsLocalizedModule R⁰ N.subtype where
  map_units := (isLocalizedModule_id R⁰ M S).map_units
  surj y := by
    have hy : y ∈ span S (N : Set M) := hN ▸ mem_top
    obtain ⟨n, c, g, rfl⟩ := mem_span_set'.1 hy
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples R⁰ Finset.univ c
    refine ⟨⟨⟨∑ i, (d : R) • c i • (g i : M), sum_mem fun i _ ↦ ?_⟩, d⟩, ?_⟩
    · obtain ⟨r, hr⟩ := hd i (Finset.mem_univ i)
      rw [← smul_assoc, ← hr, algebraMap_smul]
      exact N.smul_mem r (g i).2
    · simp only [Submonoid.smul_def, subtype_apply, Finset.smul_sum]
  exists_of_eq h := ⟨1, congr_arg _ (Subtype.val_injective h)⟩

end Submodule
