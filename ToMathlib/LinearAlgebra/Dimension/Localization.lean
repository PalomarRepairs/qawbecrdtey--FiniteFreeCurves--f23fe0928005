module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import ToMathlib.RingTheory.Localization.Module

@[expose] public section

/-!
# The rank of a lattice

Destined for `Mathlib/LinearAlgebra/Dimension/Localization.lean`, next to
`IsLocalizedModule.finrank_eq`. The merge costs the lemma
`Submodule.isLocalizedModule_subtype` of `ToMathlib/RingTheory/Localization/Module.lean`,
whose Mathlib home that file already imports.

* `Submodule.finrank_eq_finrank_of_span_eq_top`: the `R`-rank of an `R`-submodule of an
  `S`-vector space `M`, `S = Frac R`, that spans `M` over `S` is the `S`-dimension of `M`.
-/

open Module
open scoped nonZeroDivisors

namespace Submodule

variable {R S M : Type*} [CommRing R] [Field S] [AddCommGroup M]
variable [Algebra R S] [Module R M] [Module S M] [IsScalarTower R S M]

/-- The `R`-rank of a lattice in an `S`-vector space, `S = Frac R`, is the `S`-dimension. -/
theorem finrank_eq_finrank_of_span_eq_top [IsDomain R] [IsFractionRing R S] {N : Submodule R M}
    (hN : span S (N : Set M) = ⊤) : finrank R N = finrank S M := by
  have := isLocalizedModule_subtype hN
  rw [← IsLocalizedModule.finrank_eq R⁰ N.subtype le_rfl, finrank, finrank,
    IsLocalization.rank_eq S R⁰ le_rfl]

end Submodule
