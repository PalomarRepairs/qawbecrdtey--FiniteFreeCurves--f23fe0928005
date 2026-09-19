module

public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section

/-!
# Descending a splitting along a change of coefficients

Destined for `Mathlib/Algebra/Polynomial/Splits.lean`, next to
`Polynomial.Splits.roots_map_of_injective`, which is what the proof uses. No new import is
needed.

Mathlib has `Polynomial.Splits.map`, which pushes a splitting forward along any ring
homomorphism. `Polynomial.splits_of_splits_map` pulls one back along an injective ring
homomorphism: a polynomial splits as soon as its image splits and every root of the image lies
in the image of the coefficients.
-/

namespace Polynomial

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

/-- A polynomial splits as soon as it splits after an injective change of coefficients and every
root of the image comes from the source. -/
theorem splits_of_splits_map {φ : R →+* S} (hφ : Function.Injective φ) {f : R[X]}
    (hsplit : (f.map φ).Splits) (hmem : ∀ y ∈ (f.map φ).roots, y ∈ Set.range φ) : f.Splits := by
  refine splits_iff_exists_multiset.2 ⟨(f.map φ).roots.map (Function.invFun φ),
    map_injective _ hφ ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, ← leadingCoeff_map_of_injective hφ,
    Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine hsplit.eq_prod_roots.trans (congrArg _ (congrArg _ (Multiset.map_congr rfl fun y hy ↦ ?_)))
  rw [Function.comp_apply, Function.comp_apply, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Function.invFun_eq (hmem y hy)]

end Polynomial
