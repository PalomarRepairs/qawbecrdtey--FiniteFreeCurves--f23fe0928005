module

public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Pairwise distinct roots, read as multiplicities

Destined for `Mathlib/Algebra/Polynomial/Roots.lean`, the home of `Polynomial.count_roots`; the
merge costs no new import.

Mathlib states the multiset of roots (`Polynomial.roots`) and the multiplicity of one root
(`Polynomial.rootMultiplicity`), and `Polynomial.count_roots` identifies the multiplicity with
the multiplicity in the multiset — but nothing connects `Multiset.Nodup` of the roots with the
multiplicities, although "the roots are pairwise distinct" and "every multiplicity is at most
one" are the same statement and consumers keep needing to pass between them. In
`FiniteFreeCurves/` the three-line unfolding below had been written out in ten files before it
was extracted here; they now go through it, most of them through the two `SimpleRooted`
wrappers `SimpleRooted.rootMultiplicity_le_one` and `simpleRooted_of_rootMultiplicity_le_one`
in `FiniteFreeCurves/Polynomial/RealRooted.lean`.
-/

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] {p : R[X]}

/-- The roots of a polynomial are pairwise distinct exactly when every multiplicity is at most
one. -/
theorem nodup_roots_iff_rootMultiplicity_le_one :
    p.roots.Nodup ↔ ∀ x, p.rootMultiplicity x ≤ 1 := by
  classical
  simp only [Multiset.nodup_iff_count_le_one, count_roots]

/-- A root of multiplicity more than one makes the multiset of roots repeat. -/
theorem not_nodup_roots_of_one_lt_rootMultiplicity {x : R} (h : 1 < p.rootMultiplicity x) :
    ¬ p.roots.Nodup := fun hnd ↦
  absurd (nodup_roots_iff_rootMultiplicity_le_one.1 hnd x) (by lia)

end Polynomial
