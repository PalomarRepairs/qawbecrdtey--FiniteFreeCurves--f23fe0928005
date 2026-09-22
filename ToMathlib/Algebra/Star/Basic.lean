module

public import Mathlib.Algebra.Star.Basic

@[expose] public section

/-!
# The conjugation endomorphism is its own inverse, as a composition

Destined for `Mathlib/Algebra/Star/Basic.lean`, which defines `starRingEnd` and proves its
pointwise involutivity `starRingEnd_self_apply`; the merge would cost no new import.

Mathlib has the pointwise form only. The composition is what `Polynomial.map_map` and, more
generally, every functorial construction along a ring homomorphism produce: `map f ∘ map g` is
`map (f.comp g)`, so collapsing a double conjugation of the coefficients needs the two maps
composed, not applied, and inside a `rw` chain a full `simp` is not wanted.

Not `@[simp]`, for the reason Mathlib gives at `starRingEnd_self_apply`: `simp` already proves
it, by `ext` through `RingHom.ext_iff` and then `star_star`.
-/

variable {R : Type*} [CommSemiring R] [StarRing R]

/-- The composition form of `starRingEnd_self_apply`. -/
theorem starRingEnd_comp_starRingEnd :
    (starRingEnd R).comp (starRingEnd R) = RingHom.id R :=
  RingHom.ext starRingEnd_self_apply
