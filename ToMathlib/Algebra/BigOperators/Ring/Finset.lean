module

public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two expansions of a sum of squares

Destined for `Mathlib/Algebra/BigOperators/Ring/Finset.lean`, which has
`Finset.sum_add_distrib` and `Finset.mul_sum` but no tactic imports; the merge would add
`import Mathlib.Tactic.Ring` (there is no import in either direction between the two files, so
this creates no cycle), or else expand the two squares by hand with `add_sq` and `sub_sq`.

`∑ᵢ (fᵢ + gᵢ)² + ∑ᵢ (fᵢ - gᵢ)² = 2 ∑ᵢ fᵢ² + 2 ∑ᵢ gᵢ²` is the parallelogram law for the
Euclidean norm, stated for a coordinate sum rather than for a norm so that it needs no inner
product space — only a commutative ring. In `FiniteFreeCurves/` it is the *second difference*
`f(1) + f(-1) - 2f(0)` of the quadratic `t ↦ ∑ᵢ (fᵢ + t gᵢ)²`, which is how `Curve/Defect.lean`
extracts the `t²`-coefficient of paper eq. (31) without having to see either side as a
polynomial in `t`.

`∑ᵢ (fᵢ - gᵢ)² = ∑ᵢ fᵢ² - 2 ∑ᵢ fᵢ gᵢ + ∑ᵢ gᵢ²` is the same expansion for a single square; it is
what turns the two constraints cutting out the normalized root manifold of paper eq. (116) into
a statement about the displacement `r - h` (`Outlook/Convergence.lean`).
-/

open Finset

/-- The parallelogram law for a sum of squares: `∑ (f + g)² + ∑ (f - g)² = 2 ∑ f² + 2 ∑ g²`. -/
theorem Finset.sum_add_sq_add_sum_sub_sq {ι R : Type*} [CommRing R] (s : Finset ι)
    (f g : ι → R) :
    ∑ i ∈ s, (f i + g i) ^ 2 + ∑ i ∈ s, (f i - g i) ^ 2
      = 2 * ∑ i ∈ s, f i ^ 2 + 2 * ∑ i ∈ s, g i ^ 2 := by
  rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

/-- The expansion of a sum of squared differences:
`∑ (f - g)² = ∑ f² - 2 ∑ f g + ∑ g²`. -/
theorem Finset.sum_sub_sq {ι R : Type*} [CommRing R] (s : Finset ι) (f g : ι → R) :
    ∑ i ∈ s, (f i - g i) ^ 2 = ∑ i ∈ s, f i ^ 2 - 2 * ∑ i ∈ s, f i * g i + ∑ i ∈ s, g i ^ 2 := by
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring
