module

public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Three identities for three coordinates summing to zero

All three are destined for `Mathlib/Algebra/BigOperators/Fin.lean`, the home of
`Fin.sum_univ_three`, which is the only lemma any of the proofs uses besides `ring`; the merge
would cost that file the import of `Mathlib/Tactic/Ring.lean`, which does not reach it, so the
direction is acyclic.

That cost is real, and the path deserves a word, since none of the three is *about* big
operators. They are stated as identities between sums over `Fin 3` because that is the only form
in which Mathlib can express them: the second is the vanishing of a Gram determinant, but Mathlib
has no Gram matrix to take the determinant of, and writing it as
`(Matrix.of fun i j ↦ ∑ k, v i k * v j k).det = 0` would only move the expansion, through
`Matrix.det_fin_three`, to every use site. No Mathlib file has both `Fin.sum_univ_three` and
`ring` in scope, so *every* destination costs the tactic import; this one at least is where the
lemma the proofs use lives.

A vector `ρ : Fin 3 → R` with `∑ᵢ ρᵢ = 0` lies in a plane, and the three lemmas below are what a
plane makes true.

`Fin.two_mul_sum_sq_quadratic_of_sum_eq_zero` evaluates the sum of the squares of a quadratic
`p ρᵢ² + q ρᵢ + r` in terms of the power sums `∑ ρᵢ²` and `∑ ρᵢ³` alone: the fourth power sum is
not independent, because Newton's identities give `p₂ = -2e₂` and `p₄ = 2e₂²` once `e₁ = 0`, so
`2 ∑ᵢ ρᵢ⁴ = (∑ᵢ ρᵢ²)²` — the case `q = r = 0`.

`Fin.gram_eq_of_sum_eq_zero` says that the Gram determinant of three such vectors vanishes,
written out; over an ordered field that is the statement that three vectors of a plane are
linearly dependent, but the expansion is a polynomial identity and so holds over any commutative
ring.

`Fin.cube_sub_six_sq_of_sum_eq_zero` is the discriminant of the depressed cubic with roots `ρ`:
with `e₁ = 0` Newton's identities give `e₂ = -p₂/2` and `e₃ = p₃/3`, so
`-4e₂³ - 27e₃² = (p₂³ - 6p₃²)/2`, and the discriminant is the squared Vandermonde. Over an
ordered field it says `6(∑ρᵢ³)² < (∑ρᵢ²)³` exactly when the three coordinates are distinct.

All three are used in `FiniteFreeCurves/Outlook/Stability.lean`, for the degree-three case of
the paper's stability conjecture: there the plane is the space of centered root vectors of `ℝ³`,
the quadratic is the component of a squared root vector orthogonal to `1` and to the vector
itself, the Gram identity replaces the paper's decomposition of the centered space into the
radial line and its orthogonal complement, and the discriminant is what makes the denominator of
the paper's equation (102) positive when the output roots are distinct.
-/

open Finset

namespace Fin

/-- For `ρ : Fin 3 → R` with vanishing coordinate sum, the sum of the squares of a quadratic in
`ρ` depends only on `∑ᵢ ρᵢ²` and `∑ᵢ ρᵢ³`. Taking `q = r = 0` gives Newton's identity
`2 ∑ᵢ ρᵢ⁴ = (∑ᵢ ρᵢ²)²` for `e₁ = 0`. -/
theorem two_mul_sum_sq_quadratic_of_sum_eq_zero {R : Type*} [CommRing R] {ρ : Fin 3 → R}
    (h : ∑ i, ρ i = 0) (p q r : R) :
    2 * ∑ i, (p * ρ i ^ 2 + q * ρ i + r) ^ 2 =
      p ^ 2 * (∑ i, ρ i ^ 2) ^ 2 + 4 * p * q * (∑ i, ρ i ^ 3) +
        (2 * q ^ 2 + 4 * p * r) * (∑ i, ρ i ^ 2) + 6 * r ^ 2 := by
  simp only [Fin.sum_univ_three] at h ⊢
  rw [show ρ 2 = -(ρ 0 + ρ 1) from eq_neg_of_add_eq_zero_left (by rw [← h]; ring)]
  ring

/-- Three vectors of `Fin 3 → R` with vanishing coordinate sum lie in a plane, so their Gram
determinant vanishes. This is that determinant expanded, hence an identity over any commutative
ring. -/
theorem gram_eq_of_sum_eq_zero {R : Type*} [CommRing R] {x y z : Fin 3 → R}
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) (hz : ∑ i, z i = 0) :
    (∑ i, x i ^ 2) * (∑ i, y i ^ 2) * (∑ i, z i ^ 2) +
        2 * ((∑ i, x i * y i) * (∑ i, y i * z i) * (∑ i, z i * x i)) =
      (∑ i, x i ^ 2) * (∑ i, y i * z i) ^ 2 + (∑ i, y i ^ 2) * (∑ i, z i * x i) ^ 2 +
        (∑ i, z i ^ 2) * (∑ i, x i * y i) ^ 2 := by
  simp only [Fin.sum_univ_three] at hx hy hz ⊢
  rw [show x 2 = -(x 0 + x 1) from eq_neg_of_add_eq_zero_left (by rw [← hx]; ring),
    show y 2 = -(y 0 + y 1) from eq_neg_of_add_eq_zero_left (by rw [← hy]; ring),
    show z 2 = -(z 0 + z 1) from eq_neg_of_add_eq_zero_left (by rw [← hz]; ring)]
  ring

/-- For `ρ : Fin 3 → R` with vanishing coordinate sum, `(∑ᵢ ρᵢ²)³ - 6 (∑ᵢ ρᵢ³)²` is twice the
squared Vandermonde of `ρ`. It is the discriminant of the depressed cubic with roots `ρ`, so
over an ordered field it is positive exactly when the three coordinates are distinct. -/
theorem cube_sub_six_sq_of_sum_eq_zero {R : Type*} [CommRing R] {ρ : Fin 3 → R}
    (h : ∑ i, ρ i = 0) :
    (∑ i, ρ i ^ 2) ^ 3 - 6 * (∑ i, ρ i ^ 3) ^ 2 =
      2 * ((ρ 0 - ρ 1) * (ρ 0 - ρ 2) * (ρ 1 - ρ 2)) ^ 2 := by
  simp only [Fin.sum_univ_three] at h ⊢
  rw [show ρ 2 = -(ρ 0 + ρ 1) from eq_neg_of_add_eq_zero_left (by rw [← h]; ring)]
  ring

end Fin
