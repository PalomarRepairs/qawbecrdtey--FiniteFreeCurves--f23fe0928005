module

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Algebraic.LinearIndependent

@[expose] public section

/-!
# The powers of a transcendental element are linearly independent

Destined for `Mathlib/RingTheory/Algebraic/LinearIndependent.lean`, whose subject is exactly
this. The merge costs that file two imports: `Mathlib/Algebra/Polynomial/Basis.lean`, for the
basis of monomials, and `Mathlib/RingTheory/Algebraic/Basic.lean`, for
`transcendental_iff_injective` (it currently imports only `Mathlib/RingTheory/Algebraic/Defs.lean`).

Mathlib's `linearIndependent_pow` is about the powers below the degree of a minimal polynomial,
so it says nothing for a transcendental element, where that degree is `0`.
-/

open Module

/-- The powers of a transcendental element are linearly independent over the base: the
evaluation map is injective on polynomials, and the monomials are a basis. -/
theorem Transcendental.linearIndependent_pow {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {x : A} (hx : Transcendental R x) :
    LinearIndependent R fun n : ℕ ↦ x ^ n := by
  have hinj : Function.Injective (Polynomial.aeval x : Polynomial R → A) :=
    transcendental_iff_injective.1 hx
  have h := (Polynomial.basisMonomials R).linearIndependent.map'
    (Polynomial.aeval x : Polynomial R →ₐ[R] A).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  simpa [Function.comp_def, Polynomial.coe_basisMonomials] using h
