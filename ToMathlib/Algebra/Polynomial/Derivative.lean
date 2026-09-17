module

public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-!
# Iterated derivatives

Destined for `Mathlib/Algebra/Polynomial/Derivative.lean`, next to
`Polynomial.iterate_derivative_mul_X`.

`derivative_iterate_derivative` is the `derivative` instance of `Function.Commute.self_iterate`;
it exists as a named lemma because a `rw` needs the equation in exactly this shape, and because
the alternative pair of rewrites says nothing about why the step is true. It was written out
twice, in `FiniteFree.derivative_conv_left` and in `FiniteFree.derivative_frozen`, whose two
files cannot share a lemma because one imports the other.
`iterate_derivative_X_mul_succ` was written inside `FiniteFreeCurves/Convolution/Derivative.lean`.
Both were moved here in `records/20260917_053415`.
-/

namespace Polynomial

/-- `∂` commutes with its own iterates. This is the `derivative` instance of Mathlib's
`Function.Commute.self_iterate`, in the form a `rw` wants it: it is what makes a
constant-coefficient differential operator commute with `∂`. -/
theorem derivative_iterate_derivative {R : Type*} [Semiring R] (k : ℕ) (p : R[X]) :
    (derivative^[k] p).derivative = derivative^[k] p.derivative :=
  Function.Commute.self_iterate _ k p

/-- Leibniz's rule for `X * p`: `∂ᵏ⁺¹(X p) = X ∂ᵏ⁺¹p + (k + 1) ∂ᵏp`. Mathlib's
`Polynomial.iterate_derivative_mul_X` with the factors commuted and the index shifted, so that
no truncated subtraction appears. -/
theorem iterate_derivative_X_mul_succ {R : Type*} [CommSemiring R] (p : R[X]) (k : ℕ) :
    derivative^[k + 1] (X * p) = X * derivative^[k + 1] p + (k + 1) • derivative^[k] p := by
  rw [mul_comm X p, iterate_derivative_mul_X, mul_comm _ X, Nat.add_sub_cancel]

end Polynomial
