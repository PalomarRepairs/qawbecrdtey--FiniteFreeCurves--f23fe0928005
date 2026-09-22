module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-!
# Iterated derivatives, and the derivative of `X ^ n + C a` in an algebra

Destined for `Mathlib/Algebra/Polynomial/Derivative.lean`, next to
`Polynomial.iterate_derivative_mul_X`. The merge costs one import,
`Mathlib/Algebra/Polynomial/AlgebraMap.lean`, for `aeval` in
`aeval_derivative_X_pow_add_C`; neither of the two files reaches the other, so either
direction is acyclic and the derivative file is the lower layer.

`derivative_iterate_derivative` is the `derivative` instance of `Function.Commute.self_iterate`;
it exists as a named lemma because a `rw` needs the equation in exactly this shape, and because
the alternative pair of rewrites says nothing about why the step is true. It was written out
twice, in `FiniteFree.derivative_conv_left` and in `FiniteFree.derivative_frozen`, whose two
files cannot share a lemma because one imports the other.
`iterate_derivative_X_mul_succ` was written inside `FiniteFreeCurves/Convolution/Derivative.lean`.
Both were moved here in `records/20260917_053415`.

`aeval_derivative_X_pow_add_C` and its `a = 1` case are the derivative of the polynomial that
adjoins a root of unity or of `-1`, evaluated at that root. The eight-lemma rewrite chain they
replace had been written out twice, in `Polynomial.differentIdeal_real_complex_eq_top` and in
`HeltonVinnikov.differentIdeal_complexNormalization_eq_top`, which prove the same unramifiedness
for `ℂ[x] | ℝ[x]` and for `B[i] | B`.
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

/-- The derivative of `X ^ n + C a`, evaluated in an algebra. -/
theorem aeval_derivative_X_pow_add_C {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (n : ℕ) (a : R) (x : S) :
    aeval x (derivative (X ^ n + C a : R[X])) = n * x ^ (n - 1) := by
  rw [derivative_add, derivative_C, add_zero, derivative_X_pow, map_mul, aeval_C, map_pow,
    aeval_X, map_natCast]

/-- The derivative of `X ^ n + 1`, evaluated in an algebra. -/
theorem aeval_derivative_X_pow_add_one {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (n : ℕ) (x : S) :
    aeval x (derivative (X ^ n + 1 : R[X])) = n * x ^ (n - 1) := by
  rw [← C_1, aeval_derivative_X_pow_add_C]

end Polynomial
