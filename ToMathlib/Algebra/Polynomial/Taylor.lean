module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

/-!
# Taylor shifts and derivatives

Destined for `Mathlib/Algebra/Polynomial/Taylor.lean`, which already imports everything these
two proofs use.

That `taylor s` commutes with `∂` is what makes the finite free convolution translation
covariant; both lemmas were written inside `FiniteFreeCurves/Convolution/Covariance.lean` and
moved here in `records/20260917_053415`. The third `taylor` lemma of that group,
`Polynomial.rootMultiplicity_taylor`, is in `ToMathlib/Algebra/Polynomial/RingDivision.lean`
instead, because its proof needs `rootMultiplicity`.
-/

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- `taylor s` commutes with `derivative`. -/
theorem derivative_taylor (s : R) (p : R[X]) :
    (p.taylor s).derivative = p.derivative.taylor s := by
  rw [taylor_apply, taylor_apply, derivative_comp, derivative_X_add_C, one_mul]

/-- `taylor s` commutes with iterated derivatives. -/
theorem iterate_derivative_taylor (s : R) (p : R[X]) (k : ℕ) :
    derivative^[k] (p.taylor s) = (derivative^[k] p).taylor s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, derivative_taylor,
      ← Function.iterate_succ_apply' derivative]

end Polynomial
