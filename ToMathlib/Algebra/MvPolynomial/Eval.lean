module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

/-!
# Evaluating a multivariate polynomial substituted into univariate ones

Destined for `Mathlib/Algebra/MvPolynomial/Eval.lean` (with the univariate `Polynomial`
import that `MvPolynomial.aeval` into `R[X]` needs, which is the only cost of the merge; the
alternative home is `Mathlib/Algebra/Polynomial/AlgebraMap.lean`).

`MvPolynomial.eval_aeval`: substituting univariate polynomials `f i` into a multivariate `P`
and then evaluating at `x` is the same as evaluating `P` at the values `(f i).eval x`. It is the
compatibility that makes "a coefficient of a ternary form, dehomogenised, is a univariate
polynomial" usable: the univariate polynomial `aeval ![X, 1] P` is the one whose values are the
values of `P`.
-/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- Evaluating at `x` the univariate polynomial obtained by substituting `f i` for the variable
`i` in `P` gives the value of `P` at the points `(f i).eval x`. -/
theorem eval_aeval (f : σ → Polynomial R) (P : MvPolynomial σ R) (x : R) :
    Polynomial.eval x (aeval f P) = eval (fun i ↦ Polynomial.eval x (f i)) P := by
  have : (Polynomial.aeval x).comp (aeval f) = aeval fun i ↦ Polynomial.eval x (f i) := by
    rw [comp_aeval]
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have h := congrArg (fun φ : MvPolynomial σ R →ₐ[R] R ↦ φ P) this
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, aeval_eq_eval] using h

end MvPolynomial
