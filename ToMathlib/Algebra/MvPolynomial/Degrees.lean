module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

/-!
# The degree of a multivariate polynomial evaluated at linear univariate ones

Destined for `Mathlib/Algebra/MvPolynomial/Degrees.lean`, which sees `MvPolynomial.aeval`
(through `Mathlib/Algebra/MvPolynomial/Rename.lean`) but not the univariate `Polynomial`: the
merge costs the imports of `Mathlib/Algebra/Polynomial/AlgebraMap.lean` (the `Algebra R R[X]`
instance that `aeval f P` with `f : σ → R[X]` needs) and of
`Mathlib/Algebra/Polynomial/BigOperators.lean` (the degree of a product). If those are judged
too heavy for `Degrees.lean`, the lemma goes to `Mathlib/Algebra/Polynomial/AlgebraMap.lean`
instead, like the lemma of `ToMathlib/Algebra/MvPolynomial/Eval.lean`.

`MvPolynomial.natDegree_aeval_le`: substituting polynomials of degree at most one for the
variables of `P` gives a univariate polynomial of degree at most `P.totalDegree`. This is what
makes the dehomogenisation of a ternary form degree-preserving: the coefficient of `xᵐ` in
`h(x, y, t)` is homogeneous of degree `n - m` in `(y, t)`, so setting `t = 1` leaves a
polynomial of degree at most `n - m` in `y`.
-/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- Substituting univariate polynomials of degree at most one for the variables of `P` gives a
polynomial of degree at most `P.totalDegree`. -/
theorem natDegree_aeval_le {f : σ → Polynomial R} (hf : ∀ i, (f i).natDegree ≤ 1)
    (P : MvPolynomial σ R) : (aeval f P).natDegree ≤ P.totalDegree := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hle : ∀ i ∈ d.support, (f i ^ d i).natDegree ≤ d i := fun i _ ↦
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d i) (hf i))
  refine (Finset.sum_le_sum hle).trans ?_
  simpa [Finsupp.sum] using le_totalDegree hd

end MvPolynomial
