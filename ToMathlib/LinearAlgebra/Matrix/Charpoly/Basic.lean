module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

/-!
# The characteristic polynomial of a pencil `A + t • B` as a polynomial in `t`

Destined for `Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean`, next to `Matrix.charpoly_map`,
of which it is a direct consequence: the characteristic polynomial of `A + t • B` is the
specialisation at `t` of the characteristic polynomial of the matrix `A + X • B` over `R[X]`.
This is what makes the coefficients of `(A + t • B).charpoly` polynomial functions of `t`
(used for the smoothness of the eigenvalues of a symmetric pencil). The merge costs nothing:
the file already imports everything the proof uses.
-/

open Polynomial

namespace Matrix

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The characteristic polynomial of `A + t • B` is the specialisation at `t` of the
characteristic polynomial of `A + X • B` over `R[X]`. -/
theorem charpoly_add_smul_eq_map (A B : Matrix n n R) (t : R) :
    (A + t • B).charpoly =
      ((A.map C + (X : R[X]) • B.map C).charpoly).map (evalRingHom t) := by
  rw [← charpoly_map]
  congr 1
  ext i j
  simp only [map_apply, add_apply, smul_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_C,
    eval_mul, eval_X]

end Matrix
