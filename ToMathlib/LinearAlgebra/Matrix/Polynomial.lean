module

public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

/-!
# A matrix of linear polynomials is a pencil

Destined for `Mathlib/LinearAlgebra/Matrix/Polynomial.lean` ("Matrices of polynomials and
polynomials of matrices"), which has the degree and coefficient lemmas for `det (X • A + C B)`
but not the elementary structural fact in the other direction:

* `Matrix.exists_isSymm_map_C_add_X_smul`: a *symmetric* matrix over `R[X]` all of whose entries
  have degree at most one is `A.map C + X • B.map C` with `A`, `B` symmetric over `R`.

The proof is `Polynomial.eq_X_add_C_of_natDegree_le_one` applied entrywise, with `A` and `B` the
matrices of constant and linear coefficients, so it needs nothing of the index type — not even
`Fintype` — and holds over any commutative ring. The merge costs one import,
`Mathlib/LinearAlgebra/Matrix/Symmetric.lean`, which `Mathlib/LinearAlgebra/Matrix/Polynomial.lean`
does not currently have.
-/

open Polynomial

namespace Matrix

variable {R : Type*} [CommRing R] {n : Type*}

/-- A symmetric matrix over `R[X]` with linear entries is a symmetric pencil `A + X • B` with
`A`, `B` symmetric over `R`. -/
theorem exists_isSymm_map_C_add_X_smul {M : Matrix n n R[X]} (hM : M.IsSymm)
    (h : ∀ i j, (M i j).natDegree ≤ 1) :
    ∃ A B : Matrix n n R, A.IsSymm ∧ B.IsSymm ∧
      M = A.map C + (X : R[X]) • B.map C := by
  refine ⟨Matrix.of fun i j ↦ (M i j).coeff 0, Matrix.of fun i j ↦ (M i j).coeff 1, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, hM.apply]
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, hM.apply]
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one (h i j)]
    ring

end Matrix
