module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse

@[expose] public section

/-!
# Symmetry of a conjugated matrix

Destined for `Mathlib/LinearAlgebra/Matrix/Symmetric.lean`:

* `Matrix.IsSymm.mul_mul_transpose`: conjugating a symmetric matrix, `M ↦ U * M * Uᵀ`, keeps it
  symmetric. `U` need not be square;
* `Matrix.IsSymm.of_transpose_mul_mul`: conversely, if `Uᵀ * U = 1` then `Uᵀ * A * U` is
  symmetric only if `A` is, because that conjugation is undone by the conjugation by `Uᵀ`;
* `Matrix.isSymm_of_transpose_mul_mul_eq_diagonal`: the case of an orthogonal diagonalisation,
  where the symmetry of `A` is therefore not an extra hypothesis;
* `Matrix.IsHermitian.of_conjTranspose_mul_mul` and
  `Matrix.isHermitian_of_conjTranspose_mul_mul_eq_diagonal`: the same two converses for a
  unitary conjugation, which the *Hermitian* pencil of Theorem 1.1 needs
  (`FiniteFreeCurves/Curve/Pencil.lean`). The diagonalisation form asks that the diagonal be
  self-adjoint, which over `ℝ` is automatic and is why the symmetric form has no such
  hypothesis.

Mathlib's Hermitian analogue of the first is `Matrix.isHermitian_mul_mul_conjTranspose`, a
plain name taking the conjugator first. The names here are dot notation on `IsSymm` instead,
like the `IsSymm.add`, `IsSymm.submatrix` and `IsSymm.map` of the destination file, so that the
converses read the same way as the direct statement.

The first needs nothing that `Mathlib/LinearAlgebra/Matrix/Symmetric.lean` does not already
import. The other two use `mul_eq_one_comm` to turn `Uᵀ * U = 1` into `U * Uᵀ = 1`; the
`IsStablyFiniteRing` instance behind it is in
`Mathlib/LinearAlgebra/Matrix/SemiringInverse.lean`, which `Symmetric.lean` does not import and
which does not import `Symmetric.lean`, so merging costs that one import and creates no cycle.
The Hermitian pair costs a second, `Mathlib/LinearAlgebra/Matrix/Hermitian.lean`, which does not
reach `Symmetric.lean` either.
-/

namespace Matrix

variable {α m n : Type*}

/-- A symmetric matrix stays symmetric under the conjugation `M ↦ U * M * Uᵀ`. -/
theorem IsSymm.mul_mul_transpose [Fintype n] [NonUnitalCommSemiring α] {M : Matrix n n α}
    (h : M.IsSymm) (U : Matrix m n α) : (U * M * Uᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.eq, Matrix.mul_assoc]

variable [Fintype n] [DecidableEq n] [CommSemiring α] {U A : Matrix n n α}

/-- If `Uᵀ * U = 1`, a matrix whose conjugate `Uᵀ * A * U` is symmetric is itself symmetric. -/
theorem IsSymm.of_transpose_mul_mul (hU : Uᵀ * U = 1) (h : (Uᵀ * A * U).IsSymm) : A.IsSymm := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have key : U * (Uᵀ * A * U) * Uᵀ = A :=
    calc U * (Uᵀ * A * U) * Uᵀ = U * Uᵀ * A * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hU', Matrix.one_mul, Matrix.mul_one]
  rw [← key]
  exact h.mul_mul_transpose U

/-- A matrix that an orthogonal conjugation makes diagonal is symmetric. -/
theorem isSymm_of_transpose_mul_mul_eq_diagonal {d : n → α} (hU : Uᵀ * U = 1)
    (hdiag : Uᵀ * A * U = diagonal d) : A.IsSymm :=
  IsSymm.of_transpose_mul_mul hU (hdiag ▸ isSymm_diagonal d)

variable [StarRing α]

/-- If `Uᴴ * U = 1`, a matrix whose conjugate `Uᴴ * A * U` is Hermitian is itself Hermitian. -/
theorem IsHermitian.of_conjTranspose_mul_mul (hU : Uᴴ * U = 1) (h : (Uᴴ * A * U).IsHermitian) :
    A.IsHermitian := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have key : U * (Uᴴ * A * U) * Uᴴ = A :=
    calc U * (Uᴴ * A * U) * Uᴴ = U * Uᴴ * A * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hU', Matrix.one_mul, Matrix.mul_one]
  rw [← key]
  exact isHermitian_mul_mul_conjTranspose U h

/-- A matrix that a unitary conjugation makes diagonal with a self-adjoint diagonal is
Hermitian. -/
theorem isHermitian_of_conjTranspose_mul_mul_eq_diagonal {d : n → α} (hU : Uᴴ * U = 1)
    (hdiag : Uᴴ * A * U = diagonal d) (hd : ∀ i, IsSelfAdjoint (d i)) : A.IsHermitian :=
  IsHermitian.of_conjTranspose_mul_mul hU (hdiag ▸ isHermitian_diagonal_iff.2 hd)

end Matrix
