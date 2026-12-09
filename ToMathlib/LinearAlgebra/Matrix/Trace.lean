module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

/-!
# The trace of `Mᵀ * M` and its invariance under orthogonal conjugation

Destined for `Mathlib/LinearAlgebra/Matrix/Trace.lean`:

* `Matrix.trace_transpose_mul_self`: `trace (Mᵀ * M) = ∑ i j, M i j ^ 2`, the squared Frobenius
  norm of `M` written without any norm;
* `Matrix.IsSymm.trace_mul_self`: for a symmetric `M` it is `trace (M²)`;
* `Matrix.trace_transpose_mul_self_conj`: it is invariant under conjugation `Uᵀ * M * U` by a
  matrix with `Uᵀ * U = 1`;
* `Matrix.sum_sq_apply_conj`: the same invariance written on the entry sums;
* `Matrix.trace_conjTranspose_mul_self`, `Matrix.IsHermitian.trace_mul_self`,
  `Matrix.trace_conjTranspose_mul_self_conj` and `Matrix.sum_star_mul_apply_conj`: the same four
  statements over a ring with an involution, with `star Mᵢⱼ * Mᵢⱼ` in place of `Mᵢⱼ ^ 2` and the
  conjugate transpose in place of the transpose. Over `ℝ`, where the involution is trivial, they
  are the four above; over `ℂ` they are the Frobenius identities the *Hermitian* pencil of
  Theorem 1.1 is computed with (`FiniteFreeCurves/Curve/Pencil.lean`). The transpose forms are
  kept because they hold over a bare commutative ring, which carries no `Star` instance.

The conjugation-invariance statements need `U * Uᵀ = 1`, obtained from `mul_eq_one_comm`, whose
`IsStablyFiniteRing` instance for a commutative ring is in
`Mathlib/LinearAlgebra/Matrix/SemiringInverse.lean`, and `Matrix.IsSymm.trace_mul_self` needs
`Matrix.IsSymm` from `Mathlib/LinearAlgebra/Matrix/Symmetric.lean`; merging them into
`Trace.lean` costs those two imports, and neither of those two files imports `Trace.lean`, so
there is no cycle (and merging in either of them instead would cost `Trace.lean`).
The star half costs one import more, `Mathlib/LinearAlgebra/Matrix/Hermitian.lean`, which
neither `Trace.lean` nor `SemiringInverse.lean` nor `Symmetric.lean` reaches transitively and
which does not reach `Trace.lean` either, so it adds no cycle. (The conjugate transpose itself
is already reached, through `Hadamard.lean`.) `Matrix.trace_transpose_mul_self` only needs the
definition of the trace.
-/

namespace Matrix

section Semiring

variable {R : Type*} [Semiring R] {m n : Type*} [Fintype m] [Fintype n]

/-- `trace (Mᵀ * M)` is the sum of the squares of the entries of `M`. -/
theorem trace_transpose_mul_self (M : Matrix m n R) : (Mᵀ * M).trace = ∑ i, ∑ j, M i j ^ 2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

/-- For a symmetric `M`, the sum of the squares of the entries is `trace (M²)`. -/
theorem IsSymm.trace_mul_self {M : Matrix n n R} (hM : M.IsSymm) :
    (M * M).trace = ∑ i, ∑ j, M i j ^ 2 := by
  rw [← trace_transpose_mul_self, hM.eq]

end Semiring

section CommRing

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- `trace (Mᵀ * M)` is invariant under conjugation by a matrix with `Uᵀ * U = 1`. -/
theorem trace_transpose_mul_self_conj {U : Matrix n n R} (hU : Uᵀ * U = 1) (B : Matrix n n R) :
    ((Uᵀ * B * U)ᵀ * (Uᵀ * B * U)).trace = (Bᵀ * B).trace := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  rw [transpose_mul, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᵀ, hU', one_mul, ← Matrix.mul_assoc Bᵀ B U, ← Matrix.mul_assoc Uᵀ,
    trace_mul_cycle, ← Matrix.mul_assoc, hU', one_mul]

/-- The sum of the squares of the entries is invariant under conjugation by a matrix with
`Uᵀ * U = 1`. -/
theorem sum_sq_apply_conj {U : Matrix n n R} (hU : Uᵀ * U = 1) (B : Matrix n n R) :
    ∑ i, ∑ j, (Uᵀ * B * U) i j ^ 2 = ∑ i, ∑ j, B i j ^ 2 := by
  rw [← trace_transpose_mul_self, ← trace_transpose_mul_self, trace_transpose_mul_self_conj hU]

end CommRing

section StarRing

variable {R : Type*} [CommRing R] [StarRing R] {m n : Type*} [Fintype m] [Fintype n]

/-- `trace (Mᴴ * M)` is the sum of the squared moduli `star Mᵢⱼ * Mᵢⱼ` of the entries of `M`. -/
theorem trace_conjTranspose_mul_self (M : Matrix m n R) :
    (Mᴴ * M).trace = ∑ i, ∑ j, star (M i j) * M i j := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  exact Finset.sum_comm

/-- For a Hermitian `M`, the sum of the squared moduli of the entries is `trace (M²)`. -/
theorem IsHermitian.trace_mul_self {M : Matrix n n R} (hM : M.IsHermitian) :
    (M * M).trace = ∑ i, ∑ j, star (M i j) * M i j := by
  rw [← trace_conjTranspose_mul_self, hM.eq]

variable [DecidableEq n]

/-- `trace (Mᴴ * M)` is invariant under conjugation by a matrix with `Uᴴ * U = 1`. -/
theorem trace_conjTranspose_mul_self_conj {U : Matrix n n R} (hU : Uᴴ * U = 1)
    (B : Matrix n n R) :
    ((Uᴴ * B * U)ᴴ * (Uᴴ * B * U)).trace = (Bᴴ * B).trace := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ, hU', one_mul, ← Matrix.mul_assoc Bᴴ B U, ← Matrix.mul_assoc Uᴴ,
    trace_mul_cycle, ← Matrix.mul_assoc, hU', one_mul]

/-- The sum of the squared moduli of the entries is invariant under conjugation by a matrix
with `Uᴴ * U = 1`. -/
theorem sum_star_mul_apply_conj {U : Matrix n n R} (hU : Uᴴ * U = 1) (B : Matrix n n R) :
    ∑ i, ∑ j, star ((Uᴴ * B * U) i j) * (Uᴴ * B * U) i j
      = ∑ i, ∑ j, star (B i j) * B i j := by
  rw [← trace_conjTranspose_mul_self, ← trace_conjTranspose_mul_self,
    trace_conjTranspose_mul_self_conj hU]

end StarRing

end Matrix
