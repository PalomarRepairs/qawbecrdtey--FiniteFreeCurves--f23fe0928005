module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
* `Matrix.sum_sq_apply_conj`: the same invariance written on the entry sums.

The last two need `U * Uᵀ = 1`, obtained from `Matrix.mul_eq_one_comm`, which lives in
`Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean`, and the second needs `Matrix.IsSymm`
from `Mathlib/LinearAlgebra/Matrix/Symmetric.lean`; merging them in either of those files
instead of in `Trace.lean` costs nothing. The first only needs the definition of the trace.
-/

namespace Matrix

section Semiring

variable {R : Type*} [Semiring R] {m n : Type*} [Fintype m] [Fintype n]

/-- `trace (Mᵀ * M)` is the sum of the squares of the entries of `M`. -/
theorem trace_transpose_mul_self (M : Matrix m n R) : (Mᵀ * M).trace = ∑ i, ∑ j, M i j ^ 2 := by
  simp only [trace, diag_apply, mul_apply, transpose_apply, sq]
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

end Matrix
