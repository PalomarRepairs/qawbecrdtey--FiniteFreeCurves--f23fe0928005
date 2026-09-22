module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import ToMathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# The squared Frobenius norm as a trace, and its unitary invariance

Destined for `Mathlib/Analysis/Matrix/Normed.lean`, the file that defines the Frobenius norm
(`Matrix.frobenius_norm_def : ‖A‖ = √(∑ i j, ‖A i j‖ ^ 2)`), of which these are the two
elementary properties an eigenvalue computation needs and which it does not have:

* `Matrix.sum_normSq_apply_eq_trace_conjTranspose_mul_self`: `∑ i j, ‖Mᵢⱼ‖² = tr (Mᴴ M)`, as an
  equation in the scalar field (the left-hand side is real and is coerced), and
  `Matrix.IsHermitian.sum_normSq_apply_eq_trace`: for a Hermitian `M` it is `tr (M²)`;
* `Matrix.sum_normSq_apply_conj`: `∑ i j, ‖Mᵢⱼ‖²` is unchanged by `M ↦ Uᴴ M U` for `Uᴴ U = 1`.

They are the `RCLike` shadows of the four algebraic statements of
`ToMathlib/LinearAlgebra/Matrix/Trace.lean`, with `star z * z` read as `‖z‖²`
(`RCLike.mul_conj`); stating them here rather than there is what keeps a norm out of the linear
algebra file. The merge costs one import,
`Mathlib/LinearAlgebra/Matrix/Hermitian.lean` (`Mathlib/Analysis/Matrix/Normed.lean` already
reaches `Trace.lean`, `SemiringInverse.lean` and `Analysis/RCLike/Basic.lean`); it does not
reach `Normed.lean`, so there is no cycle.
-/

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n]

/-- The squared Frobenius norm of `M` is `tr (Mᴴ M)`. -/
theorem sum_normSq_apply_eq_trace_conjTranspose_mul_self (M : Matrix m n 𝕜) :
    algebraMap ℝ 𝕜 (∑ i, ∑ j, ‖M i j‖ ^ 2) = (Mᴴ * M).trace := by
  rw [trace_conjTranspose_mul_self, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, RCLike.star_def, RCLike.mul_conj, map_pow]

/-- The squared Frobenius norm of a Hermitian matrix is `tr (M²)`. -/
theorem IsHermitian.sum_normSq_apply_eq_trace {M : Matrix n n 𝕜} (hM : Matrix.IsHermitian M) :
    algebraMap ℝ 𝕜 (∑ i, ∑ j, ‖M i j‖ ^ 2) = (M * M).trace := by
  rw [sum_normSq_apply_eq_trace_conjTranspose_mul_self, hM.eq]

variable [DecidableEq n]

/-- The squared Frobenius norm is invariant under conjugation by a matrix with `Uᴴ * U = 1`. -/
theorem sum_normSq_apply_conj {U : Matrix n n 𝕜} (hU : Uᴴ * U = 1) (B : Matrix n n 𝕜) :
    ∑ i, ∑ j, ‖(Uᴴ * B * U) i j‖ ^ 2 = ∑ i, ∑ j, ‖B i j‖ ^ 2 :=
  (algebraMap ℝ 𝕜).injective (by
    rw [sum_normSq_apply_eq_trace_conjTranspose_mul_self,
      sum_normSq_apply_eq_trace_conjTranspose_mul_self, trace_conjTranspose_mul_self_conj hU])

end Matrix
