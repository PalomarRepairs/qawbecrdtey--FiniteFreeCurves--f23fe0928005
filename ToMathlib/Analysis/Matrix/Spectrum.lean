module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Traces of powers of a Hermitian matrix, and ordered orthogonal diagonalisation

Destined for `Mathlib/Analysis/Matrix/Spectrum.lean`, next to
`Matrix.IsHermitian.trace_eq_sum_eigenvalues` (the case `k = 1`):

* `Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow`: `trace (A ^ k) = ∑ i, μᵢ ^ k`, by the
  spectral theorem (`conjStarAlgAut` is an algebra automorphism);
* `Matrix.IsHermitian.trace_mul_self_eq_sum_sq_eigenvalues`: its case `k = 2` over `ℝ`, where
  the coercion `ℝ → 𝕜` disappears and the statement becomes usable by `rw`;
* `Matrix.IsSymm.exists_transpose_mul_eq_one_and_diagonal_monotone`: a real symmetric matrix
  indexed by `Fin n` is `U * diagonal γ * Uᵀ` with `Uᵀ * U = 1` and `γ` *monotone*. The
  spectral theorem gives some orthogonal `U`; sorting the eigenvalues with `Tuple.sort` and
  permuting the columns of `U` accordingly gives the ordered one.

The merge costs one import, `Mathlib/Data/Fin/Tuple/Sort.lean`, for the second lemma.
-/

open Matrix Unitary

namespace Matrix

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- The trace of `A ^ k` is the sum of the `k`-th powers of the eigenvalues of the Hermitian
matrix `A`. -/
theorem IsHermitian.trace_pow_eq_sum_eigenvalues_pow (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, (hA.eigenvalues i : 𝕜) ^ k := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, conjStarAlgAut_apply, trace_mul_cycle,
    UnitaryGroup.star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  simp

end RCLike

/-- For a real Hermitian matrix, `trace (A * A)` is the sum of the squares of the eigenvalues.
This is `trace_pow_eq_sum_eigenvalues_pow` at `k = 2` over `ℝ`, where the coercion of the
eigenvalues into the scalar field is the identity and can be discharged once here rather than
at each use. -/
theorem IsHermitian.trace_mul_self_eq_sum_sq_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, hA.eigenvalues i ^ 2 := by
  rw [← pow_two, hA.trace_pow_eq_sum_eigenvalues_pow 2]
  simp [RCLike.ofReal_real_eq_id]

/-- A real symmetric matrix is orthogonally diagonalisable with its eigenvalues in
non-decreasing order: `Uᵀ * A * U = diagonal γ` with `Uᵀ * U = 1` and `γ` monotone. (`γ` is
strictly monotone exactly when the eigenvalues are distinct, which is not claimed here.) -/
theorem IsSymm.exists_transpose_mul_eq_one_and_diagonal_monotone {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (γ : Fin n → ℝ),
      Uᵀ * U = 1 ∧ Uᵀ * A * U = diagonal γ ∧ Monotone γ := by
  have hH : A.IsHermitian := isHermitian_iff_isSymm.2 hA
  set U₀ : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    with hU₀
  have hstar : star U₀ = U₀ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hU₀U₀ : U₀ᵀ * U₀ = 1 := by rw [← hstar]; exact UnitaryGroup.star_mul_self _
  have hdiag : U₀ᵀ * A * U₀ = diagonal hH.eigenvalues := by
    conv_lhs => rw [hH.spectral_theorem, conjStarAlgAut_apply]
    rw [← hU₀, hstar, ← mul_assoc, ← mul_assoc, hU₀U₀, one_mul, mul_assoc, hU₀U₀, mul_one]
    simp [RCLike.ofReal_real_eq_id]
  set σ := Tuple.sort hH.eigenvalues
  refine ⟨U₀.submatrix id σ, hH.eigenvalues ∘ σ, ?_, ?_, Tuple.monotone_sort _⟩
  · rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hU₀U₀,
      submatrix_one_equiv]
  · conv_lhs => rw [transpose_submatrix, ← submatrix_id_id A]
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, hdiag, submatrix_diagonal_equiv]

end Matrix
