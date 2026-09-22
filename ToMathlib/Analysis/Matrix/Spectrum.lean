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
* `Matrix.IsHermitian.exists_conjTranspose_mul_eq_one_and_diagonal_monotone`: a Hermitian
  matrix indexed by `Fin n` is `U * diagonal γ * Uᴴ` with `Uᴴ * U = 1` and `γ` *monotone*. The
  spectral theorem gives some unitary `U`; sorting the eigenvalues with `Tuple.sort` and
  permuting the columns of `U` accordingly gives the ordered one.
  `Matrix.IsSymm.exists_transpose_mul_eq_one_and_diagonal_monotone` is its case `𝕜 = ℝ`.

The merge costs one import, `Mathlib/Data/Fin/Tuple/Sort.lean`, for the last two lemmas.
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

/-- A Hermitian matrix is unitarily diagonalisable with its eigenvalues in non-decreasing
order: `Uᴴ * A * U = diagonal γ` with `Uᴴ * U = 1` and `γ` monotone. (`γ` is strictly monotone
exactly when the eigenvalues are distinct, which is not claimed here.) -/
theorem IsHermitian.exists_conjTranspose_mul_eq_one_and_diagonal_monotone {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) 𝕜) (γ : Fin n → ℝ),
      Uᴴ * U = 1 ∧ Uᴴ * A * U = diagonal (fun i ↦ (γ i : 𝕜)) ∧ Monotone γ := by
  set U₀ : Matrix (Fin n) (Fin n) 𝕜 := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜)
    with hU₀
  have hstar : star U₀ = U₀ᴴ := star_eq_conjTranspose U₀
  have hU₀U₀ : U₀ᴴ * U₀ = 1 := by rw [← hstar]; exact UnitaryGroup.star_mul_self _
  have hdiag : U₀ᴴ * A * U₀ = diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    conv_lhs => rw [hA.spectral_theorem, conjStarAlgAut_apply]
    rw [← hU₀, hstar, ← mul_assoc, ← mul_assoc, hU₀U₀, one_mul, mul_assoc, hU₀U₀, mul_one]
  set σ := Tuple.sort hA.eigenvalues
  refine ⟨U₀.submatrix id σ, hA.eigenvalues ∘ σ, ?_, ?_, Tuple.monotone_sort _⟩
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hU₀U₀,
      submatrix_one_equiv]
  · conv_lhs => rw [conjTranspose_submatrix, ← submatrix_id_id A]
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, hdiag, submatrix_diagonal_equiv]
    rfl

/-- A real symmetric matrix is orthogonally diagonalisable with its eigenvalues in
non-decreasing order. This is the case `𝕜 = ℝ` of
`Matrix.IsHermitian.exists_conjTranspose_mul_eq_one_and_diagonal_monotone`, where the conjugate
transpose is the transpose and the coercion of the eigenvalues is the identity. -/
theorem IsSymm.exists_transpose_mul_eq_one_and_diagonal_monotone {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (γ : Fin n → ℝ),
      Uᵀ * U = 1 ∧ Uᵀ * A * U = diagonal γ ∧ Monotone γ := by
  obtain ⟨U, γ, hU, hdiag, hmono⟩ :=
    (isHermitian_iff_isSymm.2 hA).exists_conjTranspose_mul_eq_one_and_diagonal_monotone
  rw [conjTranspose_eq_transpose_of_trivial] at hU hdiag
  exact ⟨U, γ, hU, by rwa [RCLike.ofReal_real_eq_id, Function.id_def] at hdiag, hmono⟩

end Matrix
