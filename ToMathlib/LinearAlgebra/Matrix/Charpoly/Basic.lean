module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

/-!
# Characteristic polynomials of pencils and of block sums of self-adjoint matrices

Destined for `Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean`. The merge costs nothing: the
file already imports everything the proofs use.

* `Matrix.charpoly_add_smul_eq_map`, next to `Matrix.charpoly_map`, of which it is a direct
  consequence: the characteristic polynomial of `A + t • B` is the specialisation at `t` of the
  characteristic polynomial of the matrix `A + X • B` over `R[X]`. This is what makes the
  coefficients of `(A + t • B).charpoly` polynomial functions of `t` (used for the smoothness
  of the eigenvalues of a symmetric pencil).
* `Matrix.exists_transpose_map_charpoly_eq_mul` and `_eq_one`, next to
  `Matrix.charpoly_fromBlocks_zero₁₂`: for a ring endomorphism `σ` of `R`, the set of
  characteristic polynomials of the matrices over `R` with `Mᵀ.map σ = M`, indexed by `Fin n`
  for varying `n`, is closed under products (block sums, reindexed along `finSumFinEquiv`) and
  contains `1` (the empty matrix). Used to reduce a statement "every such polynomial is the
  characteristic polynomial of a self-adjoint matrix" to its irreducible case.

  The condition `Mᵀ.map σ = M` is `Matrix.IsSymm` for `σ = RingHom.id` and, by the definition
  of `Matrix.conjTranspose`, `Matrix.IsHermitian` for `σ = star`; stating it for a bare ring
  endomorphism covers both at once, and also the case of a ring that carries a conjugation but
  no `Star` instance, such as `ℂ[x]`.
* `Matrix.exists_isSymm_charpoly_eq_mul` and `Matrix.exists_isSymm_charpoly_eq_one` are the
  case `σ = RingHom.id`.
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
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, coe_evalRingHom, eval_add,
    eval_C, eval_mul, eval_X]

/-- Characteristic polynomials of `σ`-self-adjoint matrices are closed under products: the block
sum of representations of `p` and `q`, reindexed along `finSumFinEquiv`, represents `p * q`. -/
theorem exists_transpose_map_charpoly_eq_mul (σ : R →+* R) {a b : ℕ} {p q : R[X]}
    (hp : ∃ M : Matrix (Fin a) (Fin a) R, Mᵀ.map σ = M ∧ M.charpoly = p)
    (hq : ∃ M : Matrix (Fin b) (Fin b) R, Mᵀ.map σ = M ∧ M.charpoly = q) :
    ∃ M : Matrix (Fin (a + b)) (Fin (a + b)) R, Mᵀ.map σ = M ∧ M.charpoly = p * q := by
  obtain ⟨M₁, hM₁, rfl⟩ := hp
  obtain ⟨M₂, hM₂, rfl⟩ := hq
  refine ⟨reindex finSumFinEquiv finSumFinEquiv (fromBlocks M₁ 0 0 M₂), ?_, ?_⟩
  · rw [reindex_apply, transpose_submatrix, ← submatrix_map, fromBlocks_transpose, fromBlocks_map]
    simp only [transpose_zero, Matrix.map_zero _ (map_zero σ), hM₁, hM₂]
  · rw [charpoly_reindex, charpoly_fromBlocks_zero₁₂]

/-- The empty matrix is `σ`-self-adjoint with characteristic polynomial `1`. -/
theorem exists_transpose_map_charpoly_eq_one (σ : R →+* R) :
    ∃ M : Matrix (Fin 0) (Fin 0) R, Mᵀ.map σ = M ∧ M.charpoly = 1 :=
  ⟨0, Subsingleton.elim _ _, det_isEmpty⟩

/-- Characteristic polynomials of symmetric matrices are closed under products. -/
theorem exists_isSymm_charpoly_eq_mul {a b : ℕ} {p q : R[X]}
    (hp : ∃ M : Matrix (Fin a) (Fin a) R, M.IsSymm ∧ M.charpoly = p)
    (hq : ∃ M : Matrix (Fin b) (Fin b) R, M.IsSymm ∧ M.charpoly = q) :
    ∃ M : Matrix (Fin (a + b)) (Fin (a + b)) R, M.IsSymm ∧ M.charpoly = p * q :=
  exists_transpose_map_charpoly_eq_mul (RingHom.id R) hp hq

/-- The empty matrix is a symmetric matrix with characteristic polynomial `1`. -/
theorem exists_isSymm_charpoly_eq_one :
    ∃ M : Matrix (Fin 0) (Fin 0) R, M.IsSymm ∧ M.charpoly = 1 :=
  exists_transpose_map_charpoly_eq_one (RingHom.id R)

end Matrix
