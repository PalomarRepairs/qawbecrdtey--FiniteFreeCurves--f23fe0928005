module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

/-!
# Characteristic polynomials of pencils and of block sums of symmetric matrices

Destined for `Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean`. The merge costs nothing: the
file already imports everything the proofs use.

* `Matrix.charpoly_add_smul_eq_map`, next to `Matrix.charpoly_map`, of which it is a direct
  consequence: the characteristic polynomial of `A + t • B` is the specialisation at `t` of the
  characteristic polynomial of the matrix `A + X • B` over `R[X]`. This is what makes the
  coefficients of `(A + t • B).charpoly` polynomial functions of `t` (used for the smoothness
  of the eigenvalues of a symmetric pencil).
* `Matrix.exists_isSymm_charpoly_eq_mul` and `Matrix.exists_isSymm_charpoly_eq_one`, next to
  `Matrix.charpoly_fromBlocks_zero₁₂`: the set of characteristic polynomials of symmetric
  matrices over `R`, indexed by `Fin n` for varying `n`, is closed under products (block sums,
  reindexed along `finSumFinEquiv`) and contains `1` (the empty matrix). Used to reduce a
  statement "every such polynomial is the characteristic polynomial of a symmetric matrix" to
  its irreducible case.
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

/-- Characteristic polynomials of symmetric matrices are closed under products: the block sum
of representations of `p` and `q`, reindexed along `finSumFinEquiv`, represents `p * q`. -/
theorem exists_isSymm_charpoly_eq_mul {a b : ℕ} {p q : R[X]}
    (hp : ∃ M : Matrix (Fin a) (Fin a) R, M.IsSymm ∧ M.charpoly = p)
    (hq : ∃ M : Matrix (Fin b) (Fin b) R, M.IsSymm ∧ M.charpoly = q) :
    ∃ M : Matrix (Fin (a + b)) (Fin (a + b)) R, M.IsSymm ∧ M.charpoly = p * q := by
  obtain ⟨M₁, hM₁, rfl⟩ := hp
  obtain ⟨M₂, hM₂, rfl⟩ := hq
  refine ⟨reindex finSumFinEquiv finSumFinEquiv (fromBlocks M₁ 0 0 M₂), ?_, ?_⟩
  · exact (hM₁.fromBlocks (by simp) hM₂).submatrix _
  · rw [charpoly_reindex, charpoly_fromBlocks_zero₁₂]

/-- The empty matrix is a symmetric matrix with characteristic polynomial `1`. -/
theorem exists_isSymm_charpoly_eq_one :
    ∃ M : Matrix (Fin 0) (Fin 0) R, M.IsSymm ∧ M.charpoly = 1 :=
  ⟨0, isSymm_zero, det_isEmpty⟩

end Matrix
