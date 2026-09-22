module

public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

/-!
# A matrix of linear polynomials is a pencil

Destined for `Mathlib/LinearAlgebra/Matrix/Polynomial.lean` ("Matrices of polynomials and
polynomials of matrices"), which has the degree and coefficient lemmas for `det (X • A + C B)`
but not the elementary structural fact in the other direction:

* `Matrix.exists_transpose_map_map_C_add_X_smul`: for a ring endomorphism `σ` of `R`, a matrix
  over `R[X]` with `Mᵀ.map (Polynomial.mapRingHom σ) = M` all of whose entries have degree at
  most one is `A.map C + X • B.map C` with `Aᵀ.map σ = A` and `Bᵀ.map σ = B`;
* `Matrix.exists_isSymm_map_C_add_X_smul`: its case `σ = RingHom.id`, a *symmetric* matrix over
  `R[X]` with linear entries is a symmetric pencil.

The condition `Mᵀ.map σ = M` is `Matrix.IsSymm` for `σ = RingHom.id` and, by the definition of
`Matrix.conjTranspose`, `Matrix.IsHermitian` for `σ = star`; over `R[X]` it is the only way to
say "Hermitian" at all when `R[X]` carries no `Star` instance, which is the case for `R = ℂ`
(the same convention as `Matrix.exists_transpose_map_charpoly_eq_mul`, in
`ToMathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean`).

The proof is `Polynomial.eq_X_add_C_of_natDegree_le_one` applied entrywise, with `A` and `B` the
matrices of constant and linear coefficients, so it needs nothing of the index type — not even
`Fintype` — and holds over any commutative ring. The merge costs one import,
`Mathlib/LinearAlgebra/Matrix/Symmetric.lean`, which `Mathlib/LinearAlgebra/Matrix/Polynomial.lean`
does not currently have.
-/

open Polynomial

namespace Matrix

variable {R : Type*} [CommRing R] {n : Type*}

/-- A matrix over `R[X]` self-adjoint for a ring endomorphism `σ` of `R` acting coefficientwise,
with linear entries, is a pencil `A + X • B` with `A` and `B` self-adjoint for `σ`. -/
theorem exists_transpose_map_map_C_add_X_smul (σ : R →+* R) {M : Matrix n n R[X]}
    (hM : Mᵀ.map (Polynomial.mapRingHom σ) = M) (h : ∀ i j, (M i j).natDegree ≤ 1) :
    ∃ A B : Matrix n n R, Aᵀ.map σ = A ∧ Bᵀ.map σ = B ∧
      M = A.map C + (X : R[X]) • B.map C := by
  have hentry : ∀ i j, (M j i).map σ = M i j := fun i j ↦ by
    have := congrArg (fun N : Matrix n n R[X] ↦ N i j) hM
    simpa only [Matrix.map_apply, Matrix.transpose_apply, Polynomial.coe_mapRingHom] using this
  refine ⟨Matrix.of fun i j ↦ (M i j).coeff 0, Matrix.of fun i j ↦ (M i j).coeff 1, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [← Polynomial.coeff_map, hentry i j]
  · ext i j
    simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [← Polynomial.coeff_map, hentry i j]
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one (h i j)]
    ring

/-- A symmetric matrix over `R[X]` with linear entries is a symmetric pencil `A + X • B` with
`A`, `B` symmetric over `R`. -/
theorem exists_isSymm_map_C_add_X_smul {M : Matrix n n R[X]} (hM : M.IsSymm)
    (h : ∀ i j, (M i j).natDegree ≤ 1) :
    ∃ A B : Matrix n n R, A.IsSymm ∧ B.IsSymm ∧
      M = A.map C + (X : R[X]) • B.map C := by
  have hid : (Polynomial.mapRingHom (RingHom.id R)) = RingHom.id R[X] :=
    RingHom.ext fun p ↦ Polynomial.map_id
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_transpose_map_map_C_add_X_smul (RingHom.id R)
    (M := M) (by rw [hid, RingHom.coe_id, Matrix.map_id]; exact hM.eq) h
  rw [RingHom.coe_id, Matrix.map_id] at hA hB
  exact ⟨A, B, hA, hB, hAB⟩

end Matrix
