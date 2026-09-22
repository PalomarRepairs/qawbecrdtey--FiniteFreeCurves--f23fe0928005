module

public import Mathlib.LinearAlgebra.Basis.Bilinear

@[expose] public section

/-!
# Coordinates in a basis orthonormal for a sesquilinear form

Destined for `Mathlib/LinearAlgebra/Basis/Bilinear.lean`, next to
`LinearMap.sum_repr_mul_repr_mulₛₗ`, of which they are the special case where the matrix of the
form in the basis is the identity. No new import is needed.

* `LinearMap.repr_eq_apply`: if a basis is orthonormal for a sesquilinear form
  `B : M →ₛₗ[σ] M →ₗ[R] R`, the coordinates of a vector are its values against the basis vectors,
  `b.repr x i = B (b i) x` — the vector in the *linear* slot, which is the second one.
* `LinearMap.BilinForm.repr_eq_apply`: the bilinear case, `b.repr x i = B x (b i)`. Either
  variance would do there, since a basis orthonormal for `B` is orthonormal for `B.flip`, and
  this is the one that reads like an inner product.

This is what makes the matrix of a self-adjoint endomorphism in such a basis symmetric
(respectively Hermitian).
-/

open Module

/-- In a basis orthonormal for a sesquilinear form, the coordinates of a vector are its values
against the basis vectors, the vector going in the linear slot. -/
theorem LinearMap.repr_eq_apply {ι R M : Type*} [DecidableEq ι] [CommSemiring R]
    [AddCommMonoid M] [Module R M] {σ : R →+* R} {B : M →ₛₗ[σ] M →ₗ[R] R} (b : Basis ι R M)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (x : M) (i : ι) :
    b.repr x i = B (b i) x := by
  conv_rhs => rw [← b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  simp only [map_smul, hb, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact Finsupp.notMem_support_iff.1 h

/-- In a basis orthonormal for a bilinear form, the coordinates of a vector are its values
against the basis vectors. -/
theorem LinearMap.BilinForm.repr_eq_apply {ι R M : Type*} [DecidableEq ι] [CommSemiring R]
    [AddCommMonoid M] [Module R M] {B : LinearMap.BilinForm R M} (b : Basis ι R M)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (x : M) (i : ι) :
    b.repr x i = B x (b i) :=
  LinearMap.repr_eq_apply (B := B.flip) b (fun i j ↦ by
    rw [LinearMap.flip_apply, hb j i]
    exact if_congr eq_comm rfl rfl) x i
