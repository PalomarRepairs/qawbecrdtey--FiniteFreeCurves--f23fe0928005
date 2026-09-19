module

public import Mathlib.LinearAlgebra.Basis.Bilinear

@[expose] public section

/-!
# Coordinates in a basis orthonormal for a bilinear form

Destined for `Mathlib/LinearAlgebra/Basis/Bilinear.lean`, next to
`LinearMap.sum_repr_mul_repr_mul`, of which it is the special case where the matrix of the form
in the basis is the identity. No new import is needed.

* `LinearMap.BilinForm.repr_eq_apply`: if a basis is orthonormal for a bilinear form, the
  coordinates of a vector are its values against the basis vectors, `b.repr x i = B x (b i)`.
  This is what makes the matrix of a self-adjoint endomorphism in such a basis symmetric.
-/

open Module

/-- In a basis orthonormal for a bilinear form, the coordinates of a vector are its values
against the basis vectors. -/
theorem LinearMap.BilinForm.repr_eq_apply {ι R M : Type*} [DecidableEq ι] [CommSemiring R]
    [AddCommMonoid M] [Module R M] {B : LinearMap.BilinForm R M} (b : Basis ι R M)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (x : M) (i : ι) :
    b.repr x i = B x (b i) := by
  conv_rhs => rw [← b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, hb, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact Finsupp.notMem_support_iff.1 h
