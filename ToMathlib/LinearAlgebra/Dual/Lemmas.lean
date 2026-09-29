module

public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# A consequence of `Module.forall_dual_apply_eq_zero_iff`

Destined for `Mathlib/LinearAlgebra/Dual/Lemmas.lean`, next to
`Module.forall_dual_apply_eq_zero_iff`; the merge costs no import (that file already reaches
`Mathlib/RingTheory/TensorProduct/Maps.lean`).

* `Module.subsingleton_tensorProduct_of_forall_linearMap_eq_zero`: over a field `κ` that is a
  `B`-algebra, `κ ⊗[B] M = 0` as soon as every `B`-linear map `M → κ` vanishes.

A functional taking the value one on a nonzero vector — the affine chart of a projective space at
a point — is Mathlib's own `Module.Projective.exists_dual_eq_one`, a few lines below
`Module.forall_dual_apply_eq_zero_iff` in the same file; it is not restated here.
-/

open TensorProduct

/-- Over a field `κ` that is a `B`-algebra, the base change `κ ⊗[B] M` vanishes as soon as every
`B`-linear map `M → κ` does: a nonzero vector of `κ ⊗[B] M` has a nonzero functional, which pulls
back along `m ↦ 1 ⊗ m` to a nonzero `B`-linear map. -/
theorem Module.subsingleton_tensorProduct_of_forall_linearMap_eq_zero
    {B κ M : Type*} [CommRing B] [Field κ] [Algebra B κ] [AddCommGroup M] [Module B M]
    (h : ∀ f : M →ₗ[B] κ, f = 0) : Subsingleton (κ ⊗[B] M) := by
  by_contra hnt
  rw [not_subsingleton_iff_nontrivial] at hnt
  obtain ⟨x, hx⟩ := exists_ne (0 : κ ⊗[B] M)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual κ (κ ⊗[B] M), φ x ≠ 0 :=
    not_forall.1 ((Module.forall_dual_apply_eq_zero_iff κ x).not.2 hx)
  have hf := h (φ.restrictScalars B ∘ₗ TensorProduct.mk B κ M 1)
  -- `φ` vanishes on `1 ⊗ m`, hence on `c ⊗ m = c • (1 ⊗ m)`, hence everywhere
  have hzero : ∀ z : κ ⊗[B] M, φ z = 0 := fun z ↦ by
    induction z with
    | tmul c m =>
      rw [show c ⊗ₜ[B] m = c • ((1 : κ) ⊗ₜ[B] m) by rw [smul_tmul', smul_eq_mul, mul_one],
        map_smul]
      exact mul_eq_zero_of_right c (LinearMap.congr_fun hf m)
    | add x y ihx ihy => rw [map_add, ihx, ihy, add_zero]
  exact hφ (hzero x)
