module

public import Mathlib.RingTheory.TensorProduct.Quotient
public import ToMathlib.Algebra.DualNumber

@[expose] public section

/-!
# Dual numbers tensored with a module

Destined for a new file `Mathlib/RingTheory/TensorProduct/DualNumber.lean`, above
`Mathlib/Algebra/DualNumber.lean` (for the scalar-tower instances of
`ToMathlib/Algebra/DualNumber.lean`) and `Mathlib/RingTheory/TensorProduct/Quotient.lean`. Being
a new file it costs no import of an existing one.

For a commutative ring `k` with dual numbers `k[ε]` and a `k`-module `M`, the module
`k[ε] ⊗[k] M` is `M ⊕ ε M`:

* `DualNumber.tensorFst`, `DualNumber.tensorSnd`: the two coordinates `c ⊗ m ↦ c.fst • m`,
  `c ⊗ m ↦ c.snd • m`;
* `DualNumber.one_tmul_add_eps_tmul_eq_zero_iff`: `1 ⊗ u + ε ⊗ v = 0` only when `u = v = 0`;
* `DualNumber.inl_add_inr_tmul`: `(c + ε α) ⊗ v = 1 ⊗ c v + ε ⊗ α v` in `k[ε] ⊗[k] O`;
* `DualNumber.one_tmul_add_eps_tmul_mem_map_includeRight_iff`: for an ideal `J` of a `k`-algebra
  `O`, `1 ⊗ a + ε ⊗ b` lies in the extended ideal `J (k[ε] ⊗[k] O)` exactly when `a, b ∈ J`.
-/

open TensorProduct
open scoped DualNumber

namespace DualNumber

section Module

variable (k : Type*) [CommRing k] {M : Type*} [AddCommGroup M] [Module k M]

/-- The first coordinate of `k[ε] ⊗[k] M = M ⊕ ε M`. -/
noncomputable def tensorFst : k[ε] ⊗[k] M →ₗ[k] M :=
  (TensorProduct.lid k M).toLinearMap ∘ₗ
    TensorProduct.map (TrivSqZeroExt.fstHom k k k).toLinearMap LinearMap.id

/-- The second coordinate of `k[ε] ⊗[k] M = M ⊕ ε M`. -/
noncomputable def tensorSnd : k[ε] ⊗[k] M →ₗ[k] M :=
  (TensorProduct.lid k M).toLinearMap ∘ₗ TensorProduct.map (TrivSqZeroExt.sndHom k k) LinearMap.id

variable {k}

@[simp]
theorem tensorFst_tmul (c : k[ε]) (m : M) : tensorFst k (c ⊗ₜ[k] m) = c.fst • m := by
  simp [tensorFst]

@[simp]
theorem tensorSnd_tmul (c : k[ε]) (m : M) : tensorSnd k (c ⊗ₜ[k] m) = c.snd • m := by
  simp [tensorSnd]

/-- `1` and `ε` are linearly independent in `k[ε] ⊗[k] M`. -/
theorem one_tmul_add_eps_tmul_eq_zero_iff (u v : M) :
    (1 : k[ε]) ⊗ₜ[k] u + ε ⊗ₜ[k] v = 0 ↔ u = 0 ∧ v = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hu, hv⟩ ↦ by simp [hu, hv]⟩
  · simpa using congrArg (tensorFst k) h
  · simpa using congrArg (tensorSnd k) h

end Module

section Ideal

variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O]

/-- A pure tensor with a dual number on the left, split into its two coordinates. -/
theorem inl_add_inr_tmul (c α : k) (v : O) :
    (TrivSqZeroExt.inl c + TrivSqZeroExt.inr α : k[ε]) ⊗ₜ[k] v =
      (1 : k[ε]) ⊗ₜ[k] (algebraMap k O c * v) + ε ⊗ₜ[k] (algebraMap k O α * v) := by
  rw [add_tmul]
  congr 1
  · rw [show (TrivSqZeroExt.inl c : k[ε]) ⊗ₜ[k] v = (TrivSqZeroExt.inl c ⊗ₜ[k] (1 : O)) *
        ((1 : k[ε]) ⊗ₜ[k] v) by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
      ← TrivSqZeroExt.algebraMap_eq_inl, ← Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · rw [← eps_mul_inl, show ((ε : k[ε]) * TrivSqZeroExt.inl α) ⊗ₜ[k] v =
        ((ε : k[ε]) ⊗ₜ[k] (1 : O)) * (TrivSqZeroExt.inl α ⊗ₜ[k] (1 : O)) * ((1 : k[ε]) ⊗ₜ[k] v)
        by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          mul_one, one_mul],
      ← TrivSqZeroExt.algebraMap_eq_inl, ← Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one]

/-- Membership in the extended ideal `J (k[ε] ⊗[k] O)`, coordinatewise. -/
theorem one_tmul_add_eps_tmul_mem_map_includeRight_iff (J : Ideal O) (a b : O) :
    (1 : k[ε]) ⊗ₜ[k] a + ε ⊗ₜ[k] b ∈
        J.map (Algebra.TensorProduct.includeRight : O →ₐ[k] k[ε] ⊗[k] O) ↔
      a ∈ J ∧ b ∈ J := by
  set e := (Algebra.TensorProduct.tensorQuotientEquiv (R := k) k O k[ε] J).symm
  have he : e (Ideal.Quotient.mk _ ((1 : k[ε]) ⊗ₜ[k] a + ε ⊗ₜ[k] b)) =
      (1 : k[ε]) ⊗ₜ[k] Ideal.Quotient.mk J a + ε ⊗ₜ[k] Ideal.Quotient.mk J b := by
    simp only [map_add, e, ← Ideal.Quotient.mk_eq_mk]
    rfl
  constructor
  · intro h
    have h1 := congrArg e (Ideal.Quotient.eq_zero_iff_mem.2 h)
    rw [map_zero, he, one_tmul_add_eps_tmul_eq_zero_iff] at h1
    exact ⟨Ideal.Quotient.eq_zero_iff_mem.1 h1.1, Ideal.Quotient.eq_zero_iff_mem.1 h1.2⟩
  · rintro ⟨ha, hb⟩
    refine Ideal.Quotient.eq_zero_iff_mem.1 (e.injective ?_)
    rw [map_zero, he, one_tmul_add_eps_tmul_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨ha, hb⟩

end Ideal

end DualNumber
