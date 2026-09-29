module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

/-!
# An elementary change of basis

Destined for `Mathlib/LinearAlgebra/Basis/Defs.lean`, after `Module.Basis.constr`: subtracting
from one basis vector a linear combination of the others gives a basis. No new import is needed
beyond finite sums.
-/

open Module

/-- Subtracting from one basis vector a linear combination of the others gives a basis. -/
theorem Module.Basis.exists_apply_eq_sub_sum {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {ι : Type*} [Fintype ι] (b : Basis ι R M) (j₀ : ι) (c : ι → R) (hc : c j₀ = 0) :
    ∃ b' : Basis ι R M, b' j₀ = b j₀ - ∑ i, c i • b i ∧ ∀ i, i ≠ j₀ → b' i = b i := by
  classical
  set z : M := ∑ i, c i • b i with hz
  let g : M →ₗ[R] M := b.constr R fun i ↦ if i = j₀ then z else 0
  have hg : ∀ i, g (b i) = if i = j₀ then z else 0 := fun i ↦ b.constr_basis R _ i
  have hgz : g z = 0 := by
    simp only [hz, map_sum, map_smul, hg, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hc, zero_smul]
  have hgg : ∀ x, g (g x) = 0 := by
    have : g ∘ₗ g = 0 := b.ext fun i ↦ by
      simp only [LinearMap.comp_apply, hg, LinearMap.zero_apply]
      split_ifs <;> simp [hgz]
    exact fun x ↦ LinearMap.ext_iff.1 this x
  let e : M ≃ₗ[R] M := LinearEquiv.ofLinearMap (LinearMap.id - g) (LinearMap.id + g)
    (LinearMap.ext fun x ↦ by simp [hgg]) (LinearMap.ext fun x ↦ by simp [hgg])
  refine ⟨b.map e, ?_, fun i hi ↦ ?_⟩
  · simp [e, hg]
  · simp [e, hg, hi]

