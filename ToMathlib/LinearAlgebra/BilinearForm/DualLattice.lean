module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import ToMathlib.RingTheory.Localization.Module

@[expose] public section

/-!
# The dual of a lattice is its dual module

Destined for `Mathlib/LinearAlgebra/BilinearForm/DualLattice.lean`, where it resolves the TODO
"Show that this is perfect when `N` is a lattice and `B` is nondegenerate" on
`dualSubmoduleToDual`. The merge costs the import of
`Mathlib.RingTheory.Localization.Module` (for `Submodule.isLocalizedModule_subtype`).

* `LinearMap.BilinForm.dualSubmoduleToDual_surjective`, `dualSubmoduleToDual_bijective`: for a
  nondegenerate form on a finite-dimensional `S`-vector space, `S = Frac R`, and a lattice `N`
  (an `R`-submodule spanning over `S`), the pairing identifies `B.dualSubmodule N` with the
  `R`-dual of `N`.
* `LinearMap.BilinForm.bijective_dualSubmoduleToDual_comp_inclusion_iff`: Bender's lemma in
  abstract form. When `B` takes values in `R` on `N`, the `R`-valued restriction of `B` to `N`
  is unimodular (induces a bijection `N → Dual R N`) iff `N` is its own dual.
-/

open LinearMap (BilinForm)
open Module
open scoped nonZeroDivisors

namespace LinearMap.BilinForm

variable {R S M : Type*} [CommRing R] [Field S] [AddCommGroup M]
variable [Algebra R S] [Module R M] [Module S M] [IsScalarTower R S M]
variable (B : BilinForm S M)

variable [IsDomain R] [IsFractionRing R S] [FiniteDimensional S M]

/-- For a nondegenerate form and a lattice `N`, every `R`-linear functional on `N` is the
pairing with an element of the dual submodule. -/
theorem dualSubmoduleToDual_surjective (hB : B.Nondegenerate) (N : Submodule R M)
    (hN : Submodule.span S (N : Set M) = ⊤) :
    Function.Surjective (B.dualSubmoduleToDual N) := by
  intro φ
  have := Submodule.isLocalizedModule_subtype hN
  -- extend `φ` to an `R`-linear map `M → S`, then to an `S`-linear one
  let ψ : M →ₗ[R] S := IsLocalizedModule.lift R⁰ N.subtype ((Algebra.linearMap R S).comp φ)
    (isLocalizedModule_id R⁰ S S).map_units
  have hψ : ∀ n : N, ψ n = algebraMap R S (φ n) := fun n ↦ by
    simpa [ψ] using IsLocalizedModule.lift_apply R⁰ N.subtype ((Algebra.linearMap R S).comp φ)
      (isLocalizedModule_id R⁰ S S).map_units n
  let ψ' : M →ₗ[S] S := ψ.extendScalarsOfIsLocalization R⁰ S
  obtain ⟨x, hx⟩ := (B.toDual hB).surjective ψ'
  have hx' : ∀ y, B x y = ψ y := fun y ↦ by
    rw [← toDual_def hB, hx]; rfl
  have hxN : x ∈ B.dualSubmodule N := fun y hy ↦ by
    rw [hx' y, hψ ⟨y, hy⟩]
    exact Submodule.mem_one.2 ⟨_, rfl⟩
  refine ⟨⟨x, hxN⟩, LinearMap.ext fun n ↦ FaithfulSMul.algebraMap_injective R S ?_⟩
  rw [dualSubmoduleToDual_apply_apply, dualSubmoduleParing_spec, hx', hψ]

/-- For a nondegenerate form and a lattice `N`, the pairing identifies `B.dualSubmodule N` with
the `R`-dual of `N`. -/
theorem dualSubmoduleToDual_bijective (hB : B.Nondegenerate) (N : Submodule R M)
    (hN : Submodule.span S (N : Set M) = ⊤) :
    Function.Bijective (B.dualSubmoduleToDual N) :=
  ⟨B.dualSubmoduleToDual_injective hB N hN, B.dualSubmoduleToDual_surjective hB N hN⟩

/-- Bender's lemma, abstract form: the `R`-valued restriction of `B` to a lattice `N` is
unimodular (induces a bijection `N → Dual R N`) iff `N` is its own dual. -/
theorem bijective_dualSubmoduleToDual_comp_inclusion_iff (hB : B.Nondegenerate)
    {N : Submodule R M} (hN : Submodule.span S (N : Set M) = ⊤)
    (hN' : N ≤ B.dualSubmodule N) :
    Function.Bijective ((B.dualSubmoduleToDual N).comp (Submodule.inclusion hN')) ↔
      B.dualSubmodule N = N := by
  constructor
  · intro h
    refine le_antisymm (fun x hx ↦ ?_) hN'
    obtain ⟨n, hn⟩ := h.2 (B.dualSubmoduleToDual N ⟨x, hx⟩)
    have hnx : (n : M) = x :=
      congr_arg Subtype.val (B.dualSubmoduleToDual_injective hB N hN hn)
    exact hnx ▸ n.2
  · intro h
    refine ⟨(B.dualSubmoduleToDual_injective hB N hN).comp (Submodule.inclusion_injective hN'),
      (B.dualSubmoduleToDual_surjective hB N hN).comp fun x ↦ ⟨⟨x, h.le x.2⟩, rfl⟩⟩

end LinearMap.BilinForm
