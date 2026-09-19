module

public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.FreeModule.PID
public import ToMathlib.LinearAlgebra.BilinearForm.Orthogonal
public import ToMathlib.LinearAlgebra.BilinearForm.Reduction

@[expose] public section

/-!
# Harder's theorem: unimodular forms over `K[X]` are diagonalizable with constant entries

Destined for a new file `Mathlib/LinearAlgebra/BilinearForm/Harder.lean`. Harder's theorem
(1967), in the elementary form of Djoković, *Hermitian matrices over polynomial rings*,
J. Algebra 43 (1976), Knus VII (2.3.1): for a field `K` of characteristic `≠ 2`, every
unimodular symmetric bilinear form on a free `K[X]`-module of finite rank has an orthogonal
basis, and the diagonal entries of any such basis are units, i.e. nonzero constants.

* `LinearMap.BilinForm.exists_basis_iIsOrtho_isUnit`: the theorem. Induction on the rank: by
  `exists_basis_isDominant_or_apply_self_eq_zero`, either a basis with dominant diagonal exists,
  which is orthogonal with unit diagonal by `IsDominant.iIsOrtho_of_bijective` and
  `IsDominant.degree_eq_zero_of_bijective`; or an isotropic basis vector exists, which gives a
  vector of value `1` (`exists_apply_self_eq_one_of_apply_eq_one`), whose orthogonal complement
  is free of smaller rank and again unimodular (`bijective_restrict_orthogonal_span_singleton`).
-/

open Polynomial Module
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

universe u

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- `2` is invertible in `K[X]` when it is nonzero in `K`. -/
@[instance_reducible] noncomputable def invertibleTwoPolynomial : Invertible (2 : K[X]) where
  invOf := C (2 : K)⁻¹
  invOf_mul_self := by rw [← C_ofNat, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1]
  mul_invOf_self := by rw [← C_ofNat, ← C_mul, mul_inv_cancel₀ two_ne_zero, C_1]

/-- The induction on the rank behind `exists_basis_iIsOrtho_isUnit`. -/
private theorem exists_basis_iIsOrtho_isUnit_aux (n : ℕ) :
    ∀ {M : Type u} [AddCommGroup M] [Module K[X] M] [Module.Free K[X] M] [Module.Finite K[X] M]
      (B : BilinForm K[X] M), B.IsSymm → Function.Bijective B → finrank K[X] M = n →
      ∃ b : Basis (Fin n) K[X] M, B.iIsOrtho b ∧ ∀ i, IsUnit (B (b i) (b i)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ _ B hB hu hn
  obtain ⟨m, b, hb | ⟨i, hi⟩⟩ := exists_basis_isDominant_or_apply_self_eq_zero hB
  · obtain rfl : m = n := by rw [← hn, finrank_eq_card_basis b, Fintype.card_fin]
    exact ⟨b, hb.iIsOrtho_of_bijective hB hu, fun i =>
      isUnit_iff_degree_eq_zero.2 (hb.degree_eq_zero_of_bijective hB hu i)⟩
  · obtain ⟨y, hy⟩ := exists_apply_eq_one_of_bijective hu b i
    let _ := invertibleTwoPolynomial (K := K)
    obtain ⟨z, hz⟩ := exists_apply_self_eq_one_of_apply_eq_one hB hi (hB.eq _ _ ▸ hy)
    have hzN : ∀ w ∈ B.orthogonal (K[X] ∙ z), B z w = 0 := fun w hw =>
      mem_orthogonal_iff.1 hw z (Submodule.mem_span_singleton_self z)
    have hli : ∀ (c : K[X]), ∀ x ∈ B.orthogonal (K[X] ∙ z), c • z + x = 0 → c = 0 := by
      intro c x hx h
      have := congr_arg (B z) h
      rwa [map_add, map_smul, hzN x hx, add_zero, smul_eq_mul, hz, mul_one, map_zero] at this
    have hsp : ∀ w : M, ∃ c : K[X], w + c • z ∈ B.orthogonal (K[X] ∙ z) := by
      refine fun w => ⟨-B z w, mem_orthogonal_iff.2 fun a ha => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [map_smul, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul, hz, smul_eq_mul, mul_one,
        add_neg_cancel, mul_zero]
    obtain ⟨m', bN⟩ := Submodule.basisOfPid (Module.Free.chooseBasis K[X] M)
      (B.orthogonal (K[X] ∙ z))
    have := Module.Free.of_basis bN
    have := Module.Finite.of_basis bN
    have hm' : m' + 1 = n := by
      rw [← hn, finrank_eq_card_basis (Basis.mkFinCons z bN hli hsp), Fintype.card_fin]
    obtain ⟨bN', h₁, h₂⟩ := ih m' (by lia) _ (hB.restrict _)
      (bijective_restrict_orthogonal_span_singleton hB hu (hz ▸ isUnit_one))
      (by rw [finrank_eq_card_basis bN, Fintype.card_fin])
    subst hm'
    refine ⟨Basis.mkFinCons z bN' hli hsp, ?_, ?_⟩
    · intro i j hij
      simp only [Basis.coe_mkFinCons]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact hzN _ (bN' j).2
      | succ i =>
        induction j using Fin.cases with
        | zero => exact (hB.eq _ _).trans (hzN _ (bN' i).2)
        | succ j => exact iIsOrtho_def.1 h₁ i j fun h => hij (h ▸ rfl)
    · intro i
      simp only [Basis.coe_mkFinCons]
      induction i using Fin.cases with
      | zero => exact hz ▸ isUnit_one
      | succ i => exact h₂ i

/-- **Harder's theorem** (Djoković): a unimodular symmetric bilinear form on a free `K[X]`-module
of finite rank, `char K ≠ 2`, has an orthogonal basis whose diagonal entries are units. -/
theorem exists_basis_iIsOrtho_isUnit {M : Type*} [AddCommGroup M] [Module K[X] M]
    [Module.Free K[X] M] [Module.Finite K[X] M] {B : BilinForm K[X] M} (hB : B.IsSymm)
    (hu : Function.Bijective B) :
    ∃ b : Basis (Fin (finrank K[X] M)) K[X] M, B.iIsOrtho b ∧ ∀ i, IsUnit (B (b i) (b i)) :=
  exists_basis_iIsOrtho_isUnit_aux _ B hB hu rfl

end LinearMap.BilinForm
