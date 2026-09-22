module

public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FreeModule.PID
public import ToMathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import ToMathlib.LinearAlgebra.SesquilinearForm.Reduction

@[expose] public section

/-!
# Harder's theorem: unimodular forms over `K[X]` are diagonalizable with constant entries

Destined for a new file `Mathlib/LinearAlgebra/SesquilinearForm/Harder.lean`. Harder's theorem
(1967), in the elementary form of Djoković, *Hermitian matrices over polynomial rings*,
J. Algebra 43 (1976), Knus VII (2.3.1): for a field `K` of characteristic `≠ 2` and a
degree-preserving ring endomorphism `σ` of `K[X]`, every unimodular `σ`-sesquilinear form
`B : M →ₛₗ[σ] M →ₗ[K[X]] K[X]` with `σ (B x y) = B y x` on a free `K[X]`-module of finite rank has
an orthogonal basis, and the diagonal entries of any such basis are units, i.e. nonzero constants.

* `LinearMap.exists_basis_isOrthoᵢ_isUnit`: the theorem. Induction on the rank: by
  `exists_basis_isDominant_or_apply_self_eq_zero`, either a basis with dominant diagonal exists,
  which is orthogonal with unit diagonal by `IsDominant.isOrthoᵢ_of_bijective` and
  `IsDominant.degree_eq_zero_of_bijective`; or an isotropic basis vector exists, which gives a
  vector of value `1` (`exists_apply_self_eq_one_of_apply_eq_one`), whose orthogonal complement
  is free of smaller rank and again unimodular
  (`bijective_domRestrict₁₂_orthogonalBilin_span_singleton`).
* `LinearMap.BilinForm.exists_basis_iIsOrtho_isUnit`: the symmetric bilinear case, the one where
  `σ` is `RingHom.id`, which is the form Hanselka's proof of the Helton–Vinnikov theorem uses.
  Taking `σ` to be coefficientwise conjugation of `ℂ[X]` gives the Hermitian case instead.

Being a new file, it costs no other file an import; its own are `Basis/Fin.lean` (for
`Basis.mkFinCons`), `FreeModule/PID.lean` (for `Submodule.basisOfPid`) and
`BilinearForm/Orthogonal.lean` (only for the bilinear corollary).
`Invertible (2 : K[X])` is an implementation detail of the isotropic step and is `private`; when
this file is merged the statement belongs with the polynomial basics, not here.
-/

open Polynomial Module
open LinearMap (BilinForm)

namespace LinearMap

universe u

variable {K : Type*} [Field K] [NeZero (2 : K)] {σ : K[X] →+* K[X]}

/-- `2` is invertible in `K[X]` when it is nonzero in `K`. -/
@[instance_reducible]
private noncomputable def invertibleTwoPolynomial : Invertible (2 : K[X]) where
  invOf := C (2 : K)⁻¹
  invOf_mul_self := by rw [← C_ofNat, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1]
  mul_invOf_self := by rw [← C_ofNat, ← C_mul, mul_inv_cancel₀ two_ne_zero, C_1]

/-- The induction on the rank behind `exists_basis_isOrthoᵢ_isUnit`. -/
private theorem exists_basis_isOrthoᵢ_isUnit_aux
    (hσ : ∀ p : K[X], (σ p).degree = p.degree) (n : ℕ) :
    ∀ {M : Type u} [AddCommGroup M] [Module K[X] M] [Module.Free K[X] M] [Module.Finite K[X] M]
      (B : M →ₛₗ[σ] M →ₗ[K[X]] K[X]), B.IsSymm → Function.Bijective B → finrank K[X] M = n →
      ∃ b : Basis (Fin n) K[X] M, B.IsOrthoᵢ b ∧ ∀ i, IsUnit (B (b i) (b i)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ _ B hB hu hn
  obtain ⟨m, b, hb | ⟨i, hi⟩⟩ := exists_basis_isDominant_or_apply_self_eq_zero hB hσ
  · obtain rfl : m = n := by rw [← hn, finrank_eq_card_basis b, Fintype.card_fin]
    exact ⟨b, hb.isOrthoᵢ_of_bijective hB hu, fun i =>
      isUnit_iff_degree_eq_zero.2 (hb.degree_eq_zero_of_bijective hB hu i)⟩
  · obtain ⟨y, hy⟩ := exists_apply_eq_one_of_bijective hu b i
    have hy' : B (b i) y = 1 := by rw [← hB.eq, hy, map_one]
    let _ := invertibleTwoPolynomial (K := K)
    obtain ⟨z, hz⟩ := exists_apply_self_eq_one_of_apply_eq_one hB hi hy'
    set N := (K[X] ∙ z).orthogonalBilin B with hN
    have hzN : ∀ w ∈ N, B z w = 0 := fun w hw =>
      hw z (Submodule.mem_span_singleton_self z)
    have hli : ∀ (c : K[X]), ∀ x ∈ N, c • z + x = 0 → c = 0 := by
      intro c x hx h
      have := congr_arg (B z) h
      rwa [map_add, map_smul, hzN x hx, add_zero, smul_eq_mul, hz, mul_one, map_zero] at this
    have hsp : ∀ w : M, ∃ c : K[X], w + c • z ∈ N := by
      refine fun w => ⟨-B z w, fun a ha => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [map_smulₛₗ, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul, hz, smul_eq_mul,
        mul_one, add_neg_cancel, mul_zero]
    obtain ⟨m', bN⟩ := Submodule.basisOfPid (Module.Free.chooseBasis K[X] M) N
    have := Module.Free.of_basis bN
    have := Module.Finite.of_basis bN
    have hm' : m' + 1 = n := by
      rw [← hn, finrank_eq_card_basis (Basis.mkFinCons z bN hli hsp), Fintype.card_fin]
    obtain ⟨bN', h₁, h₂⟩ := ih m' (by lia) _ (hB.domRestrict N)
      (bijective_domRestrict₁₂_orthogonalBilin_span_singleton hB hu (hz ▸ isUnit_one))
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
        | zero =>
          exact ((hB.eq z _).symm.trans (congrArg σ (hzN _ (bN' i).2))).trans (map_zero σ)
        | succ j => exact isOrthoᵢ_def.1 h₁ i j fun h => hij (h ▸ rfl)
    · intro i
      simp only [Basis.coe_mkFinCons]
      induction i using Fin.cases with
      | zero => exact hz ▸ isUnit_one
      | succ i => exact h₂ i

/-- **Harder's theorem** (Djoković): a unimodular sesquilinear form `B` on a free `K[X]`-module of
finite rank, `char K ≠ 2`, with `σ (B x y) = B y x` for a degree-preserving `σ`, has an orthogonal
basis whose diagonal entries are units. -/
theorem exists_basis_isOrthoᵢ_isUnit {M : Type*} [AddCommGroup M] [Module K[X] M]
    [Module.Free K[X] M] [Module.Finite K[X] M] {B : M →ₛₗ[σ] M →ₗ[K[X]] K[X]} (hB : B.IsSymm)
    (hu : Function.Bijective B) (hσ : ∀ p : K[X], (σ p).degree = p.degree) :
    ∃ b : Basis (Fin (finrank K[X] M)) K[X] M, B.IsOrthoᵢ b ∧ ∀ i, IsUnit (B (b i) (b i)) :=
  exists_basis_isOrthoᵢ_isUnit_aux hσ _ B hB hu rfl

/-- **Harder's theorem** for a symmetric bilinear form, the case `σ = RingHom.id` of
`LinearMap.exists_basis_isOrthoᵢ_isUnit`. -/
theorem BilinForm.exists_basis_iIsOrtho_isUnit {M : Type*} [AddCommGroup M] [Module K[X] M]
    [Module.Free K[X] M] [Module.Finite K[X] M] {B : BilinForm K[X] M} (hB : B.IsSymm)
    (hu : Function.Bijective B) :
    ∃ b : Basis (Fin (finrank K[X] M)) K[X] M,
      LinearMap.BilinForm.iIsOrtho B b ∧ ∀ i, IsUnit (B (b i) (b i)) :=
  exists_basis_isOrthoᵢ_isUnit (BilinForm.isSymm_iff.1 hB) hu fun _ ↦ rfl

end LinearMap
