module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

@[expose] public section

/-!
# Splitting off a vector of unit value

Destined for `Mathlib/LinearAlgebra/SesquilinearForm/Orthogonal.lean`, whose
`isCompl_span_singleton_orthogonal` is stated for a bilinear form over a field; the versions here
are sesquilinear over a commutative ring, with `IsUnit (B x x)` in place of `B x x ≠ 0`. The merge
costs that file one import, `Mathlib.LinearAlgebra.Projection`, for `Submodule.projectionOnto`;
`Mathlib.LinearAlgebra.Basis.Defs`, for `Basis.coord`, it already reaches (checked
transitively).

Throughout, `B : M →ₛₗ[σ] M →ₗ[R] R` is linear in its second argument and `σ`-semilinear in its
first, and *unimodular* means that `B : M → Module.Dual R M` is bijective.

* `LinearMap.isCompl_span_singleton_orthogonalBilin_of_isUnit`: `M = R x ⊕ x^⊥` when `B x x` is a
  unit.
* `LinearMap.bijective_domRestrict₁₂_orthogonalBilin_span_singleton`: the restriction of a
  unimodular symmetric form to `x^⊥` is unimodular.
* `LinearMap.exists_apply_self_eq_one_of_apply_eq_one`, `exists_apply_eq_one_of_bijective`: an
  isotropic basis vector of a unimodular symmetric form produces a vector of value `1` (when `2`
  is invertible).
-/

open Module

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {σ : R →+* R}
  {B : M →ₛₗ[σ] M →ₗ[R] R}

/-- If `B x x` is a unit, the span of `x` and its orthogonal complement are complementary. -/
theorem isCompl_span_singleton_orthogonalBilin_of_isUnit {x : M}
    (hx : IsUnit (B x x)) : IsCompl (R ∙ x) ((R ∙ x).orthogonalBilin B) := by
  have hu : (↑hx.unit⁻¹ : R) * B x x = 1 := hx.val_inv_mul
  constructor
  · rw [Submodule.disjoint_def]
    intro m hm hm'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
    have h0 : B x (c • x) = 0 := hm' x (Submodule.mem_span_singleton_self x)
    rw [map_smul, smul_eq_mul] at h0
    have hc : c = 0 := by
      calc c = c * (↑hx.unit⁻¹ * B x x) := by rw [hu, mul_one]
        _ = ↑hx.unit⁻¹ * (c * B x x) := mul_left_comm _ _ _
        _ = 0 := by rw [h0, mul_zero]
    rw [hc, zero_smul]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro m
    rw [Submodule.mem_sup]
    refine ⟨(↑hx.unit⁻¹ * B x m) • x, Submodule.mem_span_singleton.2 ⟨_, rfl⟩,
      m - (↑hx.unit⁻¹ * B x m) • x, fun n hn ↦ ?_, add_sub_cancel _ _⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hn
    rw [map_smulₛₗ, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul, smul_eq_mul,
      mul_right_comm, hu, one_mul, sub_self, mul_zero]

/-- The restriction of a unimodular symmetric form to the orthogonal complement of a vector of
unit value is unimodular. -/
theorem bijective_domRestrict₁₂_orthogonalBilin_span_singleton (hB : B.IsSymm)
    (hu : Function.Bijective B) {x : M} (hx : IsUnit (B x x)) :
    Function.Bijective
      (B.domRestrict₁₂ ((R ∙ x).orthogonalBilin B) ((R ∙ x).orthogonalBilin B)) := by
  set N := (R ∙ x).orthogonalBilin B
  have h := isCompl_span_singleton_orthogonalBilin_of_isUnit hx
  have hxN : ∀ y ∈ N, B y x = 0 := fun y hy ↦ by
    rw [← hB.eq, hy x (Submodule.mem_span_singleton_self x), map_zero]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    have hy' : ∀ n ∈ N, B y n = 0 := fun n hn ↦ by
      simpa [domRestrict₁₂_apply] using LinearMap.congr_fun hy ⟨n, hn⟩
    have hy0 : B y = 0 := by
      ext m
      have hm : m ∈ (R ∙ x) ⊔ N := by rw [codisjoint_iff.1 h.codisjoint]; exact Submodule.mem_top
      obtain ⟨a, ha, n, hn, rfl⟩ := Submodule.mem_sup.1 hm
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [LinearMap.zero_apply, map_add, map_smul, hy' n hn, hxN y y.2, smul_zero, add_zero]
    exact Subtype.ext (hu.1 (hy0.trans (map_zero B).symm))
  · intro φ
    obtain ⟨y, hy⟩ := hu.2 (φ ∘ₗ N.projectionOnto (R ∙ x) h.symm)
    have hyN : y ∈ N := fun n hn ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hn
      rw [map_smulₛₗ, LinearMap.smul_apply, ← hB.eq, hy, LinearMap.comp_apply,
        Submodule.projectionOnto_apply_of_mem_right h.symm (Submodule.mem_span_singleton_self x),
        map_zero, map_zero, smul_zero]
    refine ⟨⟨y, hyN⟩, LinearMap.ext fun n ↦ ?_⟩
    rw [domRestrict₁₂_apply, hy, LinearMap.comp_apply, Submodule.projectionOnto_apply_left]

/-- An isotropic vector `x` paired to `1` with some `y` yields a vector of value `1`,
namely `y + t • x` with `t = ⅟2 * (1 - B y y)`. -/
theorem exists_apply_self_eq_one_of_apply_eq_one [Invertible (2 : R)] (hB : B.IsSymm) {x y : M}
    (hx : B x x = 0) (hxy : B x y = 1) : ∃ z, B z z = 1 := by
  have hyx : B y x = 1 := by rw [← hB.eq, hxy, map_one]
  have hσ2 : σ (⅟(2 : R)) = ⅟(2 : R) := by
    have h1 : σ (⅟(2 : R)) * 2 = 1 :=
      calc σ (⅟(2 : R)) * 2 = σ (⅟(2 : R) * 2) := by rw [map_mul, map_ofNat]
        _ = 1 := by rw [invOf_mul_self, map_one]
    calc σ (⅟(2 : R)) = σ (⅟(2 : R)) * 2 * ⅟(2 : R) := by
          rw [mul_assoc, mul_invOf_self, mul_one]
      _ = ⅟(2 : R) := by rw [h1, one_mul]
  have hσt : σ (⅟2 * (1 - B y y)) = ⅟2 * (1 - B y y) := by
    rw [map_mul, hσ2, map_sub, map_one, hB.eq]
  refine ⟨y + (⅟2 * (1 - B y y)) • x, ?_⟩
  have ht : B y y + (⅟2 * (1 - B y y) + ⅟2 * (1 - B y y)) = 1 := by
    rw [← two_mul, ← mul_assoc, mul_invOf_self, one_mul, add_sub_cancel]
  simpa [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul,
    hx, hxy, hyx, hσt, add_assoc] using ht

/-- For a unimodular form, every basis vector is paired to `1` with some vector. -/
theorem exists_apply_eq_one_of_bijective (hu : Function.Bijective B) {ι : Type*}
    (b : Basis ι R M) (i : ι) : ∃ y, B y (b i) = 1 := by
  obtain ⟨y, hy⟩ := hu.2 (b.coord i)
  exact ⟨y, by rw [hy, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]⟩

end LinearMap
