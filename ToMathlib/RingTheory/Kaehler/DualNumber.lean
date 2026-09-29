module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import ToMathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# First-order points, derivations, and the cotangent space at a point

Destined for a new file `Mathlib/RingTheory/Kaehler/DualNumber.lean`, above
`Mathlib/RingTheory/Kaehler/Basic.lean`, `Mathlib/Algebra/DualNumber.lean`,
`Mathlib/RingTheory/LocalRing/ResidueField/Ideal.lean` and `Mathlib/LinearAlgebra/Dual/Lemmas.lean`
(for `Module.subsingleton_tensorProduct_of_forall_linearMap_eq_zero`, from
`ToMathlib/LinearAlgebra/Dual/Lemmas.lean`). Being a new file it costs no import of an existing
one.

Let `B` be a `k`-algebra with a `k`-point `z : B →ₐ[k] k`. A **first-order point** of `Spec B` at
`z` is a `k`-algebra map `ζ : B →ₐ[k] k[ε]` reducing to `z` modulo `ε`; it is the same thing as a
`k`-derivation of `B` into the residue field at `z`, which is `B ⧸ ker z`:

* `DualNumber.pointOfDerivation` and `DualNumber.derivationOfPoint`: the two directions of that
  correspondence.
* `Derivation.exists_compDer_eq`: when `Ω[B⁄k]` is projective, derivations lift along surjective
  linear maps of their targets (`Module.projective_lifting_property` read through
  `KaehlerDifferential.linearMapEquivDerivation`).
* `DualNumber.exists_derivation_forall_eq_inl_add_inr_of_projective`: hence a first-order point at
  `z` is `z` moved along a **global** derivation `δ : B → B`, `ζ a = z a + ε z(δ a)`; and
  `DualNumber.exists_derivation_forall_mem_forall_eq` (and its indexed form
  `exists_derivation_forall_eq_inl_add_inr_of_forall_eq`), one derivation with prescribed
  first-order values at finitely many points — a function equal to `1` at one point and `0` at
  the others (`DualNumber.exists_apply_eq_one_and_forall_apply_eq_zero`) glues the local ones.
* `subsingleton_residueField_tensorProduct_kaehler_of_forall_algHom_eq`: **the cotangent space
  of `B` over `A` at the point `z` vanishes** as soon as every first-order point of `B` at `z`
  that is constant on `A` is the constant point. This is the form in which a rigidity
  computation feeds the dominance criterion
  `injective_algebraMap_of_subsingleton_residueField_tensorProduct_kaehler`.
-/

open TensorProduct
open scoped DualNumber

/-- **Derivations lift along surjections of their targets when the differentials are
projective**: for `f : M → N` surjective and `D : A → N` a derivation there is a derivation
`δ : A → M` with `f ∘ δ = D`. -/
theorem Derivation.exists_compDer_eq {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [AddCommGroup N] [Module R N]
    [Module A N] [IsScalarTower R A N] [Module.Projective A Ω[A⁄R]] (f : M →ₗ[A] N)
    (hf : Function.Surjective f) (D : Derivation R A N) :
    ∃ δ : Derivation R A M, f.compDer δ = D := by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f D.liftKaehlerDifferential hf
  refine ⟨h.compDer (KaehlerDifferential.D R A), ?_⟩
  rw [← D.liftKaehlerDifferential_comp, ← hh]
  rfl

namespace DualNumber

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

/-! ### First-order points at a `k`-point are derivations into its residue field -/

/-- The first-order point `b ↦ z b + ε D b` of a derivation `D` into the residue field `B ⧸ ker z`
at the `k`-point `z`. -/
noncomputable def pointOfDerivation (z : B →ₐ[k] k) (D : Derivation k B (B ⧸ RingHom.ker z)) :
    B →ₐ[k] k[ε] where
  toFun b := TrivSqZeroExt.inl (z b) + TrivSqZeroExt.inr (Ideal.kerLiftAlg z (D b))
  map_one' := by simp
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, Derivation.leibniz, map_add]
      have h : ∀ (c : B) (q : B ⧸ RingHom.ker z), Ideal.kerLiftAlg z (c • q) =
          z c * Ideal.kerLiftAlg z q := fun c q ↦ by
        rw [Algebra.smul_def, map_mul, Ideal.Quotient.algebraMap_eq, Ideal.kerLiftAlg_mk]
      rw [h, h]
      ring
  map_zero' := by simp
  map_add' a b := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [add_add_add_comm]
  commutes' c := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

@[simp]
theorem pointOfDerivation_apply (z : B →ₐ[k] k) (D : Derivation k B (B ⧸ RingHom.ker z)) (b : B) :
    pointOfDerivation z D b =
      TrivSqZeroExt.inl (z b) + TrivSqZeroExt.inr (Ideal.kerLiftAlg z (D b)) :=
  rfl

theorem fstHom_comp_pointOfDerivation (z : B →ₐ[k] k) (D : Derivation k B (B ⧸ RingHom.ker z)) :
    (TrivSqZeroExt.fstHom k k k).comp (pointOfDerivation z D) = z := by
  ext b; simp

/-- The derivation `b ↦ snd (ζ b)` into the residue field at `z` of a first-order point `ζ`
reducing to `z`. -/
noncomputable def derivationOfPoint {z : B →ₐ[k] k} {ζ : B →ₐ[k] k[ε]}
    (hζ : (TrivSqZeroExt.fstHom k k k).comp ζ = z) : Derivation k B (B ⧸ RingHom.ker z) :=
  Derivation.mk' (Algebra.linearMap k (B ⧸ RingHom.ker z) ∘ₗ TrivSqZeroExt.sndHom k k ∘ₗ
    ζ.toLinearMap) fun a b ↦ by
    have hfst : ∀ c, (ζ c).fst = z c := fun c ↦ AlgHom.congr_fun hζ c
    have h : ∀ (c : B) (q : k), c • algebraMap k (B ⧸ RingHom.ker z) q =
        algebraMap k _ (z c * q) := fun c q ↦ by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul, ← Ideal.Quotient.algebraMap_eq,
        ← Ideal.Quotient.mk_algebraMap]
      congr 1
      refine Ideal.Quotient.eq.2 ?_
      simp [RingHom.mem_ker]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, TrivSqZeroExt.sndHom_apply,
      Algebra.linearMap_apply, map_mul, DualNumber.snd_mul, hfst, h, map_add]
    ring_nf

theorem derivationOfPoint_apply {z : B →ₐ[k] k} {ζ : B →ₐ[k] k[ε]}
    (hζ : (TrivSqZeroExt.fstHom k k k).comp ζ = z) (b : B) :
    derivationOfPoint hζ b = algebraMap k _ (ζ b).snd :=
  rfl

/-! ### First-order points as global derivations, when the differentials are projective -/

/-- **A first-order point at `x` is `x` moved along a global derivation**, when `Ω[B⁄k]` is
projective: for `ζ : B →ₐ[k] k[ε]` reducing to `x` there is `δ : Derivation k B B` with
`ζ a = x a + ε x(δ a)`. -/
theorem exists_derivation_forall_eq_inl_add_inr_of_projective [Module.Projective B Ω[B⁄k]]
    {x : B →ₐ[k] k} {ζ : B →ₐ[k] k[ε]} (hζ : (TrivSqZeroExt.fstHom k k k).comp ζ = x) :
    ∃ δ : Derivation k B B, ∀ a, ζ a = TrivSqZeroExt.inl (x a) + TrivSqZeroExt.inr (x (δ a)) := by
  obtain ⟨δ, hδ⟩ := Derivation.exists_compDer_eq (RingHom.ker x).mkQ
    (Submodule.mkQ_surjective _) (derivationOfPoint hζ)
  refine ⟨δ, fun a ↦ ?_⟩
  have h := congrArg (Ideal.kerLiftAlg x) (Derivation.congr_fun hδ a)
  change Ideal.kerLiftAlg x (Ideal.Quotient.mk _ (δ a)) =
    Ideal.kerLiftAlg x (algebraMap k _ (ζ a).snd) at h
  rw [Ideal.kerLiftAlg_mk, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h
  have hfst : (ζ a).fst = x a := AlgHom.congr_fun hζ a
  rw [h, ← hfst]
  exact (TrivSqZeroExt.inl_fst_add_inr_snd_eq (ζ a)).symm

/-- A function equal to `1` at a `k`-point `x` and to `0` at the other points of a finite set. -/
theorem exists_apply_eq_one_and_forall_apply_eq_zero (P : Finset (B →ₐ[k] k)) {x : B →ₐ[k] k} :
    ∃ u : B, x u = 1 ∧ ∀ y ∈ P, y ≠ x → y u = 0 := by
  classical
  -- for each `y ≠ x` a function vanishing at `y` and equal to `1` at `x`
  have key : ∀ y : B →ₐ[k] k, y ≠ x → ∃ v : B, x v = 1 ∧ y v = 0 := fun y hy ↦ by
    obtain ⟨a, ha⟩ : ∃ a, x a ≠ y a := by
      by_contra h
      push Not at h
      exact hy (AlgHom.ext fun a ↦ (h a).symm)
    refine ⟨algebraMap k B (x a - y a)⁻¹ * (a - algebraMap k B (y a)), ?_, ?_⟩
    · rw [map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, RingHom.id_apply, inv_mul_cancel₀ (sub_ne_zero.2 ha)]
    · simp
  choose! v hv1 hv0 using key
  refine ⟨∏ y ∈ P.erase x, v y, ?_, fun y hy hyx ↦ ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun y hy ↦ hv1 y (Finset.ne_of_mem_erase hy)
  · rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hyx, hy⟩) (hv0 y hyx)

/-- **One derivation with prescribed first-order values at finitely many points**: for
`k`-points `x ∈ P` and first-order points `v x` at them, some `δ : Derivation k B B` has
`v x a = x a + ε x(δ a)` for every `x ∈ P`, when `Ω[B⁄k]` is projective. -/
theorem exists_derivation_forall_mem_forall_eq [Module.Projective B Ω[B⁄k]]
    (P : Finset (B →ₐ[k] k)) (v : (B →ₐ[k] k) → (B →ₐ[k] k[ε]))
    (hv : ∀ x ∈ P, (TrivSqZeroExt.fstHom k k k).comp (v x) = x) :
    ∃ δ : Derivation k B B, ∀ x ∈ P, ∀ a,
      v x a = TrivSqZeroExt.inl (x a) + TrivSqZeroExt.inr (x (δ a)) := by
  classical
  have h1 : ∀ x, x ∈ P → ∃ δ : Derivation k B B, ∀ a,
      v x a = TrivSqZeroExt.inl (x a) + TrivSqZeroExt.inr (x (δ a)) := fun x hx ↦
    exists_derivation_forall_eq_inl_add_inr_of_projective (hv x hx)
  choose! δ hδ using h1
  choose! u hu1 hu0 using fun x : B →ₐ[k] k ↦
    exists_apply_eq_one_and_forall_apply_eq_zero P (x := x)
  refine ⟨∑ x ∈ P, u x • δ x, fun x hx a ↦ ?_⟩
  rw [hδ x hx a]
  congr 2
  have hsum : (∑ y ∈ P, u y • δ y) a = ∑ y ∈ P, u y * δ y a := by
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun y _ ↦ by simp [Derivation.coe_smul_linearMap]
  rw [hsum, map_sum, Finset.sum_eq_single x (fun y hy hyx ↦ by rw [map_mul, hu0 y x hx hyx.symm,
    zero_mul]) (fun hx' ↦ (hx' hx).elim), map_mul, hu1 x, one_mul]

/-- One derivation with prescribed first-order values at an indexed family of points, when
coinciding points carry the same first-order point. -/
theorem exists_derivation_forall_eq_inl_add_inr_of_forall_eq [Module.Projective B Ω[B⁄k]]
    {ι : Type*} [Finite ι] (x : ι → (B →ₐ[k] k)) (ζ : ι → (B →ₐ[k] k[ε]))
    (hζ : ∀ i, (TrivSqZeroExt.fstHom k k k).comp (ζ i) = x i)
    (hcons : ∀ i i', x i = x i' → ζ i = ζ i') :
    ∃ δ : Derivation k B B, ∀ i a,
      ζ i a = TrivSqZeroExt.inl (x i a) + TrivSqZeroExt.inr (x i (δ a)) := by
  classical
  cases nonempty_fintype ι
  let v : (B →ₐ[k] k) → (B →ₐ[k] k[ε]) := fun y ↦
    if h : ∃ i, x i = y then ζ (Classical.choose h) else (Algebra.ofId k k[ε]).comp y
  have hv : ∀ i, v (x i) = ζ i := fun i ↦ by
    have h : ∃ i', x i' = x i := ⟨i, rfl⟩
    simp only [v, dite_eq_left h]
    exact hcons _ _ (Classical.choose_spec h)
  obtain ⟨δ, hδ⟩ := exists_derivation_forall_mem_forall_eq (Finset.univ.image x) v
    (fun y hy ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      rw [hv]; exact hζ i)
  exact ⟨δ, fun i a ↦ by
    rw [← hv i]; exact hδ (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i)) a⟩

end DualNumber

/-! ### The cotangent space at a point vanishes when first-order points are rigid -/

/-- **The cotangent space of `B` over `A` at the `k`-point `z` vanishes** as soon as every
first-order point of `B` at `z` that is constant on `A` is the constant point. A derivation
`D : B → B ⧸ ker z` over `A` gives the first-order point `b ↦ z b + ε D b`, constant on `A`, so
`D = 0`; hence every `B`-linear map `Ω[B⁄A] → B ⧸ ker z` vanishes, so `(B ⧸ ker z) ⊗[B] Ω[B⁄A]`
does, and `B ⧸ ker z` is the residue field at `z`. -/
theorem subsingleton_residueField_tensorProduct_kaehler_of_forall_algHom_eq
    {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (z : B →ₐ[k] k) [(RingHom.ker z).IsPrime]
    (h : ∀ ζ : B →ₐ[k] k[ε], (TrivSqZeroExt.fstHom k k k).comp ζ = z →
      ζ.comp (IsScalarTower.toAlgHom k A B) =
        ((Algebra.ofId k k[ε]).comp z).comp (IsScalarTower.toAlgHom k A B) →
      ζ = (Algebra.ofId k k[ε]).comp z) :
    Subsingleton ((RingHom.ker z).ResidueField ⊗[B] Ω[B⁄A]) := by
  set 𝔪 := RingHom.ker z
  have hsurj : Function.Surjective z := fun c ↦ ⟨algebraMap k B c, z.commutes c⟩
  have : 𝔪.IsMaximal := RingHom.ker_isMaximal_of_surjective z hsurj
  -- every `A`-derivation into the residue field at `z` vanishes
  have hD : ∀ D : Derivation A B (B ⧸ 𝔪), D = 0 := fun D ↦ by
    have hζ := h (DualNumber.pointOfDerivation z (D.restrictScalars k))
      (by ext b; simp) (by
        refine AlgHom.ext fun a ↦ TrivSqZeroExt.ext ?_ ?_ <;>
        simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
          DualNumber.pointOfDerivation_apply, Derivation.restrictScalars_apply,
          Derivation.map_algebraMap, map_zero, TrivSqZeroExt.inr_zero, add_zero,
          Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl])
    refine Derivation.ext fun b ↦ ?_
    have := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hζ b)
    simp only [DualNumber.pointOfDerivation_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add, AlgHom.comp_apply, Algebra.ofId_apply,
      TrivSqZeroExt.algebraMap_eq_inl, Derivation.restrictScalars_apply, Derivation.zero_apply]
      at this ⊢
    exact (Ideal.kerLiftAlg_injective z) (by rw [this, map_zero])
  -- hence every `B`-linear map `Ω → B ⧸ 𝔪` vanishes
  have hf : ∀ f : Ω[B⁄A] →ₗ[B] (B ⧸ 𝔪), f = 0 := fun f ↦
    (KaehlerDifferential.linearMapEquivDerivation A B).map_eq_zero_iff.1
      (hD ((KaehlerDifferential.linearMapEquivDerivation A B) f))
  let _ := Ideal.Quotient.field 𝔪
  have h1 : Subsingleton ((B ⧸ 𝔪) ⊗[B] Ω[B⁄A]) :=
    Module.subsingleton_tensorProduct_of_forall_linearMap_eq_zero hf
  let e : (B ⧸ 𝔪) ≃ₐ[B] 𝔪.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom B (B ⧸ 𝔪) 𝔪.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField 𝔪)
  exact (TensorProduct.congr e.toLinearEquiv
    (LinearEquiv.refl B Ω[B⁄A])).symm.injective.subsingleton
