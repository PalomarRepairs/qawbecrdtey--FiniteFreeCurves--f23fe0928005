module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import ToMathlib.Algebra.Module.SpanRank
public import ToMathlib.RingTheory.KrullDimension.Maximal
public import ToMathlib.RingTheory.TensorProduct.DualNumber
public import ToMathlib.RingTheory.TensorProduct.PointIdeal

@[expose] public section

/-!
# The local model of a universal section vanishing on a universal divisor

Destined for a new file `Mathlib/RingTheory/TensorProduct/UniversalSection.lean`, above
`Mathlib/RingTheory/TensorProduct/PointIdeal.lean`, `Mathlib/Algebra/MvPolynomial/Eval.lean`,
`Mathlib/LinearAlgebra/TensorProduct/Basis.lean`, `Mathlib/Algebra/Module/SpanRank.lean`,
`Mathlib/RingTheory/TensorProduct/DualNumber.lean` and
`Mathlib/RingTheory/KrullDimension/Maximal.lean`. Being a new file it costs no import of an existing
one.

Let `O` be a `k`-algebra with a finite-dimensional space `V` of functions `φ : V → O`, and let
`xᵢ : O →ₐ[k] S` be points with multiplicities `eᵢ`, whose universal divisor
`Q = (S ⊗[k] O) ⧸ ∏ (pointIdeal xᵢ) ^ eᵢ` is **free** over `S`, with a basis `b` of size `m`. Over
the polynomial ring `S[Xⱼ]`, one variable for each vector of a basis `β` of `V`, the **universal
section** `u = ∑ Xⱼ ⊗ βⱼ` evaluates on the universal divisor to an element of the free module
`S[Xⱼ] ⊗[S] Q`, whose `m` coordinates cut out the locus where the section vanishes on the divisor:

* `Algebra.TensorProduct.universalSection`, `Algebra.TensorProduct.universalBasis`,
  `Algebra.TensorProduct.sectionIdeal`: the section, the base-changed basis of the universal
  divisor, and the ideal of the `m` coordinates.
* `Algebra.TensorProduct.chartIdeal`: the ideal of the affine chart `λ(u) = 1` for a functional
  `λ` on `V`, one more equation, which removes the scaling of the section.
* `Algebra.TensorProduct.sectionIdeal_le_ker_iff` and `chartIdeal_le_ker_iff`: **the points of the
  model**. For any `k`-algebra `T` and `T`-point `ζ` of `S[Xⱼ]`, the ideal of the coordinates is
  killed by `ζ` exactly when the section `∑ ζ(Xⱼ) ⊗ φ(βⱼ)` lies in the product of the powers of
  the ideals of the `T`-points `ζ ∘ xᵢ` of `O` — the universal divisor at `ζ`. Since `T` is
  arbitrary this reads both the `k`-points and the first-order points of the model; at a
  first-order point the section is `1 ⊗ φ(v) + ε ⊗ φ(η)`
  (`Algebra.TensorProduct.sum_apply_X_tmul_eq_of_fstHom_comp_eq`), which is the shape the σ-lemma
  decodes.
* `Algebra.TensorProduct.incidenceIdeal` and
  `Algebra.TensorProduct.exists_mem_minimalPrimes_le_and_le_ringKrullDim_quotient_incidenceIdeal`:
  **the dimension count.** For two such conditions with `m₁`, `m₂` coordinates, the incidence
  ideal has at most `m₁ + m₂ + 2` generators, so through any `k`-point of its zero locus passes
  a component of dimension at least `dim S + #variables - (m₁ + m₂ + 2)` (Krull's bound at a
  maximal ideal of a finitely generated domain,
  `Ideal.exists_mem_minimalPrimes_le_and_le_ringKrullDim_quotient`).
-/

open TensorProduct

namespace Algebra.TensorProduct

variable {k O S : Type*} [Field k] [CommRing O] [Algebra k O] [CommRing S] [Algebra k S]
  {ι : Type*} [Fintype ι] (x : ι → (O →ₐ[k] S)) (e : ι → ℕ)
  {V : Type*} [AddCommGroup V] [Module k V] (φ : V →ₗ[k] O)
  {τ : Type*} [Fintype τ] (β : Module.Basis τ k V) {π : Type*} (σ : τ → π)

/-- The points `xᵢ` read over the polynomial ring `S[Xⱼ]`: the constant family. -/
noncomputable def polyPoint (i : ι) : O →ₐ[k] MvPolynomial π S :=
  (IsScalarTower.toAlgHom k S (MvPolynomial π S)).comp (x i)

/-- **The universal section** `∑ⱼ X (σ j) ⊗ βⱼ` of `V` over the polynomial ring, one variable
`X (σ j)` for each vector of the basis `β`. -/
noncomputable def universalSection : MvPolynomial π S ⊗[k] V :=
  ∑ j, MvPolynomial.X (σ j) ⊗ₜ β j

variable {m : ℕ} (b : Module.Basis (Fin m) S ((S ⊗[k] O) ⧸ ∏ i, pointIdeal (x i) ^ e i))

/-- The basis of the universal divisor over the polynomial ring, base-changed from the basis `b`
over `S` through the fibre identification `quotientProdPowPointIdealBaseChangeEquiv`. -/
noncomputable def universalBasis :
    Module.Basis (Fin m) (MvPolynomial π S)
      ((MvPolynomial π S ⊗[k] O) ⧸ ∏ i, pointIdeal (polyPoint x (π := π) i) ^ e i) :=
  (b.baseChange (MvPolynomial π S)).map
    (quotientProdPowPointIdealBaseChangeEquiv Finset.univ x e (T := MvPolynomial π S)).toLinearEquiv

/-- **The ideal of the coordinates of the universal section** on the universal divisor, in the
basis `b`: the locus of the polynomial ring where the section vanishes on the divisor. -/
noncomputable def sectionIdeal : Ideal (MvPolynomial π S) :=
  Ideal.span (Set.range fun l ↦ (universalBasis x e b (π := π)).coord l
    (evalDivisor φ (polyPoint x) e (universalSection β σ)))

variable (S) in
/-- The ideal of the affine chart `λ(u) = 1` of the universal section, for a functional `λ` on
`V`. -/
noncomputable def chartIdeal (lam : Module.Dual k V) : Ideal (MvPolynomial π S) :=
  Ideal.span {∑ j, MvPolynomial.C (algebraMap k S (lam (β j))) * MvPolynomial.X (σ j) - 1}

theorem sectionIdeal_fg : Submodule.FG (sectionIdeal x e φ β σ b) :=
  Submodule.fg_span (Set.finite_range _)

theorem chartIdeal_fg (lam : Module.Dual k V) : Submodule.FG (chartIdeal S β σ lam) :=
  Submodule.fg_span_singleton _

/-- The coordinate ideal needs at most `m` generators, the rank of the universal divisor. -/
theorem spanFinrank_sectionIdeal_le : (sectionIdeal x e φ β σ b).spanFinrank ≤ m :=
  Submodule.spanFinrank_span_range_le _

theorem spanFinrank_chartIdeal_le (lam : Module.Dual k V) :
    (chartIdeal S β σ lam).spanFinrank ≤ 1 :=
  (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton _)).trans (by simp)

/-! ### The points of the model -/

section Points

variable {T : Type*} [CommRing T] [Algebra k T]

/-- The chart ideal is killed by a `T`-point `ζ` exactly when `λ` of the section at `ζ` is one. -/
theorem chartIdeal_le_ker_iff (lam : Module.Dual k V) (ζ : MvPolynomial π S →ₐ[k] T) :
    chartIdeal S β σ lam ≤ RingHom.ker ζ ↔
      ∑ j, algebraMap k T (lam (β j)) * ζ (MvPolynomial.X (σ j)) = 1 := by
  rw [chartIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, map_one, map_sum,
    sub_eq_zero]
  refine Eq.congr_left (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_mul, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]

/-- **The points of the model.** The coordinates of the universal section are killed by a
`T`-point `ζ` of the polynomial ring exactly when the section at `ζ`, `∑ ζ(Xⱼ) ⊗ φ(βⱼ)`, lies in
the universal divisor at `ζ`, the product of the powers of the ideals of the `T`-points `ζ ∘ xᵢ`.
The coordinates are read in the fibre `T ⊗ Q`, where the base-changed basis is still a basis. -/
theorem sectionIdeal_le_ker_iff (ζ : MvPolynomial π S →ₐ[k] T) :
    sectionIdeal x e φ β σ b ≤ RingHom.ker ζ ↔
      (∑ j, ζ (MvPolynomial.X (σ j)) ⊗ₜ[k] φ (β j) : T ⊗[k] O) ∈
        ∏ i, pointIdeal (ζ.comp (polyPoint x i)) ^ e i := by
  set R' := MvPolynomial π S
  let _ : Algebra R' T := ζ.toRingHom.toAlgebra
  have : IsScalarTower k R' T := IsScalarTower.of_algebraMap_eq fun c ↦ (ζ.commutes c).symm
  have hz : IsScalarTower.toAlgHom k R' T = ζ := AlgHom.ext fun _ ↦ rfl
  set q := evalDivisor φ (polyPoint x) e (universalSection β σ)
  set b' := universalBasis x e b (π := π)
  set E := quotientProdPowPointIdealBaseChangeEquiv Finset.univ (polyPoint x (π := π)) e (T := T)
    with hE
  -- `sectionIdeal ≤ ker ζ` says the coordinates of `q` vanish at `ζ`
  have h1 : sectionIdeal x e φ β σ b ≤ RingHom.ker ζ ↔ ∀ l, ζ (b'.coord l q) = 0 := by
    rw [sectionIdeal, Ideal.span_le]
    constructor
    · intro h l; exact h ⟨l, rfl⟩
    · rintro h _ ⟨l, rfl⟩; exact h l
  -- which says `1 ⊗ q = 0` in the fibre `T ⊗[R'] Q`
  have h2 : (∀ l, ζ (b'.coord l q) = 0) ↔ (1 : T) ⊗ₜ[R'] q = 0 := by
    have hq : (1 : T) ⊗ₜ[R'] q = ∑ l, ζ (b'.coord l q) • (b'.baseChange T l) := by
      conv_lhs => rw [← b'.sum_repr q]
      rw [tmul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Module.Basis.baseChange_apply, tmul_smul, Module.Basis.coord_apply,
        ← algebraMap_smul T (b'.repr q l) ((1 : T) ⊗ₜ[R'] b' l)]
      rfl
    rw [hq]
    constructor
    · intro h
      exact Finset.sum_eq_zero fun l _ ↦ by rw [h l, zero_smul]
    · intro h l
      exact (Fintype.linearIndependent_iff.1 (b'.baseChange T).linearIndependent)
        (fun l ↦ ζ (b'.coord l q)) h l
  -- and `1 ⊗ q` is the section at `ζ` on the divisor at `ζ`
  have h3 : E ((1 : T) ⊗ₜ[R'] q) =
      Ideal.Quotient.mk _ (∑ j, ζ (MvPolynomial.X (σ j)) ⊗ₜ[k] φ (β j)) := by
    have hq : q = ∑ j, (MvPolynomial.X (σ j) : R') •
        Ideal.Quotient.mk (∏ i, pointIdeal (polyPoint x i) ^ e i) ((1 : R') ⊗ₜ[k] φ (β j)) := by
      simp only [q, universalSection]
      rw [map_sum (evalDivisor φ (polyPoint x) e)]
      exact Finset.sum_congr rfl fun j _ ↦ evalDivisor_tmul _ _ _ _ _
    rw [hq, tmul_sum, map_sum E, map_sum (Ideal.Quotient.mk _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tmul_smul, ← algebraMap_smul T (MvPolynomial.X (σ j))
      ((1 : T) ⊗ₜ[R'] Ideal.Quotient.mk (∏ i, pointIdeal (polyPoint x i) ^ e i)
        ((1 : R') ⊗ₜ[k] φ (β j))), smul_tmul', Algebra.smul_def, mul_one,
      hE, quotientProdPowPointIdealBaseChangeEquiv_tmul_mk,
      Algebra.TensorProduct.cancelBaseChange_tmul]
    simp only [one_smul, Algebra.algebraMap_self, RingHom.id_apply]
    rfl
  have h4 : (1 : T) ⊗ₜ[R'] q = 0 ↔ E ((1 : T) ⊗ₜ[R'] q) = 0 :=
    ⟨fun h ↦ by rw [h, map_zero], fun h ↦ E.injective (by rw [h, map_zero])⟩
  rw [h1, h2, h4, h3, Ideal.Quotient.eq_zero_iff_mem, hz]

/-- **The universal section at a `k`-point** `z : S[Xⱼ] →ₐ[k] k` is `1 ⊗ φ(v)` for the section
`v = ∑ z(Xⱼ) βⱼ` of `V` at `z`. -/
theorem sum_apply_X_tmul_eq_of_field (z : MvPolynomial π S →ₐ[k] k) :
    (∑ j, z (MvPolynomial.X (σ j)) ⊗ₜ[k] φ (β j) : k ⊗[k] O) =
      (1 : k) ⊗ₜ[k] φ (∑ j, z (MvPolynomial.X (σ j)) • β j) := by
  rw [map_sum, tmul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- **The universal section at a first-order point**: for `ζ : S[Xⱼ] →ₐ[k] k[ε]` reducing to the
`k`-point `z`, the section at `ζ` is `1 ⊗ φ(v) + ε ⊗ φ(η)`, where `v = ∑ z(Xⱼ) βⱼ` is the section
at `z` and `η = ∑ snd(ζ(Xⱼ)) βⱼ` its first-order variation. -/
theorem sum_apply_X_tmul_eq_of_fstHom_comp_eq {z : MvPolynomial π S →ₐ[k] k}
    {ζ : MvPolynomial π S →ₐ[k] DualNumber k}
    (hζ : (TrivSqZeroExt.fstHom k k k).comp ζ = z) :
    (∑ j, ζ (MvPolynomial.X (σ j)) ⊗ₜ[k] φ (β j) : DualNumber k ⊗[k] O) =
      (1 : DualNumber k) ⊗ₜ[k] φ (∑ j, z (MvPolynomial.X (σ j)) • β j) +
        DualNumber.eps ⊗ₜ[k] φ (∑ j, (ζ (MvPolynomial.X (σ j))).snd • β j) := by
  rw [map_sum, map_sum, tmul_sum, tmul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfst : (ζ (MvPolynomial.X (σ j))).fst = z (MvPolynomial.X (σ j)) := AlgHom.congr_fun hζ _
  conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (ζ (MvPolynomial.X (σ j)))]
  rw [hfst, DualNumber.inl_add_inr_tmul, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]

end Points

/-! ### Two conditions, and the dimension count -/

section Incidence

variable (e₁ e₂ : ι → ℕ) (σ₁ σ₂ : τ → π) {m₁ m₂ : ℕ}
  (b₁ : Module.Basis (Fin m₁) S ((S ⊗[k] O) ⧸ ∏ i, pointIdeal (x i) ^ e₁ i))
  (b₂ : Module.Basis (Fin m₂) S ((S ⊗[k] O) ⧸ ∏ i, pointIdeal (x i) ^ e₂ i))
  (lam₁ lam₂ : Module.Dual k V)

/-- **The incidence ideal** of two conditions: the universal section of the variables `σ₁`,
normalised by `λ₁`, vanishes on the divisor `∑ e₁ᵢ [xᵢ]`, and that of the variables `σ₂`,
normalised by `λ₂`, on `∑ e₂ᵢ [xᵢ]`. -/
noncomputable def incidenceIdeal : Ideal (MvPolynomial π S) :=
  sectionIdeal x e₁ φ β σ₁ b₁ ⊔ chartIdeal S β σ₁ lam₁ ⊔
    (sectionIdeal x e₂ φ β σ₂ b₂ ⊔ chartIdeal S β σ₂ lam₂)

theorem incidenceIdeal_fg : Submodule.FG (incidenceIdeal x φ β e₁ e₂ σ₁ σ₂ b₁ b₂ lam₁ lam₂) :=
  ((sectionIdeal_fg _ _ _ _ _ _).sup (chartIdeal_fg _ _ _)).sup
    ((sectionIdeal_fg _ _ _ _ _ _).sup (chartIdeal_fg _ _ _))

/-- The incidence ideal needs at most `m₁ + m₂ + 2` generators. -/
theorem spanFinrank_incidenceIdeal_le :
    (incidenceIdeal x φ β e₁ e₂ σ₁ σ₂ b₁ b₂ lam₁ lam₂).spanFinrank ≤ m₁ + m₂ + 2 := by
  refine (Submodule.spanFinrank_sup_le_of_fg
    ((sectionIdeal_fg _ _ _ _ _ _).sup (chartIdeal_fg _ _ _))
    ((sectionIdeal_fg _ _ _ _ _ _).sup (chartIdeal_fg _ _ _))).trans ?_
  have h1 := (Submodule.spanFinrank_sup_le_of_fg (sectionIdeal_fg x e₁ φ β σ₁ b₁)
    (chartIdeal_fg β σ₁ lam₁)).trans (Nat.add_le_add (spanFinrank_sectionIdeal_le _ _ _ _ _ _)
    (spanFinrank_chartIdeal_le _ _ _))
  have h2 := (Submodule.spanFinrank_sup_le_of_fg (sectionIdeal_fg x e₂ φ β σ₂ b₂)
    (chartIdeal_fg β σ₂ lam₂)).trans (Nat.add_le_add (spanFinrank_sectionIdeal_le _ _ _ _ _ _)
    (spanFinrank_chartIdeal_le _ _ _))
  lia

/-- A `T`-point of the model lies on the incidence exactly when both sections at it, normalised,
vanish on their divisors. -/
theorem incidenceIdeal_le_ker_iff {T : Type*} [CommRing T] [Algebra k T]
    (ζ : MvPolynomial π S →ₐ[k] T) :
    incidenceIdeal x φ β e₁ e₂ σ₁ σ₂ b₁ b₂ lam₁ lam₂ ≤ RingHom.ker ζ ↔
      ((∑ j, ζ (MvPolynomial.X (σ₁ j)) ⊗ₜ[k] φ (β j) : T ⊗[k] O) ∈
          ∏ i, pointIdeal (ζ.comp (polyPoint x i)) ^ e₁ i ∧
        ∑ j, algebraMap k T (lam₁ (β j)) * ζ (MvPolynomial.X (σ₁ j)) = 1) ∧
      ((∑ j, ζ (MvPolynomial.X (σ₂ j)) ⊗ₜ[k] φ (β j) : T ⊗[k] O) ∈
          ∏ i, pointIdeal (ζ.comp (polyPoint x i)) ^ e₂ i ∧
        ∑ j, algebraMap k T (lam₂ (β j)) * ζ (MvPolynomial.X (σ₂ j)) = 1) := by
  rw [incidenceIdeal, sup_le_iff, sup_le_iff, sup_le_iff, sectionIdeal_le_ker_iff,
    sectionIdeal_le_ker_iff, chartIdeal_le_ker_iff, chartIdeal_le_ker_iff]

variable [IsDomain S] [Algebra.FiniteType k S] [Finite π]

/-- **The dimension count.** Through a `k`-point of the incidence of the model passes an
irreducible component of the incidence of dimension at least
`dim S + #variables - (m₁ + m₂ + 2)`: Krull's bound at a maximal ideal of the finitely generated
domain `S[Xⱼ]`, whose dimension is `dim S + #variables`. -/
theorem exists_mem_minimalPrimes_le_and_le_ringKrullDim_quotient_incidenceIdeal
    (z : MvPolynomial π S →ₐ[k] k)
    (hz : incidenceIdeal x φ β e₁ e₂ σ₁ σ₂ b₁ b₂ lam₁ lam₂ ≤ RingHom.ker z) :
    ∃ p ∈ (incidenceIdeal x φ β e₁ e₂ σ₁ σ₂ b₁ b₂ lam₁ lam₂).minimalPrimes, p ≤ RingHom.ker z ∧
      ringKrullDim S + Nat.card π ≤ ringKrullDim (MvPolynomial π S ⧸ p) + (m₁ + m₂ + 2 : ℕ) := by
  have : (RingHom.ker z).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective z fun c ↦ ⟨algebraMap k _ c, z.commutes c⟩
  have : IsNoetherianRing (MvPolynomial π S) := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨p, hp, hpz, hdim⟩ := Ideal.exists_mem_minimalPrimes_le_and_le_ringKrullDim_quotient
    (k := k) (incidenceIdeal x φ β e₁ e₂ σ₁ σ₂ b₁ b₂ lam₁ lam₂) (RingHom.ker z) hz
  refine ⟨p, hp, hpz, ?_⟩
  have hc : ((incidenceIdeal x φ β e₁ e₂ σ₁ σ₂ b₁ b₂ lam₁ lam₂).map
      (algebraMap (MvPolynomial π S) (Localization.AtPrime (RingHom.ker z)))).spanFinrank ≤
      m₁ + m₂ + 2 :=
    (Ideal.spanFinrank_map_le_of_fg _ (incidenceIdeal_fg _ _ _ _ _ _ _ _ _ _ _)).trans
      (spanFinrank_incidenceIdeal_le _ _ _ _ _ _ _ _ _ _ _)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite] at hdim
  have hc' : (((incidenceIdeal x φ β e₁ e₂ σ₁ σ₂ b₁ b₂ lam₁ lam₂).map
      (algebraMap (MvPolynomial π S) (Localization.AtPrime (RingHom.ker z)))).spanFinrank :
      WithBot ℕ∞) ≤ ((m₁ + m₂ + 2 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hc
  exact hdim.trans (add_le_add_right hc' _)

end Incidence

end Algebra.TensorProduct
