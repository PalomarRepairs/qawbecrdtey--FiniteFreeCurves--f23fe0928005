module

public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.NoetherNormalization
public import ToMathlib.NumberTheory.FunctionField.Chart
public import ToMathlib.NumberTheory.FunctionField.Defs
public import ToMathlib.RingTheory.KrullDimension.Integral

@[expose] public section

/-!
# Affine curves are charts

Destined for a new file `Mathlib/NumberTheory/FunctionField/Affine.lean`, above
`Mathlib/NumberTheory/FunctionField/Chart.lean` and `.../Defs.lean`. Being a new file it costs no
import of an existing one; it needs Noether normalization and the Krull dimension of a field and
of a polynomial ring, which the function-field files do not otherwise use.

A Dedekind domain `R` of finite type over a field `k` and not itself a field is *the* affine
coordinate ring of a curve: its fraction field `F` is an algebraic function field of one variable
over `k`, and `R` is the chart `FunctionField.chart k t` of a suitable `t`. This is the converse
of `FunctionField.isDedekindDomain_chart`, and it is what lets a statement about the places of
`F/k` be read as a statement about `Spec R`.

* `FunctionField.exists_algHom_mvPolynomial_fin_one`: Noether normalization in the form the
  dimension forces — `R` is finite over a polynomial ring in exactly **one** variable. Two
  variables would make `ringKrullDim R = 2`, which `Ring.KrullDimLE 1 R` forbids; none would make
  `R` a field.
* `FunctionField.exists_chart_eq_range`: the resulting `t`, seen in `F`, is transcendental, `F`
  is finite over `k(t)`, and the image of `R` in `F` is exactly `chart k t`.
* `FunctionField.isFunctionField_of_not_isField`: hence `F` is a function field of one variable
  over `k` (in characteristic zero, where the separating element comes for free).

The dimension theory used is `MvPolynomial.ringKrullDim_of_isNoetherianRing` and the invariance
of the Krull dimension along an injective integral extension (`ringKrullDim_eq_of_isIntegral`,
`Mathlib/RingTheory/KrullDimension/Integral.lean`); nothing about transcendence degree.
-/

open IntermediateField

namespace FunctionField

variable (k : Type*) {R F : Type*} [Field k] [CommRing R] [IsDedekindDomain R] [Algebra k R]
  [Algebra.FiniteType k R] [Field F] [Algebra R F] [IsFractionRing R F] [Algebra k F]
  [IsScalarTower k R F]

open MvPolynomial in
/-- **Noether normalization for an affine curve**: a Dedekind domain of finite type over a field,
and not itself a field, is finite over a polynomial ring in one variable. The number of variables
is at most one because Krull dimension is unchanged by an integral extension
(`ringKrullDim_eq_of_isIntegral`), and at least one because a domain integral over a field is a
field. -/
theorem exists_algHom_mvPolynomial_fin_one (hR : ¬ IsField R) :
    ∃ g : MvPolynomial (Fin 1) k →ₐ[k] R, Function.Injective g ∧ g.Finite := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  let _ : Algebra (MvPolynomial (Fin s) k) R := g.toRingHom.toAlgebra
  have hmap : algebraMap (MvPolynomial (Fin s) k) R = g.toRingHom := RingHom.algebraMap_toAlgebra _
  have : IsScalarTower k (MvPolynomial (Fin s) k) R :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by rw [hmap]; exact (g.commutes c).symm
  have : Module.Finite (MvPolynomial (Fin s) k) R := hfin
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) R := Algebra.IsIntegral.of_finite _ _
  have hinj' : Function.Injective (algebraMap (MvPolynomial (Fin s) k) R) := by
    rw [hmap]; exact hinj
  have : FaithfulSMul (MvPolynomial (Fin s) k) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj'
  have hs1 : s ≤ 1 := by
    have hle : ringKrullDim (MvPolynomial (Fin s) k) ≤ 1 := by
      rw [ringKrullDim_eq_of_isIntegral (MvPolynomial (Fin s) k) R]
      exact Ring.krullDimLE_iff.1 inferInstance
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field k,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, zero_add] at hle
    exact_mod_cast hle
  have hs0 : s ≠ 0 := by
    rintro rfl
    have : Module.Finite k (MvPolynomial (Fin 0) k) :=
      Module.Finite.equiv (isEmptyAlgEquiv k (Fin 0)).symm.toLinearEquiv
    have : Module.Finite k R := Module.Finite.trans (MvPolynomial (Fin 0) k) R
    have : Algebra.IsIntegral k R := Algebra.IsIntegral.of_finite _ _
    exact hR (isField_of_isIntegral_of_isField' (Field.toIsField k))
  obtain rfl : s = 1 := le_antisymm hs1 (Nat.one_le_iff_ne_zero.2 hs0)
  exact ⟨g, hinj, hfin⟩

/-- **A Dedekind domain of finite type over a field, and not a field, is an affine chart of its
fraction field.** The generator `t` of the polynomial subring of
`FunctionField.exists_algHom_mvPolynomial_fin_one` is transcendental, `F` is finite over `k(t)`,
and `R` is the integral closure of `k[t]` in `F` — that is, `R` is `FunctionField.chart k t`. -/
theorem exists_chart_eq_range (hR : ¬ IsField R) :
    ∃ t : F, Transcendental k t ∧ FiniteDimensional (↥k⟮t⟯) F ∧
      (IsScalarTower.toAlgHom k R F).range = chart k t := by
  classical
  obtain ⟨g, hinj, hfin⟩ := exists_algHom_mvPolynomial_fin_one k hR
  set h : MvPolynomial (Fin 1) k →ₐ[k] F := (IsScalarTower.toAlgHom k R F).comp g
  have hRinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hhinj : Function.Injective h := hRinj.comp hinj
  set t : F := h (MvPolynomial.X 0)
  -- the image of the polynomial ring is `k[t]`
  have hXrange :
      (Set.range (MvPolynomial.X : Fin 1 → MvPolynomial (Fin 1) k)) = {MvPolynomial.X 0} := by
    ext p; simp [eq_comm]
  have hrange : h.range = Algebra.adjoin k {t} := by
    rw [← Algebra.map_top, ← MvPolynomial.adjoin_range_X, AlgHom.map_adjoin, hXrange,
      Set.image_singleton]
  -- `t` is transcendental, being the image of a variable under an injective map
  have ht : Transcendental k t := by
    rw [transcendental_iff_injective]
    intro p q hpq
    refine transcendental_iff_injective.1 (MvPolynomial.transcendental_X k (0 : Fin 1)) (hhinj ?_)
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
    exact hpq
  -- `R` is integral over `k[t]`
  let _ : Algebra (MvPolynomial (Fin 1) k) R := g.toRingHom.toAlgebra
  have hmap : algebraMap (MvPolynomial (Fin 1) k) R = g.toRingHom := RingHom.algebraMap_toAlgebra _
  have : Module.Finite (MvPolynomial (Fin 1) k) R := hfin
  have hint : Algebra.IsIntegral (MvPolynomial (Fin 1) k) R := Algebra.IsIntegral.of_finite _ _
  set φ : MvPolynomial (Fin 1) k →+* ↥(Algebra.adjoin k {t}) :=
    ((Subalgebra.equivOfEq _ _ hrange).toAlgHom.comp h.rangeRestrict).toRingHom with hφ
  have hcomp : (algebraMap (↥(Algebra.adjoin k {t})) F).comp φ
      = (algebraMap R F).comp (algebraMap (MvPolynomial (Fin 1) k) R) := by
    rw [hmap]; rfl
  have hadj : ∀ r : R, IsIntegral (↥(Algebra.adjoin k {t})) (algebraMap R F r) := fun r ↦
    (hint.isIntegral r).map_of_comp_eq φ (algebraMap R F) hcomp
  have hKint : ∀ r : R, IsIntegral (↥k⟮t⟯) (algebraMap R F r) := fun r ↦
    (hadj r).mono (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mem_adjoin_simple_self k t)))
  -- `F` is a finitely generated `k(t)`-algebra, hence finite over it by Zariski's lemma
  obtain ⟨S, hS⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k R).FG)
  have hset : Algebra.adjoin k ((algebraMap R F) '' (↑S : Set R))
      = (IsScalarTower.toAlgHom k R F).range := by
    rw [← IsScalarTower.coe_toAlgHom' k R F, ← AlgHom.map_adjoin, hS, Algebra.map_top]
  have halg : ∀ x ∈ Set.range (algebraMap R F), IsAlgebraic (↥k⟮t⟯) x := by
    rintro _ ⟨r, rfl⟩
    exact (hKint r).isAlgebraic
  have hLtop : IntermediateField.adjoin (↥k⟮t⟯) (Set.range (algebraMap R F)) = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)
  have htop : Algebra.adjoin (↥k⟮t⟯) (Set.range (algebraMap R F)) = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic halg).1 hLtop
  have hgen : Algebra.adjoin (↥k⟮t⟯) ((algebraMap R F) '' (↑S : Set R)) = ⊤ := by
    rw [← Algebra.adjoin_adjoin_of_tower k, hset, AlgHom.coe_range, IsScalarTower.coe_toAlgHom',
      htop]
  have hFT : Algebra.FiniteType (↥k⟮t⟯) F :=
    ⟨⟨S.image (algebraMap R F), by rw [Finset.coe_image]; exact hgen⟩⟩
  have hfd : FiniteDimensional (↥k⟮t⟯) F := finite_of_finite_type_of_isJacobsonRing _ F
  -- `R` is integrally closed in `F`, so it is the whole chart
  have hRinj' : Function.Injective (IsScalarTower.toAlgHom k R F) := hRinj
  set e : R ≃ₐ[k] ↥((IsScalarTower.toAlgHom k R F).range) := AlgEquiv.ofInjective _ hRinj' with he
  have hcomp2 : (algebraMap R F).comp (e.symm : _ →+* R)
      = algebraMap (↥((IsScalarTower.toAlgHom k R F).range)) F :=
    RingHom.ext fun b ↦ by
      conv_rhs => rw [← e.apply_symm_apply b]
      exact (AlgEquiv.ofInjective_apply _ hRinj' _).symm
  refine ⟨t, ht, hfd, le_antisymm ?_ (chart_le ⟨g (MvPolynomial.X 0), rfl⟩ fun y hy ↦ ?_)⟩
  · rintro _ ⟨r, rfl⟩
    exact hadj r
  · obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (hy.of_algebraMap_comp_eq (e.symm : _ →+* R) hcomp2)
    exact ⟨z, hz⟩

/-- The fraction field of a Dedekind domain of finite type over a field of characteristic zero,
the domain not being a field, is an algebraic function field of one variable. -/
theorem isFunctionField_of_not_isField [CharZero k] (hR : ¬ IsField R) :
    Algebra.IsFunctionField k F := by
  obtain ⟨t, ht, hfd, -⟩ := exists_chart_eq_range (F := F) k hR
  have := hfd
  exact Algebra.IsFunctionField.of_transcendental t ht

end FunctionField
