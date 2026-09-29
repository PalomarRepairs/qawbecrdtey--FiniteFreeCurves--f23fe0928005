module

public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.Unramified.Finite
public import ToMathlib.RingTheory.KrullDimension.NonZeroDivisors
public import ToMathlib.RingTheory.KrullDimension.TranscendenceDegree

@[expose] public section

/-!
# Dominance from a vanishing cotangent space at one point

Destined for a new file `Mathlib/RingTheory/KrullDimension/Unramified.lean`, above
`Mathlib/RingTheory/Etale/Kaehler.lean`, `Mathlib/RingTheory/Unramified/Finite.lean`,
`Mathlib/RingTheory/LocalRing/Module.lean`, `Mathlib/RingTheory/Support.lean` and the two
`ToMathlib` dimension files. Being a new file it costs no import of an existing one.

A morphism of affine varieties `Spec B → Spec A` over a field is **dominant** as soon as its
relative cotangent space vanishes at one point of `Spec B` and `dim A ≤ dim B`:

* `Algebra.FormallyUnramified.fractionRing_of_subsingleton_residueField_tensorProduct`: if
  `κ(w) ⊗[B] Ω[B⁄A] = 0` at one prime `w` of a domain `B` essentially of finite type over `A`,
  then `Frac B` is formally unramified over `A` — the support of the finite module `Ω[B⁄A]` is
  closed, so missing `w` it misses the generic point, and `Ω` localizes.
* `Algebra.IsAlgebraic.of_formallyUnramified`: a field `L`, essentially of finite type and
  formally unramified over a domain `A` embedded in it, is algebraic over `A` — it is finite over
  `Frac A` by `Algebra.FormallyUnramified.finite_of_free`.
* `injective_algebraMap_of_subsingleton_residueField_tensorProduct_kaehler`: **the dominance
  criterion**. For finitely generated domains `A → B` over a field with `dim A ≤ dim B`, if the
  cotangent space of `B` over `A` vanishes at one prime of `B` then `A → B` is injective. The
  image `A'` of `A` has `dim B = dim A' + trdeg_{A'} B` (`ringKrullDim_eq_add_trdeg`) with the
  transcendence degree zero by the two lemmas above, and a proper quotient of `A` has smaller
  dimension (`ringKrullDim_quotient_succ_le_of_ne_bot`).
-/

open TensorProduct

namespace Algebra.FormallyUnramified

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] [EssFiniteType A B]

/-- If the cotangent space of `B` over `A` vanishes at one prime of the domain `B`, the fraction
field of `B` is formally unramified over `A`. -/
theorem fractionRing_of_subsingleton_residueField_tensorProduct (w : Ideal B) [w.IsPrime]
    (h : Subsingleton (w.ResidueField ⊗[B] Ω[B⁄A])) :
    Algebra.FormallyUnramified A (FractionRing B) := by
  have hw : (⟨w, inferInstance⟩ : PrimeSpectrum B) ∉ Module.support B Ω[B⁄A] := fun hmem ↦ by
    have hnt := (Module.mem_support_iff_nontrivial_residueField_tensorProduct (M := Ω[B⁄A])
      ⟨w, inferInstance⟩).1 hmem
    exact not_nontrivial_iff_subsingleton.2 h hnt
  have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B) ∉ Module.support B Ω[B⁄A] := fun hmem ↦
    hw (Module.mem_support_mono ((PrimeSpectrum.asIdeal_le_asIdeal _ _).1 bot_le) hmem)
  rw [Module.notMem_support_iff] at hbot
  have : IsLocalization (⊥ : Ideal B).primeCompl (FractionRing B) := by
    rw [Ideal.primeCompl_bot]; infer_instance
  have e : LocalizedModule (⊥ : Ideal B).primeCompl Ω[B⁄A] ≃ₗ[B] Ω[FractionRing B⁄A] :=
    IsLocalizedModule.iso (⊥ : Ideal B).primeCompl (KaehlerDifferential.map A A B (FractionRing B))
  exact ⟨e.symm.injective.subsingleton⟩

end Algebra.FormallyUnramified

/-- A field `L`, essentially of finite type and formally unramified over a domain `A` embedded
in it, is algebraic over `A`: it is finite over `Frac A`. -/
theorem Algebra.IsAlgebraic.of_formallyUnramified (A L : Type*) [CommRing A] [IsDomain A]
    [Field L] [Algebra A L] [FaithfulSMul A L] [Algebra.EssFiniteType A L]
    [Algebra.FormallyUnramified A L] : Algebra.IsAlgebraic A L := by
  set K := FractionRing A
  have hinj : Function.Injective (algebraMap A L) := FaithfulSMul.algebraMap_injective A L
  let _ : Algebra K L := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun x ↦
    (IsFractionRing.lift_algebraMap hinj x).symm
  have : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_restrictScalars A K L
  have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp A K L
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  exact Algebra.IsAlgebraic.trans A K L

section

variable (k A B : Type*) [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [IsDomain A] [IsDomain B] [Algebra.FiniteType k A]
  [Algebra.FiniteType k B]

include k in
/-- If `A ⊆ B` are finitely generated domains over a field and `Frac B` is formally unramified
over `A`, then `A` and `B` have the same dimension: `Frac B` is algebraic over `A`. -/
theorem ringKrullDim_eq_of_formallyUnramified_fractionRing [FaithfulSMul A B]
    [Algebra.FormallyUnramified A (FractionRing B)] : ringKrullDim B = ringKrullDim A := by
  set L := FractionRing B
  have : IsScalarTower A B L := inferInstance
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).2 <| by
    rw [IsScalarTower.algebraMap_eq A B L]
    exact (IsFractionRing.injective B L).comp (FaithfulSMul.algebraMap_injective A B)
  have : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType k A B
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.comp A B L
  have : Algebra.IsAlgebraic A L := Algebra.IsAlgebraic.of_formallyUnramified A L
  have htr : Algebra.trdeg A B = 0 := by
    rw [Algebra.trdeg_eq_of_isFractionRing A (A := B) (S := L)]; exact trdeg_eq_zero
  rw [ringKrullDim_eq_add_trdeg k A B, htr]; simp

variable {A B}

include k in
/-- **Dominance from a vanishing cotangent space at one point.** If `A → B` are finitely
generated domains over a field with `dim A ≤ dim B`, and the cotangent space of `B` over `A`
vanishes at one prime `w` of `B`, then `A → B` is injective: `Spec B → Spec A` is dominant. -/
theorem injective_algebraMap_of_subsingleton_residueField_tensorProduct_kaehler (w : Ideal B)
    [w.IsPrime] (hΩ : Subsingleton (w.ResidueField ⊗[B] Ω[B⁄A]))
    (hdim : ringKrullDim A ≤ ringKrullDim B) : Function.Injective (algebraMap A B) := by
  have : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType k A B
  have hL : Algebra.FormallyUnramified A (FractionRing B) :=
    Algebra.FormallyUnramified.fractionRing_of_subsingleton_residueField_tensorProduct w hΩ
  -- the image of `A` in `B`, as the quotient by the kernel
  have : (RingHom.ker (IsScalarTower.toAlgHom k A B)).IsPrime := RingHom.ker_isPrime _
  let _ : Algebra (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B)) B :=
    (Ideal.kerLiftAlg (IsScalarTower.toAlgHom k A B)).toAlgebra
  have hA'B : ∀ a, algebraMap (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B)) B
      (Ideal.Quotient.mk _ a) = algebraMap A B a := fun a ↦
    Ideal.kerLiftAlg_mk (IsScalarTower.toAlgHom k A B) a
  have : IsScalarTower k (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B)) B :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply k A (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B)),
        Ideal.Quotient.algebraMap_eq, hA'B, ← IsScalarTower.algebraMap_apply]
  have : IsScalarTower A (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B)) B :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by rw [Ideal.Quotient.algebraMap_eq, hA'B]
  have : FaithfulSMul (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B)) B :=
    (faithfulSMul_iff_algebraMap_injective _ B).2 (Ideal.kerLiftAlg_injective _)
  have : IsScalarTower A (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B)) (FractionRing B) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply A B (FractionRing B),
        IsScalarTower.algebraMap_apply (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B)) B
          (FractionRing B),
        ← IsScalarTower.algebraMap_apply A (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B)) B]
  have : Algebra.FormallyUnramified (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B))
      (FractionRing B) :=
    Algebra.FormallyUnramified.of_restrictScalars A _ _
  have hB := ringKrullDim_eq_of_formallyUnramified_fractionRing k
    (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B)) B
  -- so the kernel is zero, a proper quotient of `A` having smaller dimension
  have hker : RingHom.ker (algebraMap A B) = RingHom.ker (IsScalarTower.toAlgHom k A B) := rfl
  rw [RingHom.injective_iff_ker_eq_bot, hker]
  by_contra hne
  have h1 := ringKrullDim_quotient_succ_le_of_ne_bot hne
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
      ringKrullDim (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B)) = n := by
    have := finiteRingKrullDim k (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B))
    have h2 : ringKrullDim (A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B)) ≠ ⊥ := by
      rw [Ne, ringKrullDim_eq_bot_iff_subsingleton]; exact not_subsingleton _
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.1 h2
    have h3 : e ≠ ⊤ := fun h ↦ by
      have := ringKrullDim_lt_top (R := A ⧸ RingHom.ker (IsScalarTower.toAlgHom k A B))
      rw [← he, h] at this
      exact lt_irrefl _ this
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 h3
    exact ⟨n, he.symm⟩
  have h4 := h1.trans (hdim.trans hB.le)
  rw [hn] at h4
  norm_cast at h4
  lia

end
