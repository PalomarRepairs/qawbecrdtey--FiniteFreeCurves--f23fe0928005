module

public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.NoetherNormalization
public import ToMathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import ToMathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import ToMathlib.RingTheory.KrullDimension.Integral
public import ToMathlib.RingTheory.Localization.Away.Basic

@[expose] public section

/-!
# The dimension of a finitely generated domain over a field is its transcendence degree

Destined for a new file `Mathlib/RingTheory/KrullDimension/TranscendenceDegree.lean`, above
`Mathlib/RingTheory/KrullDimension/Polynomial.lean`, `Mathlib/RingTheory/NoetherNormalization.lean`
and `Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean`. Being a new file it costs
no import of an existing one.

* `ringKrullDim_eq_of_finite_of_injective`: a Noether normalization computes the dimension —
  if `A` is finite over an embedded polynomial ring in `s` variables, `dim A = s`, for any
  algebra `A` (not only a domain). It is the first half of the dimension theorem and the whole of
  `ringKrullDim_tensorProduct` (`Mathlib/RingTheory/KrullDimension/TensorProduct.lean`).
* `ringKrullDim_eq_trdeg`: **the dimension theorem.** For a domain `A` of finite type over a
  field `k`, `dim A` is the transcendence degree of `A` over `k`. The proof is Noether
  normalization (`exists_finite_inj_algHom_of_fg`) and then two invariance statements, one for
  each side: `ringKrullDim_eq_of_isIntegral` carries `dim` down to the polynomial subring, where
  `MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite` counts the variables, and the images
  of the variables are a transcendence basis, so they count the transcendence degree too.
* `IsTranscendenceBasis.ringKrullDim_eq`: the form in which a dimension gets computed — exhibit a
  finite transcendence basis and read off its cardinality.
* `ringKrullDim_eq_trdeg_of_isFractionRing`, `ringKrullDim_eq_of_isFractionRing`: the
  transcendence degree may be taken in the fraction field, so **the dimension is a birational
  invariant**.
* `finiteRingKrullDim`: such a ring has finite Krull dimension.
* `ringKrullDim_le_of_injective`: an injective map of finitely generated domains does not lower
  the dimension.
* `ringKrullDim_eq_add_trdeg`: **the dimension formula for a dominant morphism**,
  `dim B = dim A + trdeg_A B` for finitely generated domains `A ⊆ B` over `k` — the dimension of
  the total space is the dimension of the base plus that of the generic fibre. It is the
  additivity of the transcendence degree in a tower (`lift_trdeg_add_eq`) read through the
  dimension theorem on both ends, and it needs no height theory. Taking `B = A[X]` recovers
  `Polynomial.ringKrullDim_of_isNoetherianRing`, which Mathlib proves by a different route.

The right-hand side is `Cardinal.toENat (Algebra.trdeg k A)` rather than `Algebra.trdeg k A`
because `ringKrullDim` takes values in `WithBot ℕ∞` and `Algebra.trdeg` in `Cardinal`. Nothing is
lost: the transcendence degree of an algebra of finite type over a field is finite
(`trdeg_lt_aleph0_of_finiteType`), which is what `finiteRingKrullDim` records.
-/

open Cardinal

variable (k A : Type*) [Field k] [CommRing A] [Algebra k A]

/-- **A Noether normalization computes the dimension**: if a polynomial ring in finitely many
variables embeds into `A` and `A` is finite over it, then the Krull dimension of `A` is the number
of variables. No hypothesis on `A` beyond that: it need not be a domain. -/
theorem ringKrullDim_eq_of_finite_of_injective {σ : Type*} [Finite σ]
    (g : MvPolynomial σ k →ₐ[k] A) (hinj : Function.Injective g) (hfin : g.Finite) :
    ringKrullDim A = Nat.card σ := by
  let _ : Algebra (MvPolynomial σ k) A := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial σ k) A := hfin
  have : Algebra.IsIntegral (MvPolynomial σ k) A := Algebra.IsIntegral.of_finite _ _
  have : FaithfulSMul (MvPolynomial σ k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  rw [← ringKrullDim_eq_of_isIntegral (MvPolynomial σ k) A,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add]

variable [IsDomain A] [Algebra.FiniteType k A]

/-- **The dimension theorem**: the Krull dimension of a finitely generated domain over a field is
its transcendence degree. -/
theorem ringKrullDim_eq_trdeg : ringKrullDim A = Cardinal.toENat (Algebra.trdeg k A) := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let _ : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have hmap : algebraMap (MvPolynomial (Fin s) k) A = g.toRingHom := RingHom.algebraMap_toAlgebra _
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by rw [hmap]; exact (g.commutes c).symm
  have : Module.Finite (MvPolynomial (Fin s) k) A := hfin
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := Algebra.IsIntegral.of_finite _ _
  -- the Krull dimension is the number of variables, by invariance along an integral extension
  have h₁ : ringKrullDim A = ((s : ℕ∞) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_finite_of_injective k A g hinj hfin, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    norm_cast
  -- and so is the transcendence degree: the variables are a transcendence basis
  have hb : IsTranscendenceBasis k (⇑g ∘ (MvPolynomial.X : Fin s → _)) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨(MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj, ?_⟩
    -- the subalgebra they generate is the image of `g`, over which `A` is integral
    set C := Algebra.adjoin k (Set.range (⇑g ∘ (MvPolynomial.X : Fin s → _))) with hC
    have hmem : ∀ p : MvPolynomial (Fin s) k, g p ∈ C := fun p ↦ by
      rw [hC, Set.range_comp, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top]
      exact ⟨p, rfl⟩
    have hφ : (algebraMap ↥C A).comp (g.codRestrict C hmem).toRingHom
        = algebraMap (MvPolynomial (Fin s) k) A := by rw [hmap]; rfl
    refine ⟨fun a ↦ ?_⟩
    have ha : IsIntegral (MvPolynomial (Fin s) k) a := Algebra.IsIntegral.isIntegral a
    exact (ha.of_algebraMap_comp_eq _ hφ).isAlgebraic
  have h₂ : Cardinal.toENat (Algebra.trdeg k A) = (s : ℕ∞) := by
    have h := congrArg Cardinal.toENat hb.lift_cardinalMk_eq_trdeg
    rwa [Cardinal.toENat_lift, Cardinal.toENat_lift, Cardinal.mk_fin, map_natCast, eq_comm] at h
  rw [h₁, h₂]

/-- A transcendence basis computes the Krull dimension. -/
theorem IsTranscendenceBasis.ringKrullDim_eq {ι : Type*} [Finite ι] {x : ι → A}
    (hx : IsTranscendenceBasis k x) : ringKrullDim A = Nat.card ι := by
  have h := congrArg Cardinal.toENat hx.lift_cardinalMk_eq_trdeg
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift, ← Nat.cast_card, map_natCast] at h
  rw [ringKrullDim_eq_trdeg k A, ← h]
  norm_cast

/-- The Krull dimension of a finitely generated domain over a field is the transcendence degree
of its fraction field. -/
theorem ringKrullDim_eq_trdeg_of_isFractionRing (K : Type*) [CommRing K] [IsDomain K]
    [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K] :
    ringKrullDim A = Cardinal.toENat (Algebra.trdeg k K) := by
  rw [ringKrullDim_eq_trdeg k A]
  congr 1
  have h := congrArg Cardinal.toENat
    (Algebra.lift_trdeg_eq_of_isLocalization k K (nonZeroDivisors A))
  rwa [Cardinal.toENat_lift, Cardinal.toENat_lift] at h

include k in
/-- The Krull dimension of a finitely generated domain over a field is finite. -/
theorem finiteRingKrullDim : FiniteRingKrullDim A := by
  rw [FiniteRingKrullDim, Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top,
    ← ringKrullDim, ringKrullDim_eq_trdeg k A]
  refine ⟨by simp, ?_⟩
  simpa [Cardinal.toENat_eq_top] using (trdeg_lt_aleph0_of_finiteType (R := k) (S := A)).not_ge

variable (B : Type*) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]

variable {A B} in
/-- An injective map of finitely generated domains over a field does not lower the dimension:
the source of a dominant morphism of affine varieties is at least as large as its target. -/
theorem ringKrullDim_le_of_injective (f : A →ₐ[k] B) (hf : Function.Injective f) :
    ringKrullDim A ≤ ringKrullDim B := by
  rw [ringKrullDim_eq_trdeg k A, ringKrullDim_eq_trdeg k B, WithBot.coe_le_coe]
  have h := OrderHomClass.mono Cardinal.toENat (lift_trdeg_le_of_injective f hf)
  rwa [Cardinal.toENat_lift, Cardinal.toENat_lift] at h

/-- **The dimension of an affine variety is a birational invariant**: two finitely generated
domains over `k` with a common fraction field have the same Krull dimension. -/
theorem ringKrullDim_eq_of_isFractionRing (K : Type*) [CommRing K] [IsDomain K]
    [Algebra A K] [IsFractionRing A K] [Algebra B K] [IsFractionRing B K]
    [Algebra k K] [IsScalarTower k A K] [IsScalarTower k B K] :
    ringKrullDim A = ringKrullDim B := by
  rw [ringKrullDim_eq_trdeg_of_isFractionRing k A K, ringKrullDim_eq_trdeg_of_isFractionRing k B K]

/-- **The dimension formula for a dominant morphism.** If `A ⊆ B` are finitely generated domains
over a field `k`, then `dim B = dim A + trdeg_A B`: the dimension of the total space is the
dimension of the base plus the transcendence degree of the generic fibre. -/
theorem ringKrullDim_eq_add_trdeg [Algebra A B] [IsScalarTower k A B] [FaithfulSMul A B] :
    ringKrullDim B = ringKrullDim A + Cardinal.toENat (Algebra.trdeg A B) := by
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective _ _).2
    (algebraMap k A).injective
  rw [ringKrullDim_eq_trdeg k A, ringKrullDim_eq_trdeg k B]
  have h := congrArg Cardinal.toENat (lift_trdeg_add_eq k A B)
  rw [map_add, Cardinal.toENat_lift, Cardinal.toENat_lift, Cardinal.toENat_lift] at h
  rw [← h]
  norm_cast

/-- **The dimension of a finitely generated domain is unchanged by inverting one nonzero
element**: `S[1/f]` has the transcendence degree of `S`. -/
theorem ringKrullDim_localizationAway (k : Type*) {S : Type*} [Field k] [CommRing S] [Algebra k S]
    [IsDomain S] [Algebra.FiniteType k S] {f : S} (hf : f ≠ 0) :
    ringKrullDim (Localization.Away f) = ringKrullDim S := by
  have := Localization.Away.isDomain_of_ne_zero hf
  have := Localization.Away.faithfulSMul_of_ne_zero hf
  rw [ringKrullDim_eq_trdeg k, ringKrullDim_eq_trdeg k S,
    Algebra.trdeg_eq_of_isLocalization k (S := Localization.Away f) (Submonoid.powers f)]
