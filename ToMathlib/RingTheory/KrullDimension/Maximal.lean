module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import ToMathlib.RingTheory.KrullDimension.Integral

@[expose] public section

/-!
# Every maximal ideal of a finitely generated domain over a field has full height

Destined for a new file `Mathlib/RingTheory/KrullDimension/Maximal.lean`, above
`Mathlib/RingTheory/Ideal/KrullsHeightTheorem.lean`, `Mathlib/RingTheory/NoetherNormalization.lean`,
`Mathlib/RingTheory/IntegralClosure/GoingDown.lean`, `Mathlib/RingTheory/Jacobson/Ring.lean` and
`Mathlib/RingTheory/KrullDimension/Polynomial.lean`. Being a new file it costs no import of an
existing one.

* `MvPolynomial.height_eq_of_isMaximal`: every maximal ideal of `k[X₁, …, Xₙ]` has height `n`
  (induction on `n` through `Polynomial.height_eq_height_add_one`, the contraction of a maximal
  ideal to the coefficient ring being maximal because that ring is Jacobson).
* `Ideal.height_eq_ringKrullDim_of_isMaximal`: **every maximal ideal `𝔪` of a finitely generated
  domain `R` over a field has height `ringKrullDim R`**. Noether normalization presents `R` as a
  finite extension of a polynomial ring `P`, along which going down holds (`P` is integrally
  closed), so `𝔪` has the height of its contraction, a maximal ideal of `P`; and
  `ringKrullDim R = ringKrullDim P` by `ringKrullDim_eq_of_isIntegral`.
* `Ideal.exists_mem_minimalPrimes_le_and_le_ringKrullDim_quotient`: **the local form of Krull's
  height theorem for a dimension count**: if `I ≤ 𝔪` needs `c` generators in the local ring at
  `𝔪`, then some component of `V(I)` through `𝔪` has dimension at least `ringKrullDim R - c`.
  This is Krull's bound `dim R_𝔪 ≤ dim (R_𝔪 ⧸ I R_𝔪) + c` together with the full height of `𝔪`.
-/

open Ideal

namespace MvPolynomial

variable {k : Type*} [Field k]

/-- Every maximal ideal of `k[X₁, …, Xₙ]` has height `n`. -/
theorem height_eq_of_isMaximal (n : ℕ) (P : Ideal (MvPolynomial (Fin n) k)) [P.IsMaximal] :
    P.height = n := by
  induction n with
  | zero =>
    have h := (isEmptyAlgEquiv k (Fin 0)).toRingEquiv.height_map P
    rw [← h]
    have hP : (P.map (isEmptyAlgEquiv k (Fin 0)).toRingEquiv).IsMaximal :=
      Ideal.map_isMaximal_of_equiv _
    rw [(Ideal.eq_bot_or_top _).resolve_right hP.ne_top, Ideal.height_bot]
    rfl
  | succ n ih =>
    set e := (finSuccEquiv k n).toRingEquiv
    set P' := P.map e with hP'
    have hmax : P'.IsMaximal := Ideal.map_isMaximal_of_equiv _
    have hmax' : (P'.under (MvPolynomial (Fin n) k)).IsMaximal := by
      have := Polynomial.isMaximal_comap_C_of_isJacobsonRing P'
      rwa [Ideal.under_def, Polynomial.algebraMap_eq]
    rw [← e.height_map P, ← hP', Polynomial.height_eq_height_add_one (P'.under _) P',
      ih (P'.under _)]
    rfl

end MvPolynomial

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [IsDomain R]

include k in
/-- **Every maximal ideal of a finitely generated domain over a field has full height.** -/
theorem Ideal.height_eq_ringKrullDim_of_isMaximal (m : Ideal R) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim R := by
  obtain ⟨d, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  set P := MvPolynomial (Fin d) k
  let _ : Algebra P R := (g : P →+* R).toAlgebra
  have : Module.Finite P R := hfin
  have : FaithfulSMul P R := (faithfulSMul_iff_algebraMap_injective P R).2 hinj
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hn : (m.under P).IsMaximal := isMaximal_under_of_isIntegral_of_isMaximal m
  -- the image of `m` in `R ⧸ (m.under P) R` is a minimal prime, by incomparability
  have hzero : (m.map (Ideal.Quotient.mk ((m.under P).map (algebraMap P R)))).height = 0 := by
    have hker : (m.under P).map (algebraMap P R) ≤ m := map_le_iff_le_comap.2 le_rfl
    have : (m.map (Ideal.Quotient.mk ((m.under P).map (algebraMap P R)))).IsPrime :=
      isPrime_map_quotientMk_of_isPrime hker
    rw [Ideal.height_eq_zero_iff]
    refine ⟨⟨inferInstance, bot_le⟩, fun Q hQ hQm ↦ ?_⟩
    have hQp : Q.IsPrime := hQ.1
    have hQ' : Q = (Q.comap (Ideal.Quotient.mk _)).map (Ideal.Quotient.mk _) :=
      (map_comap_of_surjective _ Quotient.mk_surjective Q).symm
    have hle : Q.comap (Ideal.Quotient.mk _) ≤ m := by
      refine (comap_mono hQm).trans ?_
      rw [comap_map_of_surjective _ Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, mk_ker,
        sup_eq_left.2 hker]
    rcases hle.lt_or_eq with hlt | heq
    · have h1 : (Q.comap (Ideal.Quotient.mk _)).under P < m.under P :=
        IsIntegral.under_lt_under (R := P) hlt
      have h2 : m.under P ≤ (Q.comap (Ideal.Quotient.mk _)).under P := fun x hx ↦ by
        rw [mem_under, mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (mem_map_of_mem _ hx)]
        exact Q.zero_mem
      exact (h1.not_ge h2).elim
    · rw [hQ', heq]
  rw [height_eq_height_add_of_liesOver_of_hasGoingDown (m.under P) m, hzero, add_zero,
    MvPolynomial.height_eq_of_isMaximal, ← ringKrullDim_eq_of_isIntegral P R,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
  norm_cast

/-- A chain of primes of `R` whose head contains `p` is a chain of primes of `R ⧸ p`. -/
theorem le_ringKrullDim_quotient_of_ltSeries {R : Type*} [CommRing R] (p : Ideal R)
    (l : LTSeries (PrimeSpectrum R)) (hp : p ≤ l.head.asIdeal) :
    (l.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  have hle : ∀ i, p ≤ (l i).asIdeal := fun i ↦
    hp.trans ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 (l.head_le i))
  have hker : ∀ i, ((l i).asIdeal.map (Ideal.Quotient.mk p)).comap (Ideal.Quotient.mk p) =
      (l i).asIdeal := fun i ↦ by
    rw [comap_map_of_surjective _ Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, mk_ker,
      sup_eq_left.2 (hle i)]
  let l' : LTSeries (PrimeSpectrum (R ⧸ p)) :=
    LTSeries.mk l.length
      (fun i ↦ ⟨(l i).asIdeal.map (Ideal.Quotient.mk p), isPrime_map_quotientMk_of_isPrime (hle i)⟩)
      (fun i j hij ↦ by
        rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
        refine lt_of_le_of_ne (map_mono ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2
          (l.strictMono hij).le)) fun h ↦ (l.strictMono hij).ne ?_
        exact PrimeSpectrum.ext ((hker i).symm.trans
          ((congrArg (Ideal.comap (Ideal.Quotient.mk p)) h).trans (hker j))))
  exact Order.LTSeries.length_le_krullDim l'

include k in
/-- **Krull's bound at a maximal ideal, for a dimension count.** If an ideal `I ≤ 𝔪` of a
finitely generated domain over a field needs `c` generators in the local ring at the maximal
ideal `𝔪`, then some irreducible component of `V(I)` through `𝔪` has dimension at least
`ringKrullDim R - c`: Krull's bound `dim R_𝔪 ≤ dim (R_𝔪 ⧸ I R_𝔪) + c` in the local ring, whose
dimension is the full `ringKrullDim R`, and a chain of maximal length in `R_𝔪 ⧸ I R_𝔪` starts at a
prime containing a minimal prime of `I`. -/
theorem Ideal.exists_mem_minimalPrimes_le_and_le_ringKrullDim_quotient (I m : Ideal R)
    [m.IsMaximal] (hIm : I ≤ m) :
    ∃ p ∈ I.minimalPrimes, p ≤ m ∧ ringKrullDim R ≤
      ringKrullDim (R ⧸ p) + (I.map (algebraMap R (Localization.AtPrime m))).spanFinrank := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  set Rm := Localization.AtPrime m
  set Im := I.map (algebraMap R Rm) with hImdef
  have hIm' : Im ≤ IsLocalRing.maximalIdeal Rm := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact map_mono hIm
  have hIm_ne : Im ≠ ⊤ := fun h ↦
    (IsLocalRing.maximalIdeal.isMaximal Rm).ne_top (top_le_iff.1 (h ▸ hIm'))
  have : Nontrivial (Rm ⧸ Im) := Ideal.Quotient.nontrivial_iff.2 hIm_ne
  have : IsLocalRing (Rm ⧸ Im) := IsLocalRing.of_surjective' _ Quotient.mk_surjective
  -- Krull's bound in the local ring
  have hK : ringKrullDim Rm ≤ ringKrullDim (Rm ⧸ Im) + Im.spanFinrank :=
    ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank Im
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hIm')
  have hRm : ringKrullDim Rm = ringKrullDim R := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m Rm,
      Ideal.height_eq_ringKrullDim_of_isMaximal (k := k)]
  -- a chain of maximal length in `Rm ⧸ Im`, transported to `R`
  obtain ⟨l, hlast, hlen⟩ := (IsLocalRing.maximalIdeal (Rm ⧸ Im)).exists_ltSeries_length_eq_height
  let f : PrimeSpectrum (Rm ⧸ Im) → PrimeSpectrum R :=
    PrimeSpectrum.comap (algebraMap R Rm) ∘ PrimeSpectrum.comap (Ideal.Quotient.mk Im)
  have hf : StrictMono f := by
    refine StrictMono.comp (Monotone.strictMono_of_injective ?_
      (PrimeSpectrum.localization_comap_injective Rm m.primeCompl))
      (RingHom.strictMono_comap_of_surjective Quotient.mk_surjective)
    intro x y hxy
    rw [← PrimeSpectrum.asIdeal_le_asIdeal] at hxy ⊢
    exact comap_mono hxy
  set l' := l.map f hf with hl'
  have hlast' : l'.last.asIdeal = m := by
    rw [hl', LTSeries.last_map, hlast]
    change ((IsLocalRing.maximalIdeal (Rm ⧸ Im)).comap _).comap (algebraMap R Rm) = m
    have hmax : ((IsLocalRing.maximalIdeal (Rm ⧸ Im)).comap (Ideal.Quotient.mk Im)).IsMaximal :=
      comap_isMaximal_of_surjective _ Quotient.mk_surjective
    rw [IsLocalRing.eq_maximalIdeal hmax, ← Ideal.under_def,
      IsLocalization.AtPrime.under_maximalIdeal Rm m]
  have hhead : I ≤ l'.head.asIdeal := by
    change I ≤ (l.head.asIdeal.comap _).comap (algebraMap R Rm)
    refine le_comap_map.trans (comap_mono fun x hx ↦ ?_)
    rw [mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact zero_mem _
  obtain ⟨p, hp, hpl⟩ := Ideal.exists_minimalPrimes_le hhead
  refine ⟨p, hp, hpl.trans (hlast' ▸ (PrimeSpectrum.asIdeal_le_asIdeal _ _).2 l'.head_le_last),
    ?_⟩
  have h1 := le_ringKrullDim_quotient_of_ltSeries p l' hpl
  have h2 : ringKrullDim (Rm ⧸ Im) = (l'.length : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hlen, hl', LTSeries.map_length]
    rfl
  calc ringKrullDim R = ringKrullDim Rm := hRm.symm
    _ ≤ ringKrullDim (Rm ⧸ Im) + Im.spanFinrank := hK
    _ ≤ ringKrullDim (R ⧸ p) + Im.spanFinrank := by rw [h2]; gcongr
