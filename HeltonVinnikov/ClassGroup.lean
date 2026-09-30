module

public import HeltonVinnikov.Unramified
public import ToMathlib.RingTheory.DedekindDomain.NarrowClassGroup

@[expose] public section

/-!
# Squares in the narrow class group, for the curve of a real rooted family

Hanselka's Corollary 4.2 (arXiv:1610.06634) in the setting of his §5 (book, ch. 21). For
`f ∈ ℝ[x][t]` monic, irreducible over `K = ℝ(x)` and real rooted, with `L = K[t]/(f)`, `B` the
integral closure of `ℝ[x]` in `L` and `Δ` the codifferent of `B | ℝ[x]`, the conclusion is that
`Δ = c I²` for a sum of squares `c ∈ L` and a fractional ideal `I` of `B`
(`exists_spanSingleton_mul_sq_eq_codifferent`) — the input of Harder–Djoković
(`HeltonVinnikov/Harder.lean`), which orthonormalizes the scaled trace form on `I`.

Hanselka deduces this from the 2-divisibility of the class group of the complexified curve (his
Theorem 4.1), which is the surjectivity of multiplication by `2` on a Jacobian and which Mathlib
cannot support. It is therefore a **hypothesis** here, `hdiv`, about the concrete ring
`ComplexNormalization f = B[i]` — discharged higher up, in `HeltonVinnikov/Hanselka.lean`
(`HeltonVinnikov.classGroupDivisible`), from the divisibility of the Jacobian built in
`ToMathlib/NumberTheory/FunctionField/`; everything else is proved here:

* `not_isSquare_neg_one`: `L` is formally real. It embeds into `ℝ⸨x⸩` — `f` splits there
  (`RealRootedFamily.splits_map`) — and `ℝ⸨x⸩` is an ordered field for the lexicographic order.
  Hence `irreducible_X_sq_add_one`, so that `ComplexCurveField f = L(i)` is a field, and
  `ComplexNormalization f = B[i]` is a Dedekind domain, finite over `B`.
* `exists_algebraMap_X_sub_C_mem`: a prime of `B` whose residue field has no square root of `-1`
  lies over a *real point* `x - a` of the line. Over an irreducible quadratic the residue field
  contains `ℂ`; the general fact behind this is `Real.exists_algebraMap_eq_of_isAlgebraic` in
  `ToMathlib/`.
* `count_codifferent_eq_zero`: at such a prime `Δ` has order `0`, because `B | ℝ[x]` is unramified
  over the real points (`HeltonVinnikov/Unramified.lean`), and by Dedekind's different theorem
  (Mathlib's `not_dvd_differentIdeal_iff`, Hanselka's Lemma 2.3).

Corollary 4.2 itself is a statement about Mathlib's objects and lives in `ToMathlib/`
(`FractionalIdeal.isNarrowSquare_of_forall_even`), with `FractionalIdeal.IsNarrowSquare` for
"the class is a square in the narrow class group".
-/

namespace HeltonVinnikov

open Polynomial Module FractionalIdeal IsDedekindDomain
open scoped nonZeroDivisors LaurentSeries

variable (f : ℝ[X][X]) [Fact (Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))))]

instance : CharZero (CurveField f) :=
  charZero_of_injective_algebraMap (algebraMap ℝ (CurveField f)).injective

instance : CharZero (FractionRing (Normalization f)) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective (Normalization f) _)

variable {f}

/-- The degree of `f` in `t` is positive: `L | ℝ(x)` is an extension of that degree. -/
theorem natDegree_ne_zero : f.natDegree ≠ 0 := fun h ↦
  (Module.finrank_pos (R := RatFunc ℝ) (M := CurveField f)).ne' (h ▸ finrank_curveField f)

/-- The function field of a monic real rooted family is formally real: `-1` is not a square in
`L = ℝ(x)[t]/(f)`. Indeed `f` splits over `ℝ⸨x⸩` (`RealRootedFamily.splits_map`), so `L`
embeds into `ℝ⸨x⸩`, which is an ordered field for the lexicographic order. -/
theorem not_isSquare_neg_one (hf : f.Monic) (hr : RealRootedFamily f) :
    ¬ IsSquare (-1 : CurveField f) := by
  have hdeg : (f.map (algebraMap ℝ[X] ℝ⸨X⸩)).natDegree ≠ 0 := by
    rw [hf.natDegree_map]
    exact natDegree_ne_zero
  obtain ⟨φ, hφ⟩ : ∃ φ : RatFunc ℝ →+* ℝ⸨X⸩, ∀ p : ℝ[X],
      φ (algebraMap ℝ[X] (RatFunc ℝ) p) = algebraMap ℝ[X] ℝ⸨X⸩ p :=
    ⟨RatFunc.toLaurentSeries ℝ, RatFunc.toLaurentSeries_algebraMap⟩
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero ((hr.splits_map hf).roots_ne_zero hdeg)
  rw [Polynomial.mem_roots (hf.map _).ne_zero] at hz
  have hz' : Polynomial.eval₂ φ z (f.map (algebraMap ℝ[X] (RatFunc ℝ))) = 0 := by
    rw [Polynomial.eval₂_map, ← Polynomial.eval_map,
      show f.map ((φ.comp (algebraMap ℝ[X] (RatFunc ℝ)))) = f.map (algebraMap ℝ[X] ℝ⸨X⸩) from
        Polynomial.ext fun n ↦ by rw [Polynomial.coeff_map, Polynomial.coeff_map,
          RingHom.comp_apply, hφ]]
    exact hz
  -- `L` embeds into `ℝ⸨x⸩`, where `-1` is not a square because the field is ordered
  rintro ⟨y, hy⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ⸨X⸩, (-1 : ℝ⸨X⸩) = w * w :=
    ⟨AdjoinRoot.lift φ z hz' y, by
      have hmap := congrArg (AdjoinRoot.lift φ z hz') hy
      rwa [map_neg, map_one, map_mul] at hmap⟩
  refine absurd (show (0 : Lex ℝ⸨X⸩) ≤ -1 from ?_) (not_le.2 neg_one_lt_zero)
  rw [← toLex_one, ← toLex_neg, hw, toLex_mul]
  exact mul_self_nonneg _

/-- `X² + 1` is irreducible over `L`, so that `L(i)` below is a field. -/
theorem irreducible_X_sq_add_one (hf : f.Monic) (hr : RealRootedFamily f) :
    Irreducible (X ^ 2 + 1 : (CurveField f)[X]) := by
  have hirr := X_pow_sub_C_irreducible_of_prime (K := CurveField f) Nat.prime_two
    (a := -1) fun b hb ↦ not_isSquare_neg_one hf hr ⟨b, by rw [← hb]; ring⟩
  rwa [map_neg, map_one, sub_neg_eq_add] at hirr

-- the residue field of a prime of `B` is a field, as in Mathlib's ramification theory
attribute [local instance] Ideal.Quotient.field

/-- The codifferent has order `0` at every prime of `B` over a real point of the line: there
`B | ℝ[x]` is unramified (`RealRootedFamily.not_dvd_differentIdeal`), so the prime does not divide
the different, which is Hanselka's Lemma 2.3, Mathlib's `not_dvd_differentIdeal_iff`. -/
theorem count_codifferent_eq_zero (hf : f.Monic) (hr : RealRootedFamily f) (a : ℝ)
    {v : HeightOneSpectrum (Normalization f)}
    (ha : algebraMap ℝ[X] (Normalization f) (X - C a) ∈ v.asIdeal) :
    FractionalIdeal.count (CurveField f) v (codifferent f) = 0 := by
  have : v.asIdeal.IsPrime := v.isPrime
  have hΔ : codifferent f ≠ 0 := dual_ne_zero ℝ[X] (RatFunc ℝ) one_ne_zero
  have hne : differentIdeal ℝ[X] (Normalization f) ≠ ⊥ := by
    rw [← coeIdeal_ne_zero (K := CurveField f), coeIdeal_differentIdeal ℝ[X] (RatFunc ℝ)]
    exact inv_ne_zero hΔ
  rw [codifferent_eq_inv_differentIdeal, FractionalIdeal.count_inv, neg_eq_zero,
    FractionalIdeal.count_coe (CurveField f) v hne, Nat.cast_eq_zero]
  by_contra hc
  exact hr.not_dvd_differentIdeal hf a v.asIdeal ha
    ((Associates.count_ne_zero_iff_dvd hne
      (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible).1 hc)

/-- A prime of the normalization `B` whose residue field has no square root of `-1` lies over a
real point of the line: its contraction to `ℝ[x]` is generated by `x - a`. Over a nonreal point,
that is over an irreducible quadratic, the residue field contains `ℂ`. -/
theorem exists_algebraMap_X_sub_C_mem {v : HeightOneSpectrum (Normalization f)}
    (hv : ¬ IsSquare (-1 : Normalization f ⧸ v.asIdeal)) :
    ∃ a : ℝ, algebraMap ℝ[X] (Normalization f) (X - C a) ∈ v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨b, hbv, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  obtain ⟨p, hpv, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem hb0 hbv (Algebra.IsIntegral.isIntegral (R := ℝ[X]) b))
  have halg : IsAlgebraic ℝ (algebraMap ℝ[X] (Normalization f ⧸ v.asIdeal) X) := by
    refine ⟨p, hp0, ?_⟩
    rw [show (algebraMap ℝ[X] (Normalization f ⧸ v.asIdeal)) X
      = (IsScalarTower.toAlgHom ℝ ℝ[X] (Normalization f ⧸ v.asIdeal)) X from rfl,
      Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.mem_comap.1 hpv)
  obtain ⟨a, ha⟩ := Real.exists_algebraMap_eq_of_isAlgebraic hv halg
  refine ⟨a, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  change (algebraMap ℝ[X] (Normalization f ⧸ v.asIdeal)) (X - C a) = 0
  rw [map_sub, ← ha, Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, sub_self]

section Complexification

variable (f) [Fact (Irreducible (X ^ 2 + 1 : (CurveField f)[X]))]

/-- `L(i)`, the complexification of Hanselka's function field `L = ℝ(x)[t]/(f)`. -/
noncomputable abbrev ComplexCurveField : Type := AdjoinRoot (X ^ 2 + 1 : (CurveField f)[X])

/-- `B[i]`, the integral closure of the normalization `B` in `L(i)`: the coordinate ring of the
complexified normalized curve, a Dedekind domain finitely generated over `ℂ`. -/
noncomputable abbrev ComplexNormalization : Subalgebra (Normalization f) (ComplexCurveField f) :=
  integralClosure (Normalization f) (ComplexCurveField f)

instance : FiniteDimensional (CurveField f) (ComplexCurveField f) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible _).ne_zero).finite

instance : IsDedekindDomain (ComplexNormalization f) :=
  integralClosure.isDedekindDomain (Normalization f) (CurveField f) (ComplexCurveField f)

instance : IsFractionRing (ComplexNormalization f) (ComplexCurveField f) :=
  integralClosure.isFractionRing_of_finite_extension (CurveField f) (ComplexCurveField f)

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
instance : Module.Finite (Normalization f) (ComplexNormalization f) :=
  IsIntegralClosure.finite (Normalization f) (CurveField f) (ComplexCurveField f) _

instance : IsTorsionFree (Normalization f) (ComplexCurveField f) :=
  .trans_faithfulSMul (Normalization f) (CurveField f) (ComplexCurveField f)

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
instance : IsTorsionFree (Normalization f) (ComplexNormalization f) :=
  IsIntegralClosure.isTorsionFree (Normalization f) (ComplexCurveField f)

/-- `[L(i) : L] = 2`. -/
theorem finrank_complexCurveField : finrank (CurveField f) (ComplexCurveField f) = 2 := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (Fact.out : Irreducible _).ne_zero),
    AdjoinRoot.powerBasis_dim]
  compute_degree!

/-- The square root of `-1` adjoined to `L`. -/
theorem root_mul_root :
    (AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X]))
      * AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X]) = -1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 1 : (CurveField f)[X])
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
  rw [← pow_two]
  exact eq_neg_of_add_eq_zero_left h

variable {f}

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
/-- **Hanselka's Corollary 4.2** in the setting of his §5: for a monic real rooted family `f`,
irreducible over `ℝ(x)`, the codifferent `Δ = Δ(B|ℝ[x])` is `c I²` with `c ∈ L` a sum of squares
and `I` a nonzero fractional ideal of `B` — the hypothesis of Harder–Djoković
(`HeltonVinnikov/Harder.lean`).

The class-group hypothesis `hdiv` is Hanselka's Theorem 4.1 for the complexified curve: the
2-divisibility of `Cl(B[i])`, i.e. of the Jacobian, which Mathlib cannot supply and which
`HeltonVinnikov.classGroupDivisible` (`HeltonVinnikov/Hanselka.lean`) proves. Everything else is
proved here: the primes of `B` at which `Δ` could have odd order are the ones whose residue
field has no square root of `-1`, and those lie over real points of the line, where `B | ℝ[x]` is
unramified (`RealRootedFamily.not_dvd_differentIdeal`), so that `Δ` has order `0`. -/
theorem exists_spanSingleton_mul_sq_eq_codifferent (hf : f.Monic) (hr : RealRootedFamily f)
    (hdiv : ∀ C : ClassGroup (ComplexNormalization f), ∃ D, D ^ 2 = C) :
    ∃ (c : CurveField f) (I : FractionalIdeal (Normalization f)⁰ (CurveField f)),
      IsSumSq c ∧ I ≠ 0 ∧ spanSingleton _ c * I ^ 2 = codifferent f := by
  -- `i ∉ L`
  have hFi : ∀ a : CurveField f, algebraMap (CurveField f) (ComplexCurveField f) a
      ≠ AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X]) := fun a ha ↦
    not_isSquare_neg_one hf hr ⟨a, (algebraMap (CurveField f) (ComplexCurveField f)).injective (by
      rw [map_mul, ha, root_mul_root, map_neg, map_one])⟩
  -- the codifferent has even order at every prime with no square root of `-1` in its residue field
  have hΔ : codifferent f ≠ 0 := dual_ne_zero ℝ[X] (RatFunc ℝ) one_ne_zero
  have heven : ∀ v : HeightOneSpectrum (Normalization f),
      ¬ IsSquare (-1 : Normalization f ⧸ v.asIdeal) →
        Even (FractionalIdeal.count (CurveField f) v (codifferent f)) := fun v hv ↦ by
    obtain ⟨a, ha⟩ := exists_algebraMap_X_sub_C_mem hv
    rw [count_codifferent_eq_zero hf hr a ha]
    exact ⟨0, by simp⟩
  obtain ⟨c, I, hc, hcI⟩ := FractionalIdeal.isNarrowSquare_of_forall_even
    (B := ComplexNormalization f) (isUnit_two f) (root_mul_root f) hFi
    (finrank_complexCurveField f)
    hdiv hΔ heven
  exact ⟨c, I, hc, fun h ↦ hΔ (by rw [hcI, h, zero_pow two_ne_zero, mul_zero]), hcI.symm⟩

end Complexification

end HeltonVinnikov
