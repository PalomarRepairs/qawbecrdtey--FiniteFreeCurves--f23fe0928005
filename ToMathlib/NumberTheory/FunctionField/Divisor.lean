module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.RamificationInertia.Basic
public import ToMathlib.NumberTheory.FunctionField.Place

@[expose] public section

/-!
# Divisors of a function field of one variable

Destined for a new file `Mathlib/NumberTheory/FunctionField/Divisor.lean`, above
`Mathlib/NumberTheory/FunctionField/Place.lean`. Being a new file it costs no import of an
existing one; besides `Place.lean` it needs
`Mathlib/RingTheory/DedekindDomain/Factorization.lean` for `Ideal.finite_factors` and
`Mathlib/RingTheory/RamificationInertia/Basic.lean` for
`Ideal.sum_ramification_inertia_eq_finrank`.

A divisor of `F/k` is a finitely supported formal `ℤ`-combination of places. The only thing that
has to be proved before the definition of `FunctionField.divisor x` can be made is that a
function has finitely many zeros and poles, `FunctionField.Place.finite_setOf_ord_ne_zero`: for
that, the two charts of a separating element cover the places
(`FunctionField.Place.chart_le_or_chart_inv_le`), the places containing a chart are its
height-one primes (`FunctionField.Place.equivHeightOneSpectrum`), and writing `x = a / b` over
that chart confines the zeros to the primes dividing `(a)` and the poles to those dividing `(b)`,
of which there are finitely many (`Ideal.finite_factors`).

* `FunctionField.Divisor`: the group of divisors.
* `FunctionField.divisor`: the divisor of a function, `0` at `x = 0` by convention.
* `FunctionField.principalDivisors`: the subgroup of principal divisors.
* `FunctionField.Divisor.deg`: the degree, the sum of the coefficients weighted by the degrees of
  the places.
* `FunctionField.zeroDivisor` and `FunctionField.poleDivisor`: the two halves of the divisor of
  a function, its positive and negative parts `D⁺ = D ⊔ 0` and `D⁻ = -D ⊔ 0` in Mathlib's
  lattice on `Finsupp` (`Finsupp.lattice`, `Finsupp.sup_apply`; `posPart_sub_negPart`,
  `le_posPart`, `neg_le_negPart` are Mathlib's lemmas about them). The pointwise maximum of two
  divisors is likewise Mathlib's `D ⊔ E`.
* `FunctionField.Divisor.le_induction`: **induction on the divisors above a fixed one**, one
  place at a time, the measure being the degree of the difference — a nonnegative integer that
  drops by at least one at each step, every place having positive degree. Every statement about
  a pair `D ≤ D'` in the Riemann–Roch theory is proved with it.
* `FunctionField.deg_zeroDivisor_of_transcendental` and
  `FunctionField.deg_poleDivisor_of_transcendental`: **each half has degree `[F : k(t)]`** for a
  transcendental `t`, which for the zeros is the count below and for the poles is the same count
  applied to `t⁻¹`.
* `FunctionField.deg_divisor`: **a principal divisor has degree zero** (Stichtenoth I.4.11).
  The zeros of a transcendental `t` are the primes of `chart k t` over the origin `(t)` of its
  polynomial subring, and `Ideal.sum_ramification_inertia_eq_finrank` counts them, with
  multiplicity and weighted by their residue degrees, as the rank of the chart over `k[t]`,
  which is `[F : k(t)]`; the poles of `t` are the zeros of `t⁻¹`, and `k⟮t⁻¹⟯ = k⟮t⟯`, so the
  same count applies and the two cancel. Mathlib's theorem replaces Stichtenoth's separate
  proof that the pole divisor has degree `[F : k(t)]`.
* `FunctionField.Divisor.congr`: **the divisors do not see the presentation of the constants**
  — when `k'` is the image of `k`, the divisor groups over `k` and over `k'` are identified,
  compatibly with the divisors of functions, the principal divisors and the degree. Applied to
  the copy `⊥` of `k` inside `F`, this transports the divisor theory between universes.
-/

open IsDedekindDomain

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Place

section Finite

variable [Algebra.IsFunctionField k F] {B : Subalgebra k F} [IsDedekindDomain B]
  [IsFractionRing B F]

omit [Algebra.IsFunctionField k F] in
/-- If a quotient `a / b` of elements of a Dedekind subring `B` is not regular at the place of a
height-one prime `v` of `B`, then `v` divides the denominator. -/
theorem mem_asIdeal_of_div_notMem (v : HeightOneSpectrum B) (a b : B)
    (h : algebraMap B F a / algebraMap B F b ∉ ofHeightOneSpectrum (k := k) v) :
    b ∈ v.asIdeal := by
  by_contra hbv
  -- No `b ≠ 0` is needed: at `b = 0` the quotient is `0`, which lies in every place.
  rcases eq_or_ne b 0 with rfl | hb
  · refine h ?_
    rw [map_zero, div_zero]
    exact (ofHeightOneSpectrum (k := k) v).asValuationSubring.zero_mem
  refine h ?_
  rw [div_eq_mul_inv]
  refine (ofHeightOneSpectrum v).asValuationSubring.mul_mem _ _
    (le_toSubalgebra_ofHeightOneSpectrum v a.2) ?_
  rw [asValuationSubring_ofHeightOneSpectrum]
  exact (HeightOneSpectrum.inv_algebraMap_mem_valuationSubringAtPrime_iff v hb).2 hbv

/-- A function has finitely many zeros and poles among the places containing a fixed Dedekind
subring with fraction field `F`. -/
theorem finite_setOf_le_and_ord_ne_zero (x : F) :
    {p : Place k F | B ≤ p.toSubalgebra ∧ p.ord x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := B) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hab
    exact hx hab.symm
  have hspan : ∀ c : B, c ≠ 0 → (Ideal.span {c} : Ideal B) ≠ ⊥ := fun c hc ↦ by
    simpa [Ideal.span_singleton_eq_bot] using hc
  refine Set.Finite.subset (Set.Finite.image (ofHeightOneSpectrum (k := k))
    ((Ideal.finite_factors (hspan a ha0)).union (Ideal.finite_factors (hspan b hb0)))) ?_
  rintro p ⟨hle, hord⟩
  obtain ⟨v, hv⟩ := p.exists_valuationSubringAtPrime_eq (B := B) fun c ↦ hle c.2
  have hpv : ofHeightOneSpectrum (k := k) v = p := Place.ext hv
  refine ⟨v, ?_, hpv⟩
  rcases lt_or_gt_of_ne hord with hlt | hgt
  · exact Or.inr (Ideal.dvd_span_singleton.2 (mem_asIdeal_of_div_notMem v a b
      (by rw [hpv, hab]; exact p.ord_neg_iff.1 hlt)))
  · exact Or.inl (Ideal.dvd_span_singleton.2 (mem_asIdeal_of_div_notMem v b a
      (by rw [hpv, ← inv_div, hab]; exact p.ord_pos_iff.1 hgt)))

end Finite

variable [Algebra.IsFunctionField k F]

/-- A function of a function field has finitely many zeros and poles. -/
theorem finite_setOf_ord_ne_zero (x : F) : {p : Place k F | p.ord x ≠ 0}.Finite := by
  obtain ⟨t, ht, hfin, hsep⟩ := Algebra.IsFunctionField.exists_separatingElement (k := k) (F := F)
  have := hfin
  have := hsep
  have h₁ : IsDedekindDomain (chart k t) := isDedekindDomain_chart ht
  have h₂ : IsFractionRing (chart k t) F := isFractionRing_chart
  have h₃ : IsDedekindDomain (chart k t⁻¹) := isDedekindDomain_chart_inv ht
  have h₄ : IsFractionRing (chart k t⁻¹) F := isFractionRing_chart_inv
  refine Set.Finite.subset ((finite_setOf_le_and_ord_ne_zero (B := chart k t) x).union
    (finite_setOf_le_and_ord_ne_zero (B := chart k t⁻¹) x)) fun p hp ↦ ?_
  rcases p.chart_le_or_chart_inv_le t with h | h
  · exact Or.inl ⟨h, hp⟩
  · exact Or.inr ⟨h, hp⟩

end Place

variable (k F) in
/-- The group of divisors of `F/k`: the free abelian group on the places. -/
abbrev Divisor := Place k F →₀ ℤ

/-- The degree of a divisor: the sum of its coefficients, each weighted by the degree of the
place. -/
noncomputable def Divisor.deg : Divisor k F →+ ℤ :=
  Finsupp.liftAddHom fun p ↦ AddMonoidHom.mulRight (p.degree : ℤ)

theorem Divisor.deg_apply (D : Divisor k F) :
    Divisor.deg D = D.sum fun p n ↦ n * p.degree :=
  rfl

@[simp]
theorem Divisor.deg_single (p : Place k F) (n : ℤ) :
    Divisor.deg (Finsupp.single p n) = n * p.degree := by
  simp [Divisor.deg_apply, Finsupp.sum_single_index]

namespace Divisor

theorem sub_single_le (D : Divisor k F) (p : Place k F) : D - Finsupp.single p 1 ≤ D :=
  Finsupp.le_def.2 fun q ↦ by
    simp only [Finsupp.sub_apply]
    rcases eq_or_ne p q with rfl | h
    · simp only [Finsupp.single_eq_same]; lia
    · simp only [Finsupp.single_eq_of_ne' h]; lia

theorem le_add_single (D : Divisor k F) (p : Place k F) : D ≤ D + Finsupp.single p 1 :=
  Finsupp.le_def.2 fun q ↦ by
    rcases eq_or_ne q p with rfl | hq
    · simp
    · simp [hq]

end Divisor

/-- The divisor `∑ᵢ [bᵢ]` of a tuple of places, each with multiplicity one. -/
noncomputable def sumPlaces {ι : Type*} [Fintype ι] (b : ι → Place k F) : Divisor k F :=
  ∑ i, Finsupp.single (b i) 1

/-- A sum of places, each with multiplicity one, vanishes off the places. -/
theorem sumPlaces_apply_of_notMem {ι : Type*} [Fintype ι] {b : ι → Place k F} {q : Place k F}
    (hq : q ∉ Set.range b) : sumPlaces b q = 0 := by
  rw [sumPlaces, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne fun h ↦ hq ⟨i, h.symm⟩

theorem sumPlaces_nonneg {ι : Type*} [Fintype ι] (b : ι → Place k F) : 0 ≤ sumPlaces b :=
  Finset.sum_nonneg fun _ _ ↦ Finsupp.single_nonneg.2 zero_le_one

/-- Putting a place in front of a tuple adds it, with multiplicity one, to the sum. -/
theorem sumPlaces_cons {N : ℕ} (p : Place k F) (b : Fin N → Place k F) :
    sumPlaces (Fin.cons p b : Fin (N + 1) → Place k F) = sumPlaces b + Finsupp.single p 1 := by
  simp only [sumPlaces, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  exact add_comm _ _

/-- A sum of distinct places takes the value one at each of them. -/
theorem sumPlaces_apply_of_injective {ι : Type*} [Fintype ι] {b : ι → Place k F}
    (hb : Function.Injective b) (i : ι) : sumPlaces b (b i) = 1 := by
  classical
  rw [sumPlaces, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (f := fun j ↦ Finsupp.single (b j) (1 : ℤ) (b i)) i
      (fun j _ hj ↦ Finsupp.single_eq_of_ne (hb.ne hj).symm)
      (fun h ↦ (h (Finset.mem_univ i)).elim), Finsupp.single_eq_same]

/-- A sum of places takes a value at least one at each of them. -/
theorem one_le_sumPlaces_apply {ι : Type*} [Fintype ι] (b : ι → Place k F) (i : ι) :
    1 ≤ sumPlaces b (b i) := by
  classical
  rw [sumPlaces, Finsupp.finsetSum_apply]
  have h := Finset.single_le_sum (f := fun j ↦ Finsupp.single (b j) (1 : ℤ) (b i))
    (fun j _ ↦ by simp only [Finsupp.single_apply]; split_ifs <;> simp) (Finset.mem_univ i)
  simpa using h

/-- The degree of a sum of `k`-rational places, each with multiplicity one, is their number. -/
theorem deg_sumPlaces [Algebra.IsFunctionField k F] [IsAlgClosed k] {ι : Type*} [Fintype ι]
    (b : ι → Place k F) :
    Divisor.deg (sumPlaces b) = Fintype.card ι := by
  simp [sumPlaces, Divisor.deg_single, Place.degree_eq_one]


variable [Algebra.IsFunctionField k F]

variable (k) in
/-- The divisor of a function: its order at each place. By convention `divisor k 0 = 0`. -/
noncomputable def divisor (x : F) : Divisor k F :=
  Finsupp.ofSupportFinite (fun p ↦ p.ord x) (Place.finite_setOf_ord_ne_zero x)

@[simp]
theorem divisor_apply (x : F) (p : Place k F) : divisor k x p = p.ord x := rfl

@[simp]
theorem divisor_zero : divisor k (0 : F) = 0 := by ext p; simp

@[simp]
theorem divisor_one : divisor k (1 : F) = 0 := by ext p; simp

theorem divisor_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    divisor k (x * y) = divisor k x + divisor k y := by
  ext p
  simp [Place.ord_mul p hx hy]

@[simp]
theorem divisor_inv (x : F) : divisor k x⁻¹ = -divisor k x := by ext p; simp

@[simp]
theorem divisor_neg (x : F) : divisor k (-x) = divisor k x := by ext p; simp

@[simp]
theorem divisor_algebraMap (a : k) : divisor k (algebraMap k F a) = 0 := by ext p; simp

variable (k) in
/-- The divisor of zeros of a function: the positive part `D⁺ = D ⊔ 0` of its divisor. -/
noncomputable def zeroDivisor (x : F) : Divisor k F := (divisor k x)⁺

variable (k) in
/-- The pole divisor of a function: the negative part `D⁻ = -D ⊔ 0` of its divisor, an effective
divisor whose value at a place is the order of the pole there. -/
noncomputable def poleDivisor (x : F) : Divisor k F := (divisor k x)⁻

@[simp]
theorem zeroDivisor_apply (x : F) (p : Place k F) : zeroDivisor k x p = max (p.ord x) 0 := rfl

@[simp]
theorem poleDivisor_apply (x : F) (p : Place k F) : poleDivisor k x p = max (-p.ord x) 0 := rfl

theorem zeroDivisor_nonneg (x : F) : 0 ≤ zeroDivisor k x := posPart_nonneg _

theorem poleDivisor_nonneg (x : F) : 0 ≤ poleDivisor k x := negPart_nonneg _

/-- The poles of a function are bounded by its pole divisor. -/
theorem neg_poleDivisor_le_divisor (x : F) : -poleDivisor k x ≤ divisor k x :=
  neg_le.1 (neg_le_negPart _)

theorem poleDivisor_eq_zeroDivisor_inv (x : F) : poleDivisor k x = zeroDivisor k x⁻¹ := by
  rw [zeroDivisor, divisor_inv, poleDivisor, posPart_neg]

section Degree

open IntermediateField Module
open scoped IntermediateField.algebraAdjoinAdjoin

variable {t : F} (ht : Transcendental k t)
  [FiniteDimensional (↥k⟮t⟯) F] [Algebra.IsSeparable (↥k⟮t⟯) F]

include ht in
/-- The height-one prime of the chart of `t` attached to a prime lying over the origin. -/
noncomputable def heightOneSpectrumOfPrimesOver
    (q : (adjoinOrigin k t).primesOver ↥(chart k t)) : HeightOneSpectrum ↥(chart k t) :=
  ⟨q.1, q.2.1, ne_bot_of_mem_primesOver ht q.2⟩

omit [Algebra.IsFunctionField k F] [FiniteDimensional (↥k⟮t⟯) F]
  [Algebra.IsSeparable (↥k⟮t⟯) F] in
@[simp]
theorem asIdeal_heightOneSpectrumOfPrimesOver
    (q : (adjoinOrigin k t).primesOver ↥(chart k t)) :
    (heightOneSpectrumOfPrimesOver ht q).asIdeal = q.1 :=
  rfl

set_option maxHeartbeats 1000000 in
-- The instance searches through the two quotient rings are deep; the default budgets are not
-- enough for them.
set_option synthInstance.maxHeartbeats 400000 in
attribute [local instance] Ideal.Quotient.field in
include ht in
/-- **The divisor of zeros of a transcendental element has degree `[F : k(t)]`.** The zeros of
`t` are exactly the places lying over the origin of its chart, and the ramification and inertia
there are the order of vanishing and the degree of the place. -/
theorem sum_ord_mul_degree_eq_finrank :
    ∑ p ∈ (divisor k t).support.filter (fun p ↦ 0 < p.ord t), p.ord t * (p.degree : ℤ)
      = Module.finrank (↥k⟮t⟯) F := by
  have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  have hgen0 : chartGen k t ≠ 0 := fun h ↦ ht0 (congrArg (fun z : ↥(chart k t) ↦ (z : F)) h)
  have := isDedekindDomain_chart ht
  have := isFractionRing_chart (k := k) (t := t)
  have hmax := isMaximal_adjoinOrigin ht
  have := hmax.isPrime
  have := module_finite_chart ht
  have := module_free_chart ht
  have hmapne : (adjoinOrigin k t).map (algebraMap ↥(Algebra.adjoin k {t}) ↥(chart k t)) ≠ ⊥ := by
    rw [map_adjoinOrigin, Ne, Ideal.span_singleton_eq_bot]
    exact hgen0
  have key := Ideal.sum_ramification_inertia_eq_finrank (adjoinOrigin k t) ↥(chart k t)
  rw [finrank_chart ht] at key
  rw [← key, Nat.cast_sum]
  refine (Finset.sum_bij (fun q _ ↦ Place.ofHeightOneSpectrum (k := k)
    (heightOneSpectrumOfPrimesOver ht q)) ?_ ?_ ?_ ?_).symm
  · -- a prime over the origin is a zero of `t`
    rintro q -
    have hmem : chartGen k t ∈ q.1 := by
      have hover := q.2.2.over
      have : adjoinGen k t ∈ q.1.under ↥(Algebra.adjoin k {t}) := by
        rw [← hover]; exact Ideal.subset_span rfl
      simpa [Ideal.under, Ideal.mem_comap] using this
    have hpos : 0 < (Place.ofHeightOneSpectrum (k := k)
        (heightOneSpectrumOfPrimesOver ht q)).ord t := by
      simpa using (Place.ord_pos_iff_mem_asIdeal (k := k)
        (heightOneSpectrumOfPrimesOver ht q) hgen0).2 hmem
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, divisor_apply]
    exact ⟨hpos.ne', hpos⟩
  · rintro q - q' - h
    exact Subtype.ext congr(($(Place.ofHeightOneSpectrum_injective h)).asIdeal)
  · -- conversely a zero of `t` is a place of the chart lying over the origin
    rintro p hp
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, divisor_apply] at hp
    have hmem : t ∈ p := by
      rcases p.asValuationSubring.mem_or_inv_mem t with h | h
      · exact h
      · exact absurd h (p.ord_pos_iff.1 hp.2)
    have hle : chart k t ≤ p.toSubalgebra := chart_le hmem p.mem_of_isIntegral
    obtain ⟨v, hv⟩ := p.exists_valuationSubringAtPrime_eq (B := ↥(chart k t)) fun b ↦ hle b.2
    have hpv : Place.ofHeightOneSpectrum (k := k) v = p := Place.ext hv
    have hgenmem : chartGen k t ∈ v.asIdeal := by
      refine (Place.ord_pos_iff_mem_asIdeal (k := k) v hgen0).1 ?_
      rw [hpv]
      simpa using hp.2
    have hover : v.asIdeal ∈ (adjoinOrigin k t).primesOver ↥(chart k t) := by
      refine ⟨v.isPrime, ⟨hmax.eq_of_le
        ((Ideal.IsPrime.under (P := v.asIdeal) ↥(Algebra.adjoin k {t})).ne_top) ?_⟩⟩
      rw [adjoinOrigin, Ideal.span_le, Set.singleton_subset_iff]
      simpa [Ideal.under, Ideal.mem_comap] using hgenmem
    refine ⟨⟨v.asIdeal, hover⟩, Finset.mem_univ _, ?_⟩
    rw [← hpv]
    congr 1
  · -- ramification is the order of vanishing, inertia the degree of the place
    rintro q -
    have hqmax : q.1.IsMaximal := (heightOneSpectrumOfPrimesOver ht q).isMaximal
    have hram : (q.1.ramificationIdx ↥(Algebra.adjoin k {t}) : ℤ)
        = (Place.ofHeightOneSpectrum (k := k) (heightOneSpectrumOfPrimesOver ht q)).ord t := by
      have hord := Place.ord_ofHeightOneSpectrum_algebraMap (k := k)
        (heightOneSpectrumOfPrimesOver ht q) hgen0
      rw [algebraMap_chartGen] at hord
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (adjoinOrigin k t) q.1 hmapne,
        map_adjoinOrigin, hord, asIdeal_heightOneSpectrumOfPrimesOver]
    have hin : (q.1.inertiaDeg ↥(Algebra.adjoin k {t}) : ℤ)
        = ((Place.ofHeightOneSpectrum (k := k)
            (heightOneSpectrumOfPrimesOver ht q)).degree : ℤ) := by
      rw [Place.degree_ofHeightOneSpectrum, asIdeal_heightOneSpectrumOfPrimesOver,
        Ideal.inertiaDeg_eq_of_isMaximal (adjoinOrigin k t) q.1,
        ← Module.finrank_mul_finrank k (↥(Algebra.adjoin k {t}) ⧸ adjoinOrigin k t)
          (↥(chart k t) ⧸ q.1), finrank_quotient_adjoinOrigin ht]
      push_cast
      ring
    push_cast
    rw [hram, hin]

include ht in
/-- **A transcendental element has a zero.** The zeros of `t` are counted, with multiplicity and
weighted by the degrees of the places, by `[F : k(t)]`, which is not zero. -/
theorem exists_ord_pos_of_transcendental : ∃ p : Place k F, 0 < p.ord t := by
  by_contra h
  push Not at h
  have hsum := sum_ord_mul_degree_eq_finrank ht
  rw [Finset.filter_false_of_mem fun p _ ↦ not_lt.2 (h p), Finset.sum_empty] at hsum
  have : 0 < Module.finrank (↥k⟮t⟯) F := Module.finrank_pos
  lia

include ht in
/-- **A transcendental element has a pole**: the poles of `t` are the zeros of `t⁻¹`. -/
theorem exists_ord_neg_of_transcendental : ∃ p : Place k F, p.ord t < 0 := by
  have := finiteDimensional_adjoin_inv k t
  have := isSeparable_adjoin_inv k t
  obtain ⟨p, hp⟩ := exists_ord_pos_of_transcendental ht.inv
  exact ⟨p, by simpa using hp⟩

include ht in
/-- **A principal divisor has degree zero** (Stichtenoth I.4.11), for a transcendental element:
its zeros and its poles both number `[F : k(t)]`, the poles of `t` being the zeros of `t⁻¹` and
`k⟮t⁻¹⟯` being `k⟮t⟯`. -/
theorem deg_divisor_of_transcendental : Divisor.deg (divisor k t) = 0 := by
  have hinv : (k⟮t⁻¹⟯ : IntermediateField k F) = k⟮t⟯ := adjoin_simple_inv t
  have := finiteDimensional_adjoin_inv k t
  have := isSeparable_adjoin_inv k t
  have hrank : Module.finrank ↥k⟮t⁻¹⟯ F = Module.finrank ↥k⟮t⟯ F := by rw [hinv]
  have hz := sum_ord_mul_degree_eq_finrank ht
  have hp := sum_ord_mul_degree_eq_finrank ht.inv
  rw [hrank] at hp
  simp only [Place.ord_inv, divisor_inv, Finsupp.support_neg, neg_pos] at hp
  rw [Divisor.deg_apply, Finsupp.sum,
    ← Finset.sum_filter_add_sum_filter_not (divisor k t).support (fun p ↦ 0 < p.ord t)]
  have hnot : (divisor k t).support.filter (fun p ↦ ¬ 0 < p.ord t)
      = (divisor k t).support.filter (fun p ↦ p.ord t < 0) :=
    Finset.filter_congr fun p hp' ↦ by
      simp only [Finsupp.mem_support_iff, divisor_apply] at hp'
      constructor <;> intro h <;> lia
  rw [hnot]
  simp only [divisor_apply] at hz hp ⊢
  rw [hz]
  have hpoles : ∑ p ∈ (divisor k t).support.filter (fun p ↦ p.ord t < 0),
      p.ord t * (p.degree : ℤ) = -Module.finrank ↥k⟮t⟯ F := by
    rw [← hp, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hpoles]
  lia

include ht in
/-- **The divisor of zeros of a transcendental element has degree `[F : k(t)]`**: it is the
count of `FunctionField.sum_ord_mul_degree_eq_finrank`, repackaged as a divisor. -/
theorem deg_zeroDivisor_of_transcendental :
    Divisor.deg (zeroDivisor k t) = Module.finrank (↥k⟮t⟯) F := by
  -- the positive part is supported on the support of the divisor
  have hsupp : (divisor k t)⁺.support ⊆ (divisor k t).support := fun p hp ↦ by
    rw [Finsupp.mem_support_iff] at hp ⊢
    exact fun h ↦ hp (by change max (divisor k t p) 0 = 0; rw [h, max_self])
  rw [← sum_ord_mul_degree_eq_finrank ht, zeroDivisor, Divisor.deg_apply,
    Finsupp.sum_of_support_subset _ hsupp (fun p n ↦ n * (p.degree : ℤ)) (fun _ _ ↦ zero_mul _),
    ← Finset.sum_filter_add_sum_filter_not (divisor k t).support (fun p ↦ 0 < p.ord t)]
  have h₁ : ∀ p ∈ (divisor k t).support.filter (fun p ↦ 0 < p.ord t),
      (divisor k t)⁺ p * (p.degree : ℤ) = p.ord t * (p.degree : ℤ) := fun p hp ↦ by
    simp only [Finset.mem_filter] at hp
    change max (divisor k t p) 0 * _ = _
    rw [divisor_apply, max_eq_left hp.2.le]
  have h₂ : ∀ p ∈ (divisor k t).support.filter (fun p ↦ ¬ 0 < p.ord t),
      (divisor k t)⁺ p * (p.degree : ℤ) = 0 := fun p hp ↦ by
    simp only [Finset.mem_filter, not_lt] at hp
    change max (divisor k t p) 0 * _ = _
    rw [divisor_apply, max_eq_right hp.2, zero_mul]
  rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, Finset.sum_const_zero, add_zero]

include ht in
/-- **The pole divisor of a transcendental element has degree `[F : k(t)]`**: the poles of `t`
are the zeros of `t⁻¹`, and `k⟮t⁻¹⟯ = k⟮t⟯`. -/
theorem deg_poleDivisor_of_transcendental :
    Divisor.deg (poleDivisor k t) = Module.finrank (↥k⟮t⟯) F := by
  have hinv : (k⟮t⁻¹⟯ : IntermediateField k F) = k⟮t⟯ := adjoin_simple_inv t
  have := finiteDimensional_adjoin_inv k t
  have := isSeparable_adjoin_inv k t
  rw [poleDivisor_eq_zeroDivisor_inv, deg_zeroDivisor_of_transcendental ht.inv, hinv]

end Degree

/-- A constant has neither zeros nor poles: it and its inverse are integral over `k`, so they
lie in every place. -/
theorem divisor_eq_zero_of_isAlgebraic {x : F} (hx : IsAlgebraic k x) : divisor k x = 0 := by
  ext p
  simpa using p.ord_eq_zero_of_isAlgebraic hx

/-- **A function with no poles is a constant** (Stichtenoth I.4.6). In characteristic zero
every transcendental element is a separating element, which is what makes the chart of its
inverse a Dedekind domain; outside characteristic zero the same proof needs a separating
element at `x`. -/
theorem isAlgebraic_of_forall_ord_nonneg [CharZero k] {x : F}
    (hx : ∀ p : Place k F, 0 ≤ p.ord x) : IsAlgebraic k x := by
  by_contra h
  have hx' : Transcendental k x := h
  have := Algebra.IsFunctionField.finiteDimensional_adjoin hx'
  have := Algebra.IsFunctionField.isSeparable_adjoin hx'
  obtain ⟨p, hp⟩ := exists_ord_neg_of_transcendental hx'
  exact absurd (hx p) (not_le.2 hp)

/-- A function field of one variable has at least one place: its separating element has a
zero. -/
instance : Nonempty (Place k F) := by
  obtain ⟨t, ht, hfin, hsep⟩ := Algebra.IsFunctionField.exists_separatingElement (k := k) (F := F)
  have := hfin
  have := hsep
  exact ⟨(exists_ord_pos_of_transcendental ht).choose⟩

/-- **A principal divisor has degree zero** (Stichtenoth I.4.11). In characteristic zero every
transcendental element is a separating element, which is what makes its two charts Dedekind
domains; outside characteristic zero the same proof needs a separating element at `x`. -/
theorem deg_divisor [CharZero k] (x : F) : Divisor.deg (divisor k x) = 0 := by
  by_cases hx : Transcendental k x
  · have := Algebra.IsFunctionField.finiteDimensional_adjoin hx
    have := Algebra.IsFunctionField.isSeparable_adjoin hx
    exact deg_divisor_of_transcendental hx
  · rw [divisor_eq_zero_of_isAlgebraic (not_not.1 hx), map_zero]

open IntermediateField in
/-- **The pole divisor of a transcendental element has degree `[F : k(x)]`.** In characteristic
zero every transcendental element is a separating element; outside characteristic zero the same
proof needs a separating element at `x`. -/
theorem deg_poleDivisor [CharZero k] {x : F} (hx : Transcendental k x) :
    Divisor.deg (poleDivisor k x) = Module.finrank (↥k⟮x⟯) F := by
  have := Algebra.IsFunctionField.finiteDimensional_adjoin hx
  have := Algebra.IsFunctionField.isSeparable_adjoin hx
  exact deg_poleDivisor_of_transcendental hx

omit [Algebra.IsFunctionField k F] in
/-- An effective divisor has nonnegative degree. -/
theorem Divisor.deg_nonneg {D : Divisor k F} (hD : 0 ≤ D) : 0 ≤ Divisor.deg D := by
  rw [Divisor.deg_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun p _ ↦
    mul_nonneg (by simpa using Finsupp.le_def.1 hD p) (Int.natCast_nonneg _)

/-- An effective divisor of degree at most zero is zero: every place has positive degree. -/
theorem Divisor.eq_zero_of_nonneg_of_deg_nonpos {D : Divisor k F} (hD : 0 ≤ D)
    (h : Divisor.deg D ≤ 0) : D = 0 := by
  ext q
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hq
  have hq0 : 0 < D q := lt_of_le_of_ne (by simpa using Finsupp.le_def.1 hD q) (Ne.symm hq)
  have hsingle : D q * (q.degree : ℤ) ≤ Divisor.deg D := by
    rw [Divisor.deg_apply, Finsupp.sum]
    exact Finset.single_le_sum (f := fun p : Place k F ↦ D p * (p.degree : ℤ))
      (fun p _ ↦ mul_nonneg (by simpa using Finsupp.le_def.1 hD p) (Int.natCast_nonneg _))
      (Finsupp.mem_support_iff.2 hq0.ne')
  have : 0 < D q * (q.degree : ℤ) := mul_pos hq0 (by exact_mod_cast q.degree_pos)
  lia

/-- **Induction on the divisors above a fixed one**, one place at a time: a property that holds
at `D` and survives the addition of a place holds at every `E ≥ D`. The measure is
`deg (E - D)`, a nonnegative integer that drops by `deg p ≥ 1` at each step. -/
theorem Divisor.le_induction {D : Divisor k F} {P : Divisor k F → Prop} (hD : P D)
    (step : ∀ E : Divisor k F, D ≤ E → ∀ p : Place k F, P E → P (E + Finsupp.single p 1))
    {E : Divisor k F} (h : D ≤ E) : P E := by
  suffices H : ∀ (n : ℕ) (E : Divisor k F), D ≤ E → (Divisor.deg (E - D)).toNat ≤ n → P E from
    H _ E h le_rfl
  intro n
  induction n with
  | zero =>
    intro E hle hn
    have hzero : E - D = 0 :=
      Divisor.eq_zero_of_nonneg_of_deg_nonpos (sub_nonneg.2 hle)
        (Int.toNat_eq_zero.1 (Nat.le_zero.1 hn))
    rw [sub_eq_zero] at hzero
    subst hzero
    exact hD
  | succ n ih =>
    intro E hle hn
    rcases eq_or_ne E D with rfl | hne
    · exact hD
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 (sub_ne_zero.2 hne)
    have hppos : 0 < (E - D) p :=
      lt_of_le_of_ne (by simpa using Finsupp.le_def.1 (sub_nonneg.2 hle) p)
        (Ne.symm (Finsupp.mem_support_iff.1 hp))
    obtain ⟨E', rfl⟩ : ∃ E', E = E' + Finsupp.single p 1 :=
      ⟨E - Finsupp.single p 1, by abel⟩
    have hdegp : (1 : ℤ) ≤ p.degree := by exact_mod_cast p.degree_pos
    have hle' : D ≤ E' := Finsupp.le_def.2 fun q ↦ by
      have hq := Finsupp.le_def.1 hle q
      rcases eq_or_ne q p with rfl | hqp
      · simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hppos ⊢
        lia
      · simpa [Finsupp.single_apply, hqp] using hq
    have hdeg : Divisor.deg (E' + Finsupp.single p 1 - D)
        = Divisor.deg (E' - D) + p.degree := by
      rw [show E' + Finsupp.single p 1 - D = (E' - D) + Finsupp.single p 1 by abel,
        map_add, Divisor.deg_single]
      ring
    have hn' : (Divisor.deg (E' - D)).toNat ≤ n := by
      have h0 : 0 ≤ Divisor.deg (E' - D) := Divisor.deg_nonneg (sub_nonneg.2 hle')
      rw [hdeg] at hn
      lia
    exact step E' hle' p (ih E' hle' hn')


variable (k F) in
/-- The principal divisors: the divisors of functions. -/
noncomputable def principalDivisors : AddSubgroup (Divisor k F) where
  carrier := Set.range (divisor k : F → Divisor k F)
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨y, by simp⟩
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨x, by simp⟩
    exact ⟨x * y, divisor_mul hx hy⟩
  zero_mem' := ⟨1, divisor_one⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x⁻¹, divisor_inv x⟩

/-! ### Change of constants -/

section ChangeOfConstants

variable {k' : Type*} [Field k'] [Algebra k' F] [Algebra k k'] [IsScalarTower k k' F]
  [Algebra.IsFunctionField k' F] (hk : Function.Surjective (algebraMap k k'))

/-- **The divisors do not see the presentation of the constants**: when `k'` is the image of `k`,
the divisor groups over `k` and over `k'` are identified along
`FunctionField.Place.equivOfSurjective`. -/
noncomputable def Divisor.congr : Divisor k F ≃+ Divisor k' F :=
  Finsupp.domCongr (Place.equivOfSurjective hk)

omit [Algebra.IsFunctionField k F] [Algebra.IsFunctionField k' F] in
@[simp]
theorem Divisor.congr_apply (D : Divisor k F) (q : Place k' F) :
    Divisor.congr hk D q = D ((Place.equivOfSurjective hk).symm q) :=
  Finsupp.equivMapDomain_apply _ _ _

omit [Algebra.IsFunctionField k F] [Algebra.IsFunctionField k' F] in
@[simp]
theorem Divisor.congr_single (p : Place k F) (n : ℤ) :
    Divisor.congr hk (Finsupp.single p n) = Finsupp.single (Place.equivOfSurjective hk p) n :=
  Finsupp.equivMapDomain_single _ _ _

/-- The divisor of a function is the same over `k` and over `k'`. -/
@[simp]
theorem Divisor.congr_divisor (x : F) : Divisor.congr hk (divisor k x) = divisor k' x := by
  ext q
  rw [Divisor.congr_apply, divisor_apply, divisor_apply, Place.ord_equivOfSurjective_symm]

theorem map_congr_principalDivisors :
    (principalDivisors k F).map (Divisor.congr (F := F) hk) = principalDivisors k' F := by
  ext D
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (Divisor.congr_divisor hk x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨divisor k x, ⟨x, rfl⟩, Divisor.congr_divisor hk x⟩

omit [Algebra.IsFunctionField k F] [Algebra.IsFunctionField k' F] in
/-- The degree of a divisor is the same over `k` and over `k'`, since each place has the same
degree over both (`FunctionField.Place.degree_equivOfSurjective`). -/
@[simp]
theorem Divisor.deg_congr (D : Divisor k F) :
    Divisor.deg (Divisor.congr hk D) = Divisor.deg D := by
  induction D using Finsupp.induction with
  | zero => simp
  | single_add p n D _ _ ih =>
    rw [map_add, map_add, map_add, ih, Divisor.congr_single, Divisor.deg_single,
      Divisor.deg_single, Place.degree_equivOfSurjective]

end ChangeOfConstants

end FunctionField
