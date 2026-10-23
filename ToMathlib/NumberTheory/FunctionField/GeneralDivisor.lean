module

public import Mathlib.Algebra.CharZero.Infinite
public import ToMathlib.NumberTheory.FunctionField.BasePointFree
public import ToMathlib.NumberTheory.FunctionField.Differential

@[expose] public section

/-!
# A general effective divisor of degree `g` is non-special

Destined for a new file `Mathlib/NumberTheory/FunctionField/GeneralDivisor.lean`, above the
function-field development of this library (`Differential.lean` for the Riemann–Roch theorem and
`BasePointFree.lean` for a section with prescribed orders). Being a new file it costs no import of
an existing one.

* `FunctionField.Place.instInfinite`: a function field of one variable over a field of
  characteristic zero has infinitely many places — for a transcendental `t` the elements
  `t - a`, `a ∈ k`, have zeros, and no place is a zero of two of them. (Characteristic zero only
  supplies the separability of `F` over `k(t - a)` that the zero count needs.)
* `FunctionField.riemannRochDim_add_sumPlaces_ge`: if `L(E) ⊊ L(E + pᵢ)` at each of `N` distinct
  places `pᵢ` then `ℓ(E + ∑ pᵢ) ≥ ℓ(E) + N`: at each step a function of `L(E + pᵢ)` outside `L(E)`
  has its extra pole at `pᵢ`, where the previous divisor is still `E`.
* `FunctionField.exists_injective_riemannRochDim_sumPlaces_eq_one`: **the good point of the
  count**. Over an algebraically closed field of characteristic zero, for every finite set `S`
  of places and every `g ≤ genus` there are `g` distinct places `bᵢ ∉ S` with
  `ℓ(b₁ + ⋯ + b_g) = 1`. Built one place at
  a time: with `ℓ(E) = 1` and `deg E < g`, if every admissible `p` had `ℓ(E + p) = 2` then `2g`
  of them would give `ℓ(E + ∑ pᵢ) ≥ 2g + 1`, against the sharp Riemann–Roch value
  `deg E + 2g + 1 - g ≤ 2g`. No Weil differential and no canonical divisor is needed.
* `FunctionField.exists_good_section`: **the section of the good point**. For two such families
  `b₀`, `r₀` of `g` places with no place in common, some `f₀ ∈ L(nB₀ + R₀)` has poles of order
  exactly `n` at the `b₀ᵢ`, is a unit at the `r₀ⱼ`, and `nB₀ + div f₀` is the effective divisor of
  a tuple `d₀` of `ng` places: `(b₀, r₀, d₀)` then satisfies `nB₀ + R₀ ∼ A ∼ R₀ + D₀` for
  `A = nB₀ + R₀`, with the sections `1` and `f₀`.
-/

open FunctionField

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

variable [CharZero k]

/-- **A function field of one variable of characteristic zero has infinitely many places**: the
zeros of `t - a`, `a ∈ k`, for a transcendental `t`, are pairwise distinct. -/
instance Place.instInfinite : Infinite (Place k F) := by
  obtain ⟨t, ht, hfin, -⟩ := Algebra.IsFunctionField.exists_separatingElement (k := k) (F := F)
  have htr : ∀ a : k, Transcendental k (t - algebraMap k F a) := fun a h ↦
    ht (isAlgebraic_iff_isIntegral.2 (by
      simpa using (isAlgebraic_iff_isIntegral.1 h).add (isIntegral_algebraMap (x := a))))
  choose p hp using fun a : k ↦
    have := FiniteDimensional.adjoin_of_transcendental ht (htr a)
    exists_ord_pos_of_transcendental (htr a)
  refine Infinite.of_injective p fun a b hab ↦ by_contra fun hne ↦ ?_
  have h1 := hp a
  rw [hab] at h1
  have h2 := hp b
  have hne0 : ∀ c : k, t - algebraMap k F c ≠ 0 := fun c h0 ↦ (htr c) (h0 ▸ isAlgebraic_zero)
  have hsum : t - algebraMap k F b + -(t - algebraMap k F a) = algebraMap k F (a - b) := by
    rw [map_sub]; ring
  have h3 := (p b).ord_add (hne0 b) (neg_ne_zero.2 (hne0 a))
    (by rw [hsum]; exact (map_ne_zero _).2 (sub_ne_zero.2 hne))
  rw [hsum, Place.ord_algebraMap, Place.ord_neg] at h3
  have h4 := lt_min h2 h1
  lia


/-- If `L(E) ⊊ L(E + pᵢ)` at each of `N` distinct places `pᵢ`, then `ℓ(E + ∑ pᵢ) ≥ ℓ(E) + N`. -/
theorem riemannRochDim_add_sumPlaces_ge {E : Divisor k F} :
    ∀ {N : ℕ} (p : Fin N → Place k F), Function.Injective p →
      (∀ i, riemannRochSpace k E < riemannRochSpace k (E + Finsupp.single (p i) 1)) →
      riemannRochDim k E + N ≤ riemannRochDim k (E + sumPlaces p) := by
  intro N
  induction N with
  | zero => intro p _ _; simp [sumPlaces]
  | succ N ih =>
    intro p hp hlt
    have hsum : sumPlaces p = sumPlaces (p ∘ Fin.castSucc) + Finsupp.single (p (Fin.last N)) 1 := by
      simp [sumPlaces, Fin.sum_univ_castSucc]
    have ih' := ih (p ∘ Fin.castSucc) (hp.comp (Fin.castSucc_injective N)) fun i ↦ hlt _
    -- a function of `L(E + p_N)` outside `L(E)` lies outside `L(E + ∑_{i < N} pᵢ)` as well
    obtain ⟨h, hh1, hh0⟩ := IsConcreteLE.exists_of_lt (hlt (Fin.last N))
    have hne : h ≠ 0 := fun h0 ↦ hh0 (h0 ▸ zero_mem _)
    have hlt' : riemannRochSpace k (E + sumPlaces (p ∘ Fin.castSucc)) <
        riemannRochSpace k (E + sumPlaces p) := by
      refine lt_of_le_of_ne (riemannRochSpace_mono ?_) fun heq ↦ hh0 ?_
      · rw [hsum, ← add_assoc]; exact Divisor.le_add_single _ _
      · have hle : E + Finsupp.single (p (Fin.last N)) 1 ≤ E + sumPlaces p :=
          add_le_add_right (Finset.single_le_sum (f := fun i ↦ Finsupp.single (p i) (1 : ℤ))
            (fun i _ ↦ Finsupp.single_nonneg.2 zero_le_one) (Finset.mem_univ _)) E
        have hmem : h ∈ riemannRochSpace k (E + sumPlaces (p ∘ Fin.castSucc)) := by
          rw [heq]
          exact riemannRochSpace_mono hle hh1
        rw [mem_riemannRochSpace_iff_of_ne_zero hne] at hmem hh1 ⊢
        intro q
        rcases eq_or_ne q (p (Fin.last N)) with rfl | hq
        · have := hmem (p (Fin.last N))
          rwa [Finsupp.add_apply, sumPlaces_apply_of_notMem, add_zero] at this
          rintro ⟨i, hi⟩
          exact (Fin.castSucc_lt_last i).ne (hp hi)
        · have := hh1 q
          rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hq, add_zero] at this
    have := Submodule.finrank_lt_finrank_of_lt hlt'
    simp only [riemannRochDim_def] at ih' this ⊢
    lia

variable [IsAlgClosed k]

/-- **The good point of the count**: for every finite set `S` of places and every `g ≤ genus`
there are `g` distinct places outside `S` whose sum `B₀` has `ℓ(B₀) = 1`. -/
theorem exists_injective_riemannRochDim_sumPlaces_eq_one (S : Set (Place k F)) (hS : S.Finite)
    {g : ℕ} (hg : (g : ℤ) ≤ genus k F) :
    ∃ b : Fin g → Place k F, Function.Injective b ∧ (∀ i, b i ∉ S) ∧
      riemannRochDim k (sumPlaces b) = 1 := by
  induction g with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by simp [sumPlaces, riemannRochDim_zero_eq_one]⟩
  | succ j ih =>
    obtain ⟨b, hb, hbS, hℓ⟩ := ih (by push_cast at hg; lia)
    have hT : (S ∪ Set.range b).Finite := hS.union (Set.finite_range b)
    -- some place outside `S` and the `bᵢ` keeps `ℓ = 1`
    have key : ∃ p, p ∉ S ∪ Set.range b ∧
        riemannRochDim k (sumPlaces b + Finsupp.single p 1) = 1 := by
      by_contra hcon
      push Not at hcon
      -- `2g` distinct places outside the finite set
      have hg' : ((genus k F).toNat : ℤ) = genus k F := Int.toNat_of_nonneg genus_nonneg
      set n := 2 * (genus k F).toNat with hn
      let emb := Set.Infinite.natEmbedding _ hT.infinite_compl
      let p : Fin n → Place k F := fun i ↦ (emb (i : ℕ)).1
      have hp : Function.Injective p := fun i i' hii' ↦
        Fin.ext (emb.injective (Subtype.ext hii'))
      have hpT : ∀ i, p i ∉ S ∪ Set.range b := fun i ↦ (emb (i : ℕ)).2
      have hlt : ∀ i, riemannRochSpace k (sumPlaces b) <
          riemannRochSpace k (sumPlaces b + Finsupp.single (p i) 1) := fun i ↦
        lt_of_le_of_ne (riemannRochSpace_mono (Divisor.le_add_single _ _)) fun heq ↦
          hcon (p i) (hpT i) (by rw [riemannRochDim_def, ← heq, ← riemannRochDim_def, hℓ])
      have h1 := riemannRochDim_add_sumPlaces_ge p hp hlt
      have hdeg : Divisor.deg (sumPlaces b + sumPlaces p) = j + 2 * genus k F := by
        rw [map_add, deg_sumPlaces, deg_sumPlaces, Fintype.card_fin, Fintype.card_fin, hn]
        push_cast
        rw [hg']
      have h2 := riemannRochDim_eq_of_le_deg (D := sumPlaces b + sumPlaces p) (by rw [hdeg]; lia)
      rw [hdeg] at h2
      rw [hℓ] at h1
      push_cast at hg
      have h3 : (n : ℤ) = 2 * genus k F := by rw [hn]; push_cast; rw [hg']
      lia
    obtain ⟨p, hpT, hℓ'⟩ := key
    refine ⟨Fin.cons p b, Fin.cons_injective_iff.2 ⟨fun hp ↦ hpT (Or.inr hp), hb⟩, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i ↦ hbS i) i
      exact fun hp ↦ hpT (Or.inl hp)
    · rw [sumPlaces_cons, hℓ']

omit [CharZero k] in
/-- **An effective divisor of degree `N` is a sum of `N` places, with repetitions**: over an
algebraically closed field every place has degree one, so an effective divisor of positive
degree has a place in its support, which is removed one at a time. -/
theorem exists_sumPlaces_eq :
    ∀ {N : ℕ} {D : Divisor k F}, 0 ≤ D → Divisor.deg D = N →
      ∃ d : Fin N → Place k F, sumPlaces d = D := by
  intro N
  induction N with
  | zero =>
    intro D hD hdeg
    exact ⟨Fin.elim0, by
      rw [Divisor.eq_zero_of_nonneg_of_deg_nonpos hD (by rw [hdeg]; rfl)]
      simp [sumPlaces]⟩
  | succ N ih =>
    intro D hD hdeg
    -- a place in the support of `D`
    obtain ⟨p, hp⟩ : ∃ p, D p ≠ 0 := by
      by_contra h
      push Not at h
      have : D = 0 := Finsupp.ext h
      rw [this, map_zero] at hdeg
      exact absurd hdeg (by push_cast; lia)
    have hp1 : 1 ≤ D p := by have := Finsupp.le_def.1 hD p; simp only [Finsupp.coe_zero,
      Pi.zero_apply] at this; lia
    obtain ⟨d, hd⟩ := ih (D := D - Finsupp.single p 1) (Finsupp.le_def.2 fun q ↦ by
        rcases eq_or_ne q p with rfl | hq
        · simp; lia
        · have := Finsupp.le_def.1 hD q
          simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply,
            Finsupp.single_eq_of_ne hq, sub_zero] at this ⊢
          exact this)
      (by rw [map_sub, hdeg, Divisor.deg_single, Place.degree_eq_one]; push_cast; ring)
    exact ⟨Fin.cons p d, by rw [sumPlaces_cons, hd, sub_add_cancel]⟩

/-- **The section of the good point**: `f₀ ∈ L(nB₀ + R₀)` with poles of order exactly `n` on `b₀`,
a unit on `r₀`, and `nB₀ + div f₀` the divisor of a tuple `d₀` of `ng` places. -/
theorem exists_good_section {n g : ℕ} (hn : 2 ≤ n) (hg : genus k F ≤ g)
    {b₀ r₀ : Fin g → Place k F} (hb₀ : Function.Injective b₀) (hbr : ∀ i j, b₀ i ≠ r₀ j) :
    ∃ f₀ : F, f₀ ≠ 0 ∧ f₀ ∈ riemannRochSpace k (n • sumPlaces b₀ + sumPlaces r₀) ∧
      (∀ i, (b₀ i).ord f₀ = -n) ∧ (∀ j, (r₀ j).ord f₀ = 0) ∧
      ∃ d₀ : Fin (n * g) → Place k F, sumPlaces d₀ = n • sumPlaces b₀ + divisor k f₀ := by
  classical
  have hdeg : Divisor.deg (n • sumPlaces b₀) = n * g := by
    rw [map_nsmul, deg_sumPlaces, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨f₀, hf₀, hf₀0, hord⟩ := exists_forall_ord_eq_neg (D := n • sumPlaces b₀)
    (by rw [hdeg]; nlinarith) (Finset.univ.image b₀ ∪ Finset.univ.image r₀)
  have hf₀b : ∀ i, (b₀ i).ord f₀ = -n := fun i ↦ by
    rw [hord _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      Finsupp.smul_apply, sumPlaces_apply_of_injective hb₀]
    simp
  have hf₀r : ∀ j, (r₀ j).ord f₀ = 0 := fun j ↦ by
    rw [hord _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
      Finsupp.smul_apply, sumPlaces_apply_of_notMem (by rintro ⟨i, hi⟩; exact hbr i j hi)]
    simp
  refine ⟨f₀, hf₀0, riemannRochSpace_mono (le_add_of_nonneg_right (sumPlaces_nonneg r₀)) hf₀,
    hf₀b, hf₀r, exists_sumPlaces_eq ?_ ?_⟩
  · -- `nB₀ + div f₀ ≥ 0` since `f₀ ∈ L(nB₀)`
    refine Finsupp.le_def.2 fun p ↦ ?_
    have := (mem_riemannRochSpace_iff_of_ne_zero hf₀0).1 hf₀ p
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, divisor_apply]
    lia
  · rw [map_add, deg_divisor, add_zero, hdeg, Nat.cast_mul]

end FunctionField
