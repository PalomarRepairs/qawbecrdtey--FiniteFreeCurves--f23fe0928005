module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Three bounds on a sum of squares

All three are destined for `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean`, which already
imports `Mathlib/Algebra/Order/BigOperators/Group/Finset.lean`, the home of `Finset.sum_pos'`,
and whose own `Finset.sum_sq_le_sq_sum_of_nonneg` and `Finset.sum_mul_sq_le_sq_mul_sq` are what
the second and third proofs use; the merge would cost no new import.

`Finset.sum_pos'` says that a sum of nonnegative terms is positive as soon as one of them is,
and over an ordered ring the squares supply the nonnegativity: `∑ᵢ f i ^ 2` is positive exactly
when `f ≠ 0`. This is the shape in which the positivity of a squared Euclidean norm is used
throughout `FiniteFreeCurves/` — for the score (`sum_sq_score_pos`, `Score/Def.lean`) and for
the centered root vector (`sum_sq_balance_pos`, `Polynomial/Statistics.lean`), which had the
same two-line proof until it was extracted here.

`Finset.sum_mul_add_sum_mul_sq_le` is the Cauchy--Schwarz inequality
`Finset.sum_mul_sq_le_sq_mul_sq` for two families at once, that is on the disjoint union of two
index sets. It is what a velocity `w = u ⊕ v ∈ ℝⁿ ⊕ ℝⁿ` needs, and it is stated here rather than
applied at each use site because `Finset.disjSum` and `Sum.elim` would otherwise appear in the
middle of an argument about root vectors.

`Finset.sum_sq_le_of_one_le`: natural weights at least `1` on a finset with at least two
elements, of total `N`, satisfy `∑ᵢ f i ^ 2 ≤ (N - 1) ^ 2 + 1`. The extreme configuration is
one weight `N - 1` and one weight `1`, and `Finset.exists_eq_sub_one_of_sum_sq_eq` says that
equality forces it — with no lower bound on `N`, since at `N = 2` the only configuration is
all-ones on two indices, where `N - 1 = 1` is again the largest weight. This is the discrete
convexity behind "merging two parts of a composition increases `∑ⱼ rⱼ²`".

The two theorems split their weights at *different* indices, which is why the shared step is
stated at an arbitrary one: the inequality needs only some element of the finset, the equality
case needs the largest weight.
-/

open Finset

/-- A sum of squares over a `Fintype` is positive unless the summand vanishes identically. -/
theorem Fintype.sum_sq_pos_of_ne_zero {ι R : Type*} [Fintype ι] [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {f : ι → R} (hf : f ≠ 0) : 0 < ∑ i, f i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
  exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, mem_univ i, sq_pos_iff.2 hi⟩

/-- **Cauchy--Schwarz** for two families at once: the pairing of `(f₁, f₂)` with `(g₁, g₂)` on
the disjoint union of the two index sets. -/
theorem Finset.sum_mul_add_sum_mul_sq_le {ι κ R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] (s : Finset ι) (t : Finset κ) (f₁ g₁ : ι → R)
    (f₂ g₂ : κ → R) :
    (∑ i ∈ s, f₁ i * g₁ i + ∑ j ∈ t, f₂ j * g₂ j) ^ 2 ≤
      (∑ i ∈ s, f₁ i ^ 2 + ∑ j ∈ t, f₂ j ^ 2) * (∑ i ∈ s, g₁ i ^ 2 + ∑ j ∈ t, g₂ j ^ 2) := by
  simpa [Finset.sum_disjSum] using
    Finset.sum_mul_sq_le_sq_mul_sq (s.disjSum t) (Sum.elim f₁ f₂) (Sum.elim g₁ g₂)

namespace Finset

variable {ι : Type*} {s : Finset ι} {f : ι → ℕ}

/-- Splitting the total at one index: with weights at least `1` on a finset of at least two
elements, the weight at `i₀` is `1 + a`, the total of the rest is `1 + b`, and the sum of the
squares falls short of `(N - 1)² + 1` by at least the slack `2ab`. Both theorems below are
`lia` away from this; they differ only in which index they split at, so the index is left
arbitrary — the inequality takes any element of the finset, the equality case takes the largest
weight. -/
private theorem sum_sq_split (hf : ∀ i ∈ s, 1 ≤ f i) (hs : 2 ≤ #s) {i₀ : ι}
    (hi₀ : i₀ ∈ s) :
    ∃ a b : ℕ, f i₀ = 1 + a ∧ ∑ i ∈ s, f i = 1 + a + (1 + b) ∧
      ∑ i ∈ s, f i ^ 2 + 2 * (a * b) ≤ (∑ i ∈ s, f i - 1) ^ 2 + 1 := by
  classical
  have ha : 1 ≤ f i₀ := hf i₀ hi₀
  have hab : f i₀ + ∑ j ∈ s.erase i₀, f j = ∑ i ∈ s, f i := add_sum_erase s f hi₀
  have hb : 1 ≤ ∑ j ∈ s.erase i₀, f j := by
    have hne : (s.erase i₀).Nonempty := by
      rw [← card_pos, card_erase_of_mem hi₀]
      lia
    obtain ⟨j, hj⟩ := hne
    exact le_trans (hf j (mem_of_mem_erase hj)) (single_le_sum (fun k _ ↦ Nat.zero_le _) hj)
  have hsplit : ∑ i ∈ s, f i ^ 2 = f i₀ ^ 2 + ∑ j ∈ s.erase i₀, f j ^ 2 :=
    (add_sum_erase s (fun i ↦ f i ^ 2) hi₀).symm
  have htail : ∑ j ∈ s.erase i₀, f j ^ 2 ≤ (∑ j ∈ s.erase i₀, f j) ^ 2 :=
    sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.zero_le _
  obtain ⟨a, haeq⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b, hbeq⟩ := Nat.exists_eq_add_of_le hb
  have hsum : ∑ i ∈ s, f i = 1 + a + (1 + b) := by rw [← hab, haeq, hbeq]
  have key : (1 + a) ^ 2 + (1 + b) ^ 2 + 2 * (a * b) = (1 + a + (1 + b) - 1) ^ 2 + 1 := by
    have h : 1 + a + (1 + b) - 1 = a + b + 1 := by lia
    rw [h]
    ring
  refine ⟨a, b, haeq, hsum, ?_⟩
  rw [hsum, hsplit, haeq]
  rw [hbeq] at htail
  lia

/-- Natural weights at least `1` on a finset with at least two elements sum their squares to at
most `(N - 1)² + 1`, where `N` is the total weight: splitting off the weight `a` at one index
and bounding the rest by the square of its total `b` leaves `a² + b² ≤ (a + b - 1)² + 1`, which
is `2(a-1)(b-1) ≥ 0`. -/
theorem sum_sq_le_of_one_le (hf : ∀ i ∈ s, 1 ≤ f i) (hs : 2 ≤ #s) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i - 1) ^ 2 + 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ : s.Nonempty := card_pos.1 (by lia)
  obtain ⟨a, b, -, -, hle⟩ := sum_sq_split hf hs hi₀
  lia

/-- Equality in `Finset.sum_sq_le_of_one_le` forces one weight to be `N - 1` (and then the only
other weight is `1`). At `N = 2` the statement is still true, degenerately: the two weights are
both `1` and `N - 1 = 1`. -/
theorem exists_eq_sub_one_of_sum_sq_eq (hf : ∀ i ∈ s, 1 ≤ f i) (hs : 2 ≤ #s)
    (heq : ∑ i ∈ s, f i ^ 2 = (∑ i ∈ s, f i - 1) ^ 2 + 1) :
    ∃ i ∈ s, f i = ∑ j ∈ s, f j - 1 := by
  classical
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image f (card_pos.1 (by lia))
  obtain ⟨a, b, haeq, hsum, hle⟩ := sum_sq_split hf hs hi₀
  -- equality in the chain forces the slack `2ab` to vanish, i.e. `a = 0` or `b = 0`
  have hzero : a * b = 0 := by lia
  rcases Nat.mul_eq_zero.1 hzero with rfl | rfl
  · -- the largest weight is `1`, so every weight is `1` and the total is `#s`; then
    -- `#s = (#s - 1)² + 1` forces `#s = 2`, where the largest weight `1` is indeed `N - 1`
    have hone : ∀ j ∈ s, f j = 1 := fun j hj ↦ le_antisymm (by
      have := hmax j hj
      lia) (hf j hj)
    have hsum' : ∑ i ∈ s, f i = #s := by
      rw [sum_congr rfl hone, ← card_eq_sum_ones]
    have hsumsq : ∑ i ∈ s, f i ^ 2 = #s := by
      rw [sum_congr rfl fun j hj ↦ by rw [hone j hj, one_pow], ← card_eq_sum_ones]
    rw [hsumsq, hsum'] at heq
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hs
    have hexp : (2 + m - 1) ^ 2 = m * m + 2 * m + 1 := by
      rw [show 2 + m - 1 = m + 1 from by lia]
      ring
    rw [hm, hexp] at heq
    refine ⟨i₀, hi₀, ?_⟩
    rw [hone i₀ hi₀, hsum', hm]
    lia
  · exact ⟨i₀, hi₀, by lia⟩

end Finset
