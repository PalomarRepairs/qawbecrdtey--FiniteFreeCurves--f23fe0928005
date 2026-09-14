module

public import FiniteFreeCurves.Polynomial.RealRooted
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

@[expose] public section

/-!
# Rolle's theorem for real-rooted polynomials

If `p` is real-rooted of degree `n` then `derivative p` is real-rooted of degree `n - 1`
(book, §2.3.2): Mathlib's `Polynomial.card_roots_le_derivative` counts the roots, and the
degree formula does the rest.

The refined statement behind Rolle (book, §2.3.3, used in the paper's Lemma 6.2) is that a
multiple root of a derivative of a real-rooted polynomial must be inherited from a root of the
original polynomial: each differentiation lowers an inherited multiplicity by one
(Mathlib's `Polynomial.derivative_rootMultiplicity_of_root`), and all roots newly occurring
between distinct roots are simple (`RealRooted.rootMultiplicity_derivative_le_one`, proved by
counting: the inherited roots and the `k - 1` Rolle roots between the `k` distinct roots of `p`
already exhaust the degree of `derivative p`).

Inside a declaration named `RealRooted.foo` the namespace `RealRooted` is open, so the bare
name `derivative` would refer to `RealRooted.derivative`; the polynomial derivative is
therefore written `Polynomial.derivative` throughout this file.
-/

open Polynomial

namespace FiniteFree

/-- The derivative of a real-rooted polynomial is real-rooted. -/
theorem RealRooted.derivative {p : ℝ[X]} (hp : RealRooted p) :
    RealRooted (Polynomial.derivative p) := by
  refine splits_iff_card_roots.2 ?_
  have := p.card_roots_le_derivative
  have := p.derivative.card_roots'
  have := p.natDegree_derivative_le
  have := hp.natDegree_eq_card_roots
  grind

/-- Iterated derivatives of a real-rooted polynomial are real-rooted. -/
theorem RealRooted.iterate_derivative {p : ℝ[X]} (hp : RealRooted p) (k : ℕ) :
    RealRooted (Polynomial.derivative^[k] p) := by
  induction k
  case zero => exact hp
  case succ _ ih => exact Function.iterate_succ_apply' _ _ _ ▸ ih.derivative

/-- A root of `derivative p` that is not a root of the real-rooted `p` is simple. -/
theorem RealRooted.rootMultiplicity_derivative_le_one {p : ℝ[X]} (hp : RealRooted p) {t : ℝ}
    (ht : ¬ p.IsRoot t) : (Polynomial.derivative p).rootMultiplicity t ≤ 1 := by
  set p' := Polynomial.derivative p with hp'def
  rw [← count_roots]
  by_cases hmem : t ∈ p'.roots
  swap
  · rw [Multiset.count_eq_zero.2 hmem]
    grind
  have hp0 : p ≠ 0 := fun h ↦ ht (by simp [h])
  have hcard := hp.natDegree_eq_card_roots.symm
  set S := p.roots.toFinset with hS
  set D := p'.roots.toFinset with hD
  -- the number of roots of `p'` as a sum over the distinct roots
  have e1 : Multiset.card p'.roots = ∑ a ∈ D, p'.roots.count a :=
    (Multiset.toFinset_sum_count_eq _).symm
  -- split into the roots inherited from `p` and the new ones
  have e2 : ∑ a ∈ D, p'.roots.count a =
      ∑ a ∈ S, p'.roots.count a + ∑ a ∈ D \ S, p'.roots.count a := by
    rw [← Finset.sum_filter_add_sum_filter_not D (· ∈ S), Finset.sdiff_eq_filter]
    congr 1
    refine Finset.sum_subset (fun _ hx ↦ (Finset.mem_filter.1 hx).2) fun _ hxS hx ↦ ?_
    rw [Multiset.count_eq_zero]
    exact (hx <| Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ·, hxS⟩)
  -- the inherited roots contribute `n - k`
  have e3 : ∑ a ∈ S, p'.roots.count a = Multiset.card p.roots - S.card := by
    have : ∀ a ∈ S, p'.roots.count a = p.roots.count a - 1 := fun a ha ↦ by
      rw [count_roots, count_roots, hp'def,
        derivative_rootMultiplicity_of_root ((mem_roots hp0).1 (Multiset.mem_toFinset.1 ha))]
    rw [Finset.sum_congr rfl this,
      Finset.sum_tsub_distrib _ fun a ha ↦
        Multiset.one_le_count_iff_mem.2 (Multiset.mem_toFinset.1 ha),
      Multiset.toFinset_sum_count_eq, Finset.sum_const, smul_eq_mul, mul_one]
  -- the new roots contribute at least `(count t) + |D \ S| - 1`
  have htDS : t ∈ D \ S := Finset.mem_sdiff.2
    ⟨Multiset.mem_toFinset.2 hmem, fun h ↦ ht ((mem_roots hp0).1 (Multiset.mem_toFinset.1 h))⟩
  have e4 : p'.roots.count t + (D \ S).card - 1 ≤ ∑ a ∈ D \ S, p'.roots.count a := by
    rw [← Finset.add_sum_erase _ _ htDS]
    have := ((D \ S).erase t).card_nsmul_le_sum p'.roots.count 1 fun _ h ↦
      Multiset.one_le_count_iff_mem.2 (Multiset.mem_toFinset.1
        (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase h)).1)
    rw [Finset.card_erase_of_mem htDS, smul_eq_mul, mul_one] at this
    grind
  -- Rolle: at least `k - 1` new roots; degree bounds
  have h5 : S.card ≤ (D \ S).card + 1 :=
    p.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ
  have h6 := card_roots' p'
  have h7 : p'.natDegree ≤ p.natDegree - 1 := natDegree_derivative_le p
  have h8 : 0 < p.natDegree := by
    by_contra h
    have hp' : p' ≠ 0 := fun h ↦ by simp [h] at hmem
    exact hp' (p.derivative_of_natDegree_zero (Nat.le_zero.1 (not_lt.1 h)))
  have h10 : 0 < (D \ S).card := Finset.card_pos.2 ⟨t, htDS⟩
  grind

/-- The derivative of a simple-rooted polynomial is simple-rooted. -/
theorem SimpleRooted.derivative {p : ℝ[X]} (hp : SimpleRooted p) :
    SimpleRooted (Polynomial.derivative p) := by
  refine ⟨hp.realRooted.derivative, Multiset.nodup_iff_count_le_one.2 fun a ↦ ?_⟩
  by_cases ha : p.IsRoot a
  · rw [count_roots, derivative_rootMultiplicity_of_root ha, ← count_roots]
    have := Multiset.nodup_iff_count_le_one.1 hp.nodup a
    grind only
  · exact p.derivative.count_roots ▸ hp.realRooted.rootMultiplicity_derivative_le_one ha

/-- Iterated form: a root of multiplicity `ρ ≥ 2` of `derivative^[k] p` is a root of
multiplicity `ρ + k` of `p`. -/
theorem RealRooted.rootMultiplicity_iterate_derivative {p : ℝ[X]} (hp : RealRooted p) (k : ℕ)
    {t : ℝ} (h : 2 ≤ (Polynomial.derivative^[k] p).rootMultiplicity t) :
    p.rootMultiplicity t = (Polynomial.derivative^[k] p).rootMultiplicity t + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    have hq := hp.iterate_derivative k
    have hroot : (Polynomial.derivative^[k] p).IsRoot t := by
      by_contra hn
      have := hq.rootMultiplicity_derivative_le_one hn
      grind
    rw [derivative_rootMultiplicity_of_root hroot] at h ⊢
    rw [ih (by grind)]
    grind

end FiniteFree
