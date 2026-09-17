module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# Real-rooted and simple-rooted polynomials

The paper works with "monic real-rooted polynomials of degree `n`". This file fixes the two
predicates the whole project uses for the roots of a real polynomial (book, §2.1.3):

* `FiniteFree.RealRooted p`: `p` splits over `ℝ`, i.e. it has `natDegree p` real roots counted
  with multiplicity. It is an `abbrev` for `Polynomial.Splits`, so every Mathlib lemma about
  `Splits` applies to it directly and is used as such rather than restated here:
  `Polynomial.splits_iff_card_roots` and `Polynomial.Splits.natDegree_eq_card_roots` for the
  root count, `Polynomial.Splits.mul` and `Polynomial.Splits.prod` for products,
  `Polynomial.Splits.of_dvd` for divisors.
* `FiniteFree.SimpleRooted p`: real-rooted with pairwise distinct roots.

Besides the two predicates the file keeps the handful of facts about them that are needed in
more than one place and are not Mathlib lemmas about `Splits`: the two factors of a real-rooted
product are real-rooted, and a real-rooted polynomial with only simple roots has as many
distinct roots as its degree (`card_roots_toFinset_eq_natDegree`, which the Fujie subproject
proved for itself until `records/20260917_053415`).

The zero polynomial splits vacuously; the project always pairs `RealRooted` with `Monic`, which
excludes it.
-/

open Polynomial

namespace FiniteFree

/-- A real polynomial is real-rooted when it splits over `ℝ`. -/
abbrev RealRooted (p : ℝ[X]) : Prop := p.Splits

/-- Real-rooted with pairwise distinct roots. -/
structure SimpleRooted (p : ℝ[X]) : Prop where
  /-- A simple-rooted polynomial is real-rooted. -/
  realRooted : RealRooted p
  /-- The multiset of roots of a simple-rooted polynomial has no repetition. -/
  nodup : p.roots.Nodup

/-- The left factor of a real-rooted product is real-rooted. The hypothesis `q ≠ 0` cannot be
dropped: `p * 0 = 0` splits for every `p`. -/
theorem RealRooted.of_mul_left {p q : ℝ[X]} (h : RealRooted (p * q)) (hq : q ≠ 0) :
    RealRooted p :=
  (splits_mul'.1 h).1.resolve_right hq

/-- The right factor of a real-rooted product is real-rooted. -/
theorem RealRooted.of_mul_right {p q : ℝ[X]} (h : RealRooted (p * q)) (hp : p ≠ 0) :
    RealRooted q :=
  (splits_mul'.1 h).2.resolve_right hp

/-- A real-rooted polynomial with only simple roots has as many distinct roots as its degree. -/
theorem card_roots_toFinset_eq_natDegree {p : ℝ[X]} (hp : RealRooted p)
    (h : ∀ β, p.rootMultiplicity β ≤ 1) : p.roots.toFinset.card = p.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (Multiset.nodup_iff_count_le_one.2 fun β ↦ by
    rw [count_roots]; exact h β), hp.natDegree_eq_card_roots]

end FiniteFree
