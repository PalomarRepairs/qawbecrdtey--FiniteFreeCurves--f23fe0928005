module

public import FiniteFreeCurves.Polynomial.RealRooted

@[expose] public section

/-!
# Laguerre's inequality and the pencil lemma

The proof of Fujie's atom theorem in `Fuj26` (arXiv 2505.15575, Appendix A) perturbs one root
of `p` and uses the *continuity of roots* to see that a double root of `p ⊞[n] q` cannot survive
a perturbation of the output by a nonzero constant. This file replaces that continuity
argument by an algebraic inequality (book, chapter on Fujie's theorem, §"Laguerre's
inequality"):

* `Fujie.laguerre`: for a real-rooted `F` and every real `x`, `F(x) F''(x) ≤ F'(x)²`.
  Writing `F = c ∏ (X - ρᵢ)`, the difference `F'² - F F''` is `F² ∑ᵢ 1/(x - ρᵢ)²`; the proof
  is an induction on the multiset of roots with the identity
  `F'² - F F'' = G² + (x - ρ)² (G'² - G G'')` for `F = (X - ρ) G`.
* `Fujie.eval_eq_zero_of_pencil`: if `F + t G` is real-rooted for every real `t`, and `c` is a
  root of `F` of multiplicity exactly two (`F(c) = F'(c) = 0 ≠ F''(c)`), then `G(c) = 0`.
  Laguerre's inequality for `F + t G` at `c` reads `t G(c) (F''(c) + t G''(c)) ≤ t² G'(c)²`,
  and for `t = δ G(c) F''(c)` with `δ > 0` small the left side is `δ (G(c) F''(c))² (1 + O(δ))`,
  which is positive while the right side is `O(δ²)`.
-/

open Polynomial FiniteFree

namespace Fujie

/-- Laguerre's inequality for a scalar multiple of a product of linear factors. -/
theorem laguerre_smul_prod (a : ℝ) (s : Multiset ℝ) (x : ℝ) :
    (a • (s.map (X - C ·)).prod).eval x *
        (a • (s.map (X - C ·)).prod).derivative.derivative.eval x ≤
      (a • (s.map (X - C ·)).prod).derivative.eval x ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons ρ s ih =>
    set G := a • (s.map fun ρ ↦ X - C ρ).prod with hG
    have hF : a • ((ρ ::ₘ s).map fun ρ ↦ X - C ρ).prod = (X - C ρ) * G := by
      rw [hG, Multiset.map_cons, Multiset.prod_cons, smul_eq_C_mul, smul_eq_C_mul]
      ring
    rw [hF]
    simp only [derivative_mul, derivative_X_sub_C, derivative_add, eval_add,
      eval_mul, eval_sub, eval_X, eval_C, one_mul]
    nlinarith [sq_nonneg (G.eval x), mul_nonneg (sq_nonneg (x - ρ)) (sub_nonneg.2 ih)]

/-- Laguerre's inequality: `F(x) F''(x) ≤ F'(x)²` for a real-rooted `F` and every real `x`. -/
theorem laguerre {F : ℝ[X]} (hF : RealRooted F) (x : ℝ) :
    F.eval x * F.derivative.derivative.eval x ≤ F.derivative.eval x ^ 2 := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hF.natDegree_eq_card_roots.symm
  rw [← h, ← smul_eq_C_mul]
  exact laguerre_smul_prod _ _ x

/-- The pencil lemma: if `F + t G` is real-rooted for every real `t` and `c` is a root of `F`
of multiplicity exactly two, then `G(c) = 0`. -/
theorem eval_eq_zero_of_pencil {F G : ℝ[X]} (h : ∀ t : ℝ, RealRooted (F + t • G)) {c : ℝ}
    (h0 : F.eval c = 0) (h1 : F.derivative.eval c = 0)
    (h2 : F.derivative.derivative.eval c ≠ 0) : G.eval c = 0 := by
  by_contra hG
  set g := G.eval c with hg
  set g1 := G.derivative.eval c with hg1
  set g2 := G.derivative.derivative.eval c with hg2
  set f2 := F.derivative.derivative.eval c with hf2
  set K := g * f2 with hK
  set D := g * g2 - g1 ^ 2 with hD
  set δ : ℝ := 1 / (|D| + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have hL := laguerre (h (δ * K)) c
  simp only [eval_add, eval_smul, smul_eq_mul, derivative_add, derivative_smul, ← hg, ← hg1,
    ← hg2, ← hf2, h0, h1] at hL
  have hpos : 0 < δ * K ^ 2 := by positivity
  have : 0 < 1 + δ * D := by
    have : δ * |D| < 1 := by
      rw [hδ, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
      linarith
    have := neg_abs_le D
    nlinarith [abs_nonneg D]
  nlinarith

end Fujie
