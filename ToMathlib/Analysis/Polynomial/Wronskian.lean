module

public import Mathlib.Analysis.Polynomial.Order
public import ToMathlib.RingTheory.Polynomial.Wronskian

@[expose] public section

/-!
# The Wronskian of a real monic pencil is positive

Destined for a new file `Mathlib/Analysis/Polynomial/Wronskian.lean` importing both
`Mathlib/Analysis/Polynomial/Order.lean`, for
`Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg`,
and `Mathlib/RingTheory/Polynomial/Wronskian.lean`; neither imports the other at present.

Over `ℝ` the two algebraic facts of `ToMathlib/RingTheory/Polynomial/Wronskian.lean` combine:
if `a` is monic of degree `n + 1`, `b` is monic of degree `n`, the roots of `b` are pairwise
distinct and so are the roots of every member `a - t b` of the pencil, then `W(b, a) = b a' - b' a`
is monic and has **no** real root, so the root hypothesis of
`Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg` is vacuous at every point and `W`
is positive everywhere. (Its degree `2n` is even, as it has to be; the argument does not need to
know that.)

This is the Hermite–Kakeya–Obreschkoff criterion in the direction used by
`FiniteFreeCurves/Contraction/Jacobian.lean`, where `Eᵢⱼ = W(γᵢ)/r'(γᵢ)²` exhibits every entry
of the one-sided root Jacobian as positive (paper Theorem 5.1).
-/

namespace Polynomial

/-- The Wronskian `b a' - b' a` of a real monic pencil whose members all have simple roots is
strictly positive on `ℝ`. -/
theorem eval_wronskian_pos {m : ℕ} {a b : ℝ[X]} (ha : IsMonicOfDegree a (m + 1))
    (hb : IsMonicOfDegree b m) (hbnd : b.roots.Nodup)
    (hpencil : ∀ t : ℝ, (a - C t * b).roots.Nodup) (x : ℝ) :
    0 < (Polynomial.wronskian b a).eval x := by
  have hne : ∀ y : ℝ, (Polynomial.wronskian b a).eval y ≠ 0 :=
    eval_wronskian_ne_zero ha.monic hb.monic.ne_zero
      (by rw [ha.natDegree_eq, hb.natDegree_eq]; lia) hbnd hpencil
  refine zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun y hy ↦ absurd hy (hne y)) ?_
  rw [(ha.wronskian hb).leadingCoeff_eq]
  exact zero_le_one

end Polynomial
