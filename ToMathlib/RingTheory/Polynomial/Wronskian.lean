module

public import Mathlib.RingTheory.Polynomial.Wronskian
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import ToMathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-!
# The Wronskian of a monic pencil

Destined for `Mathlib/RingTheory/Polynomial/Wronskian.lean`, the home of `Polynomial.wronskian`;
the merge would add `Mathlib/Algebra/Polynomial/Degree/IsMonicOfDegree.lean` and
`Mathlib/Algebra/Polynomial/FieldDivision.lean` to its imports. Neither is reached by its four
public imports (`Algebra/Polynomial/AlgebraMap`, `Algebra/Polynomial/Derivative`,
`LinearAlgebra/SesquilinearForm/Basic`, `RingTheory/Coprime/Basic`) and neither reaches the
Wronskian file, so there is no cycle.

For `a` monic of degree `n + 1` and `b` monic of degree `n` the *pencil* `a - t b`, `t` ranging
over the base ring, is a line of monic polynomials of degree `n + 1` through `a`. Two facts
about its Wronskian `W(b, a) = b a' - b' a` are collected here.

* `Polynomial.IsMonicOfDegree.wronskian`: `W(b, a)` is monic of degree `2n`. Only the leading
  coefficients matter: `b a'` contributes `n + 1` and `b' a` contributes `n`.
* `Polynomial.eval_wronskian_ne_zero`: over any field, if the roots of `b` are pairwise distinct
  and so are the roots of every member of the pencil, then `W(b, a)` has no root at all. Only
  `a` has to be monic there, and only `b ≠ 0` is used of `b`. The
  reason is the identity `W(b, a)(x) = b(x) · (a - t b)'(x)` at a point where `(a - t b)(x) = 0`:
  away from the roots of `b` one can solve `t = a(x)/b(x)` and the member has a simple root at
  `x`; at a root of `b` one has `W(b, a)(x) = -b'(x) a(x)`, and `a(x) = 0` would make `x` a
  double root of the member with `t = a'(x)/b'(x)`.

Together (over `ℝ`, where a monic polynomial of even degree with no real root is positive) these
give the positivity of `W` that `FiniteFreeCurves/Contraction/` uses for paper Theorem 5.1; see
`ToMathlib/Analysis/Polynomial/Wronskian.lean`. This is the classical
Hermite–Kakeya–Obreschkoff criterion, in the direction that needs no interlacing.
-/

namespace Polynomial

/-- The Wronskian of a monic polynomial of degree `n` and a monic polynomial of degree `n + 1`
is monic of degree `2n`: in `b a' - b' a` the two leading coefficients are `n + 1` and `n`. -/
theorem IsMonicOfDegree.wronskian {R : Type*} [CommRing R] [Nontrivial R] [IsAddTorsionFree R]
    {m : ℕ} {a b : R[X]} (ha : IsMonicOfDegree a (m + 1)) (hb : IsMonicOfDegree b m) :
    IsMonicOfDegree (Polynomial.wronskian b a) (2 * m) := by
  match m with
  | 0 =>
    -- `b = 1` and `a = X + C r`, so the Wronskian is `a' = 1`
    obtain ⟨r, rfl⟩ := isMonicOfDegree_one_iff.1 ha
    rw [isMonicOfDegree_zero_iff.1 hb, isMonicOfDegree_zero_iff, Polynomial.wronskian]
    simp
  | m + 1 =>
    have hda : (derivative a).natDegree = m + 1 := by
      rw [natDegree_derivative, ha.natDegree_eq]
      lia
    have hdb : (derivative b).natDegree = m := by
      rw [natDegree_derivative, hb.natDegree_eq]
      lia
    have hla : (derivative a).leadingCoeff = ((m : R) + 2) := by
      rw [leadingCoeff_derivative, ha.leadingCoeff_eq, ha.natDegree_eq]
      push_cast
      ring
    have hlb : (derivative b).leadingCoeff = ((m : R) + 1) := by
      rw [leadingCoeff_derivative, hb.leadingCoeff_eq, hb.natDegree_eq]
      push_cast
      ring
    have hle : (Polynomial.wronskian b a).natDegree ≤ 2 * (m + 1) := by
      refine (natDegree_sub_le _ _).trans
        (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
      · rw [hb.natDegree_eq, hda]; lia
      · rw [hdb, ha.natDegree_eq]; lia
    refine (isMonicOfDegree_iff _ _).2 ⟨hle, ?_⟩
    have h1 : (b * derivative a).coeff (2 * (m + 1)) = (m : R) + 2 := by
      have := coeff_mul_degree_add_degree b (derivative a)
      rw [hb.natDegree_eq, hda, hb.leadingCoeff_eq, hla, one_mul,
        show m + 1 + (m + 1) = 2 * (m + 1) by lia] at this
      exact this
    have h2 : (derivative b * a).coeff (2 * (m + 1)) = (m : R) + 1 := by
      have := coeff_mul_degree_add_degree (derivative b) a
      rw [hdb, ha.natDegree_eq, hlb, ha.leadingCoeff_eq, mul_one,
        show m + (m + 2) = 2 * (m + 1) by lia] at this
      exact this
    rw [Polynomial.wronskian, coeff_sub, h1, h2]
    ring

/-- If the roots of `b` are pairwise distinct and so are the roots of every member `a - t b` of
the pencil, the Wronskian `b a' - b' a` has no root: at `x` it equals `b(x) (a - t b)'(x)` for
the member through `x`. -/
theorem eval_wronskian_ne_zero {K : Type*} [Field K] {a b : K[X]} (ha : a.Monic)
    (hb : b ≠ 0) (hlt : b.natDegree < a.natDegree) (hbnd : b.roots.Nodup)
    (hpencil : ∀ t : K, (a - C t * b).roots.Nodup) (x : K) :
    (Polynomial.wronskian b a).eval x ≠ 0 := by
  -- every member of the pencil is monic of the degree of `a`, hence nonzero
  have hmem : ∀ t : K, IsMonicOfDegree (a - C t * b) a.natDegree := fun t ↦
    IsMonicOfDegree.sub ⟨rfl, ha⟩ ((natDegree_C_mul_le t b).trans_lt hlt)
  -- and has a simple root wherever it vanishes
  have hsimple : ∀ t y : K, a.eval y - t * b.eval y = 0 →
      (derivative a).eval y - t * (derivative b).eval y ≠ 0 := by
    intro t y hy hd
    refine eval_derivative_ne_zero_of_roots_nodup (hmem t).ne_zero (hpencil t) (x := y)
      (by simpa using hy) ?_
    simpa [derivative_sub, derivative_C_mul] using hd
  have hval : (Polynomial.wronskian b a).eval x =
      b.eval x * (derivative a).eval x - (derivative b).eval x * a.eval x := by
    simp [Polynomial.wronskian]
  rcases eq_or_ne (b.eval x) 0 with hbx | hbx
  · -- at a root of `b` the Wronskian is `-b'(x) a(x)`, and neither factor vanishes
    have hb' : (derivative b).eval x ≠ 0 :=
      eval_derivative_ne_zero_of_roots_nodup hb hbnd hbx
    have hax : a.eval x ≠ 0 := by
      intro hax
      obtain ⟨c, hc⟩ : ∃ c : K, (derivative a).eval x = c * (derivative b).eval x :=
        ⟨(derivative a).eval x / (derivative b).eval x, (div_mul_cancel₀ _ hb').symm⟩
      exact hsimple c x (by rw [hax, hbx]; ring) (by rw [hc]; ring)
    rw [hval, hbx, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero hb' hax
  · -- elsewhere, `t = a(x)/b(x)` puts a simple root of its member at `x`
    obtain ⟨c, hc⟩ : ∃ c : K, a.eval x = c * b.eval x :=
      ⟨a.eval x / b.eval x, (div_mul_cancel₀ _ hbx).symm⟩
    have key := hsimple c x (by rw [hc]; ring)
    rw [hval, hc, show b.eval x * (derivative a).eval x - (derivative b).eval x *
      (c * b.eval x) = b.eval x * ((derivative a).eval x - c * (derivative b).eval x) from by
        ring]
    exact mul_ne_zero hbx key

end Polynomial
