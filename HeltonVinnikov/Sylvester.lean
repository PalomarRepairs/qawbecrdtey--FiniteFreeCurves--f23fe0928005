module

public import HeltonVinnikov.Bivariate
public import ToMathlib.RingTheory.Trace.Signature

@[expose] public section

/-!
# Sylvester's theorem for the trace form, in Hanselka's vocabulary

Hanselka's proof (arXiv:1610.06634) sees real-rootedness through the trace form of `A[t]/(f)`:
his Lemma 1.1 is Sylvester's theorem — over an ordered field the signature of the trace form of
`K[t]/(f)` counts the distinct roots of `f` in the real closure — and his Corollary 3.1 is its
consequence that `f` is real rooted at a point of the real spectrum of `A` iff the trace form is
positive semidefinite there. This is the book's Milestone `ms:hv-sylvester`.

Sylvester's theorem itself is a fact about Mathlib's objects and lives in
`ToMathlib/RingTheory/Trace/Signature.lean` (`AdjoinRoot.sigPos_traceForm_eq_sigNeg_add_card`
and its corollaries, over `ℝ`, which is the only ordered field this project needs). This file
states Corollary 3.1 for the two rings the subproject works with, in its own vocabulary:

* `realRooted_iff_traceForm_nonneg`: at the real point, `RealRooted f` iff the trace form of
  `ℝ[t]/(f)` is positive semidefinite;
* `realRootedFamily_iff_eval_trace_nonneg`: for `A = ℝ[x]` and its real points `a ∈ ℝ`,
  `RealRootedFamily f` iff `Tr(g²) ∈ ℝ[x]` is nonnegative at every `a` for every
  `g ∈ ℝ[x][t]/(f)`. The trace commutes with the specialisation `x ↦ a`
  (`AdjoinRoot.map_trace_mk`), which is what makes "the trace form at `a`" the trace form of the
  fiber `ℝ[t]/(f(a, t))`.

The second statement is the form in which the proof of Hanselka's theorem uses Sylvester
(`HeltonVinnikov/Main.lean`, Milestone `ms:hv-main`, his §5): the scaled trace form `Tr(abc)`
with `c` a sum of squares is positive semidefinite at the real points, so the constant diagonal
entries that Harder–Djoković produce (Milestone `ms:hv-harder`) are positive. It reaches the
scaled trace form through `ℝ⸨x⸩` (`AdjoinRoot.nonneg_toLex_trace_mul_self`), which is how the
denominators of an element of a fractional ideal are cleared.
-/

open Polynomial

namespace HeltonVinnikov

/-- Hanselka's Corollary 3.1 at the real point: a monic real polynomial is real rooted iff the
trace form of `ℝ[t]/(f)` is positive semidefinite. -/
theorem realRooted_iff_traceForm_nonneg {f : ℝ[X]} (hf : f.Monic) :
    FiniteFree.RealRooted f ↔ ∀ x, 0 ≤ Algebra.traceForm ℝ (AdjoinRoot f) x x :=
  (AdjoinRoot.traceForm_nonneg_iff_splits hf).symm

/-- Hanselka's Corollary 3.1 over `A = ℝ[x]`, at the real points: `f ∈ ℝ[x][t]` is a real-rooted
family iff the trace form of `ℝ[x][t]/(f)`, a symmetric bilinear form with values in `ℝ[x]`, is
positive semidefinite at every `a ∈ ℝ`. -/
theorem realRootedFamily_iff_eval_trace_nonneg {f : ℝ[X][X]} (hf : f.Monic) :
    RealRootedFamily f ↔ ∀ (a : ℝ) (g : ℝ[X][X]),
      0 ≤ (Algebra.trace ℝ[X] (AdjoinRoot f) (AdjoinRoot.mk f g * AdjoinRoot.mk f g)).eval a := by
  constructor
  · intro h a g
    have := (realRooted_iff_traceForm_nonneg (hf.map _)).1 (h a)
      (AdjoinRoot.mk _ (g.map (evalRingHom a)))
    rwa [Algebra.traceForm_apply, ← map_mul, ← Polynomial.map_mul, ← AdjoinRoot.map_trace_mk _ hf,
      coe_evalRingHom, map_mul] at this
  · intro h a
    refine (realRooted_iff_traceForm_nonneg (hf.map _)).2 fun x ↦ ?_
    induction x using AdjoinRoot.induction_on with
    | ih g =>
    have hg : (g.map C).map (evalRingHom a) = g := by
      rw [Polynomial.map_map]
      convert Polynomial.map_id
      exact RingHom.ext fun x ↦ eval_C
    have := h a (g.map C)
    rwa [← map_mul, ← coe_evalRingHom, AdjoinRoot.map_trace_mk _ hf, Polynomial.map_mul, hg,
      map_mul, ← Algebra.traceForm_apply] at this

end HeltonVinnikov
