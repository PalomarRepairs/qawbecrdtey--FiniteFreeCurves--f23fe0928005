module

public import ToMathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

/-!
# A simple root of a family of real polynomials continues smoothly

Destined for a new file `Mathlib/Analysis/Calculus/ImplicitFunction/Polynomial.lean`, which
would import `Mathlib/Analysis/Calculus/ImplicitContDiff.lean` (for
`ContDiffAt.implicitFunction`) and `Mathlib/Analysis/Calculus/ContDiff/Polynomial.lean` (for
the joint smoothness of the evaluation map). Neither of those two files reaches the other, so
either import direction would be acyclic; the new file goes on the implicit-function side
because that is the higher layer — the implicit function theorem already imports the whole
`ContDiff` hierarchy, while `ContDiff/Polynomial.lean` sits well below it.

If the coefficients of a family `P : E → ℝ[X]` are `C^k` at `y₀` (with `k ≠ 0`, so that there
is a derivative to speak of; `k = ω` is analyticity), the degrees are bounded by a single `d`,
and `x₀` is a root of `P y₀` at which `(P y₀)'` does not vanish, then `x₀` continues to a `C^k`
root `ψ y` of `P y` for `y` near `y₀`, with the derivative given by implicit differentiation,

  `∂ψ = -(∂P)(x₀) / (P y₀)'(x₀)`.

Both hypotheses on the family are necessary: the degree bound is what makes the evaluation map
a *finite* sum (`Polynomial.contDiffAt_eval_of_coeff`), and without `(P y₀)'(x₀) ≠ 0` the root
need not survive at all (`X ^ 2 - y` at `y₀ = 0`).

Nothing here counts roots: the statement is about one root, and how many roots a family has is
the business of its consumer (`FiniteFreeCurves/Polynomial/SmoothRoots.lean`, where `n` distinct
continuations of the `n` roots of a degree-`n` polynomial are shown to exhaust them, and
`FiniteFreeCurves/Tangent/Branches.lean`, where the degree of the family *drops* at the
parameter value considered and no such count is available).
-/

open Filter Topology
open scoped ContDiff

namespace Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {d : ℕ} {P : E → ℝ[X]} {y₀ : E} {x₀ : ℝ} {k : ℕ∞ω}

/-- A simple root of `P y₀` continues to a `C^k` family of roots of `P y`. -/
theorem exists_contDiffAt_isRoot (hk : k ≠ 0)
    (hcoeff : ∀ m, ContDiffAt ℝ k (fun y ↦ (P y).coeff m) y₀) (hdeg : ∀ y, (P y).natDegree ≤ d)
    (hroot : (P y₀).IsRoot x₀) (hderiv : ¬ (derivative (P y₀)).IsRoot x₀) :
    ∃ ψ : E → ℝ, ψ y₀ = x₀ ∧ ContDiffAt ℝ k ψ y₀ ∧
      HasFDerivAt ψ (-((derivative (P y₀)).eval x₀)⁻¹ •
        fderiv ℝ (fun y ↦ (P y).eval x₀) y₀) y₀ ∧
      ∀ᶠ y in 𝓝 y₀, (P y).IsRoot (ψ y) := by
  have hd0 : (derivative (P y₀)).eval x₀ ≠ 0 := hderiv
  set f : E × ℝ → ℝ := fun u ↦ (P u.1).eval u.2 with hfdef
  have hf : ContDiffAt ℝ k f (y₀, x₀) := contDiffAt_eval_of_coeff hcoeff hdeg x₀
  have hfd : HasFDerivAt f (fderiv ℝ f (y₀, x₀)) (y₀, x₀) := (hf.hasStrictFDerivAt hk).hasFDerivAt
  have hpart₂ : fderiv ℝ f (y₀, x₀) ∘L ContinuousLinearMap.inr ℝ E ℝ =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((derivative (P y₀)).eval x₀) :=
    (hfd.comp x₀ (hasFDerivAt_prodMk_right y₀ x₀)).unique ((P y₀).hasDerivAt x₀).hasFDerivAt
  have hpart₁ : fderiv ℝ f (y₀, x₀) ∘L ContinuousLinearMap.inl ℝ E ℝ =
      fderiv ℝ (fun y ↦ (P y).eval x₀) y₀ :=
    (hfd.comp y₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) y₀ x₀)).fderiv.symm
  have hequiv : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((derivative (P y₀)).eval x₀) =
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd0) : ℝ →L[ℝ] ℝ) := by
    ext
    simp [ContinuousLinearEquiv.unitsEquivAut_apply]
  have hinv : (fderiv ℝ f (y₀, x₀) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    rw [hpart₂, hequiv]
    exact ContinuousLinearMap.isInvertible_equiv
  refine ⟨hf.implicitFunction hk hinv, hf.implicitFunction_apply_self hk hinv,
    hf.contDiffAt_implicitFunction hk hinv, ?_, ?_⟩
  · refine (hf.hasStrictFDerivAt_implicitFunction hk hinv).hasFDerivAt.congr_fderiv ?_
    rw [hpart₁, hpart₂, hequiv, ContinuousLinearMap.inverse_equiv]
    ext v
    simp [ContinuousLinearEquiv.unitsEquivAut_apply_symm, mul_comm]
  · exact (hf.eventually_apply_implicitFunction hk hinv).mono fun y hy ↦ by
      simpa [hfdef, IsRoot.def.1 hroot] using hy

end Polynomial
