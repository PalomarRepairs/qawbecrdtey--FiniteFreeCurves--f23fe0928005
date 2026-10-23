module

public import FiniteFreeCurves.Convolution.Def
public import FiniteFreeCurves.Polynomial.RootVector
public import ToMathlib.Analysis.Calculus.ContDiff.Polynomial

@[expose] public section

/-!
# The coefficients of `P_α ⊞[n] P_β` depend analytically on the data

The smooth-roots theorem (`Polynomial/SmoothRoots.lean`) asks of a family of polynomials that
each of its coefficients be `C^k` and that its degree be bounded. For the families this project
differentiates the degree is constant and visible; this file supplies the other hypothesis, in
the two steps it comes in:

* each coefficient of `P_α` is a polynomial in the coordinates of `α`, hence analytic
  (`contDiff_coeff_rootPoly`);
* the coefficient formula makes each coefficient of `P ⊞[n] Q` a finite sum of products of
  coefficients of `P` and `Q`, so smoothness passes through `⊞[n]` for an *arbitrary* pair of
  families over an arbitrary parameter space (`contDiff_coeff_conv`).

Composing the two gives `contDiff_coeff_rootPoly_conv`, the form the root map uses
(`Score/RootMap.lean`). The general form is what `Tangent/Convolution.lean` needs, where the
two families are not root polynomials but products of a fixed velocity polynomial with a
moving outer factor.

The file lives under `Convolution/` rather than `Polynomial/` because the only reason to state
the two facts together is the convolution; it is also the first module of the convolution layer
to import analysis, and nothing below it does.
-/

open Polynomial
open scoped ContDiff

namespace FiniteFree

variable {n : ℕ}

/-- Each coefficient of `P_α` is an analytic (indeed polynomial) function of `α`. -/
theorem contDiff_coeff_rootPoly (m : ℕ) :
    ContDiff ℝ ω (fun α : Fin n → ℝ ↦ (rootPoly α).coeff m) := by
  induction n generalizing m with
  | zero =>
    simp only [rootPoly, Finset.univ_eq_empty, Finset.prod_empty]
    exact contDiff_const
  | succ n ih =>
    have htail : ContDiff ℝ ω (fun α : Fin (n + 1) → ℝ ↦ fun i : Fin n ↦ α i.succ) :=
      contDiff_pi.2 fun i ↦ contDiff_apply ℝ (fun _ ↦ ℝ) i.succ
    have h0 : ContDiff ℝ ω (fun α : Fin (n + 1) → ℝ ↦ α 0) := contDiff_apply ℝ (fun _ ↦ ℝ) 0
    simp_rw [rootPoly_succ, sub_mul, coeff_sub, coeff_C_mul]
    cases m with
    | zero =>
      simp only [coeff_X_mul_zero, zero_sub]
      exact (h0.mul ((ih 0).comp htail)).neg
    | succ m =>
      simp only [coeff_X_mul]
      exact ((ih m).comp htail).sub (h0.mul ((ih (m + 1)).comp htail))

/-- Each coefficient of `P ⊞[n] Q` is `C^k` as soon as the coefficients of `P` and of `Q` are:
the coefficient formula (paper eq. (20)) is a finite sum of products of them. -/
theorem contDiff_coeff_conv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}
    {P Q : E → ℝ[X]} (hP : ∀ m, ContDiff ℝ k fun y ↦ (P y).coeff m)
    (hQ : ∀ m, ContDiff ℝ k fun y ↦ (Q y).coeff m) (m : ℕ) :
    ContDiff ℝ k fun y ↦ (P y ⊞[n] Q y).coeff m := by
  rcases le_or_gt m n with hm | hm
  · obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ n ∧ m = n - j := ⟨n - m, by lia, by lia⟩
    simp_rw [coeff_conv _ _ hj]
    exact ContDiff.sum fun ij _ ↦ (contDiff_const.mul (hP _)).mul (hQ _)
  · simp_rw [coeff_conv_of_lt _ _ hm]
    exact contDiff_const

/-- Each coefficient of `P_α ⊞[n] P_β` is an analytic (indeed polynomial) function of
`(α, β)`. -/
theorem contDiff_coeff_rootPoly_conv (m : ℕ) :
    ContDiff ℝ ω
      (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ (rootPoly w.1 ⊞[n] rootPoly w.2).coeff m) :=
  contDiff_coeff_conv (fun m ↦ (contDiff_coeff_rootPoly m).comp contDiff_fst)
    (fun m ↦ (contDiff_coeff_rootPoly m).comp contDiff_snd) m

end FiniteFree
