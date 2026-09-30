module

public import FiniteFreeCurves.Polynomial.RootVector
public import ToMathlib.Algebra.Polynomial.FieldDivision
public import ToMathlib.Analysis.Calculus.ImplicitFunction.Polynomial

@[expose] public section

/-!
# Ordered roots depend smoothly on the coefficients at a simple point

The paper's justification for the Jacobian of the root map (book, ch. 3): "wherever the output
is simple, the implicit-function theorem makes its roots analytic functions of the input
coefficients". This file proves that sentence for an arbitrary
family `P : E → ℝ[X]` of real polynomials parametrised by a Banach space `E`:

* if every coefficient `y ↦ (P y).coeff m` is `C^k` at `y₀` (with `k ≠ 0`, so that there is a
  derivative to speak of; `k = ω` is analyticity), every `P y` has degree exactly `n`, and `P y₀`
  is simple-rooted, then `P y` is simple-rooted for `y` near `y₀` and the sorted root vector
  `y ↦ sortedRoots n (P y)` is `C^k` at `y₀` (`contDiffAt_sortedRoots`, `eventually_simpleRooted`);
* its derivative is given by implicit differentiation of `(P y)(γᵢ(y)) = 0`
  (`hasFDerivAt_sortedRoots`, and `hasDerivAt_sortedRoots` for one-parameter families):
  `∂γᵢ = -(∂P)(γᵢ) / P'(γᵢ)`.

The route is the one the paper sketches. For each root `γᵢ` of `P y₀`, `P'(γᵢ) ≠ 0`, so the
implicit function theorem for one simple root (`Polynomial.exists_contDiffAt_isRoot`,
`ToMathlib/Analysis/Calculus/ImplicitFunction/Polynomial.lean`, which is Mathlib's
`ContDiffAt.implicitFunction` applied to `(y, x) ↦ (P y)(x)` at `(y₀, γᵢ)`) gives a `C^k`
function `ψᵢ` with `ψᵢ y₀ = γᵢ` and `(P y)(ψᵢ y) = 0` near `y₀`. By continuity the `ψᵢ y` stay
strictly increasing, so they are `n` distinct real roots of the degree-`n` polynomial `P y`,
hence all of its roots: `P y` splits with simple roots and its sorted root vector is
`i ↦ ψᵢ y` (`exists_sortedRoots_eventually_eq`). Everything specific to this file is that count;
the continuation of one root is general and lives in `ToMathlib/`, where
`FiniteFreeCurves/Tangent/Branches.lean` also uses it, on a family whose degree drops at the
parameter value considered, so that no such count is available there.

The hypothesis `natDegree (P y) = n` for *every* `y`, rather than only at `y₀`, is what makes the
count "`n` distinct roots exhaust the roots" available at every nearby `y`; the two families the
project applies this to (`P_α ⊞[n] P_β` in `Score/RootMap.lean` and the heat flow in
`Score/Transport.lean`) are monic of degree `n` everywhere, so nothing is lost. The evaluation map
`(y, x) ↦ (P y)(x)` is `C^k` because it is the finite sum `∑_{m ≤ n} (P y).coeff m · xᵐ`
(`Polynomial.contDiffAt_eval_of_coeff`, in `ToMathlib/Analysis/Calculus/ContDiff/Polynomial.lean`,
since it mentions no vocabulary of this project), which is where the degree bound enters a second
time.
-/

open Polynomial Filter Topology
open scoped ContDiff

namespace FiniteFree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {n : ℕ} {P : E → ℝ[X]} {y₀ : E} {k : ℕ∞ω}

/-- Smooth dependence of simple roots (book, ch. 3), in its local-root form: at a simple point,
there are `C^k` functions `ψᵢ` with derivative `-(∂P)(γᵢ)/P'(γᵢ)` which, near `y₀`, list the roots
of `P y` in increasing order, and `P y` is simple-rooted there. -/
theorem exists_sortedRoots_eventually_eq (hk : k ≠ 0)
    (hcoeff : ∀ m, ContDiffAt ℝ k (fun y ↦ (P y).coeff m) y₀)
    (hdeg : ∀ y, (P y).natDegree = n) (h₀ : SimpleRooted (P y₀)) :
    ∃ ψ : Fin n → E → ℝ, (∀ i, ContDiffAt ℝ k (ψ i) y₀) ∧
      (∀ i, HasFDerivAt (ψ i)
        (-((derivative (P y₀)).eval (sortedRoots n (P y₀) i))⁻¹ •
          fderiv ℝ (fun y ↦ (P y).eval (sortedRoots n (P y₀) i)) y₀) y₀) ∧
      ∀ᶠ y in 𝓝 y₀, SimpleRooted (P y) ∧ sortedRoots n (P y) = fun i ↦ ψ i y := by
  set γ := sortedRoots n (P y₀) with hγdef
  have hγ : StrictMono γ := (strictMono_sortedRoots_iff (hdeg y₀) h₀.realRooted).2 h₀.nodup
  have hcard : (P y₀).roots.card = n := h₀.realRooted.natDegree_eq_card_roots.symm.trans (hdeg y₀)
  have hmem : ∀ i, γ i ∈ (P y₀).roots := fun i ↦ by
    rw [← univ_val_map_sortedRoots hcard]
    exact Multiset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩
  have hroot : ∀ i, (P y₀).eval (γ i) = 0 := fun i ↦ (mem_roots'.1 (hmem i)).2
  -- a simple root is not a root of the derivative
  have hne : ∀ i, ¬ (derivative (P y₀)).IsRoot (γ i) := fun i ↦
    eval_derivative_ne_zero_of_roots_nodup
      (ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg y₀]; exact i.pos)) h₀.nodup (hroot i)
  -- each root continues smoothly, by the implicit function theorem
  choose ψ hψ0 hψc hψ' hψr using fun i ↦
    Polynomial.exists_contDiffAt_isRoot (P := P) (x₀ := γ i) hk hcoeff (fun y ↦ (hdeg y).le)
      (IsRoot.def.2 (hroot i)) (hne i)
  -- near `y₀` the implicit functions are strictly increasing roots, hence all the roots
  have hord : ∀ᶠ y in 𝓝 y₀, StrictMono fun i ↦ ψ i y := by
    have : ∀ᶠ y in 𝓝 y₀, ∀ i j : Fin n, i < j → ψ i y < ψ j y := by
      refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
      rcases lt_or_ge i j with hij | hij
      · exact ((hψc i).continuousAt.eventually_lt (hψc j).continuousAt
          (by rw [hψ0, hψ0]; exact hγ hij)).mono fun y hy _ ↦ hy
      · exact Eventually.of_forall fun y h ↦ absurd h (not_lt.2 hij)
    exact this.mono fun y hy i j hij ↦ hy i j hij
  have hrt : ∀ᶠ y in 𝓝 y₀, ∀ i, (P y).IsRoot (ψ i y) := eventually_all.2 hψr
  refine ⟨ψ, hψc, hψ', ?_⟩
  filter_upwards [hord, hrt] with y hord hrt
  have hne0 (i : Fin n) : P y ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg y]; exact i.pos)
  have hnodup : (Finset.univ.val.map fun i ↦ ψ i y).Nodup := by
    rw [Fin.univ_val_map, Multiset.coe_nodup]
    exact List.nodup_ofFn.2 hord.injective
  have hle : Finset.univ.val.map (fun i ↦ ψ i y) ≤ (P y).roots := by
    rw [Multiset.le_iff_subset hnodup]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact mem_roots'.2 ⟨hne0 i, hrt i⟩
  have heq : Finset.univ.val.map (fun i ↦ ψ i y) = (P y).roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa [hdeg y] using (P y).card_roots')
  refine ⟨⟨splits_iff_card_roots.2 ?_, heq ▸ hnodup⟩,
    sortedRoots_eq_of_monotone hord.monotone heq⟩
  rw [← heq, hdeg y]
  simp

/-- Near a simple point, the family stays simple-rooted. -/
theorem eventually_simpleRooted (hk : k ≠ 0)
    (hcoeff : ∀ m, ContDiffAt ℝ k (fun y ↦ (P y).coeff m) y₀)
    (hdeg : ∀ y, (P y).natDegree = n) (h₀ : SimpleRooted (P y₀)) :
    ∀ᶠ y in 𝓝 y₀, SimpleRooted (P y) := by
  obtain ⟨ψ, -, -, h⟩ := exists_sortedRoots_eventually_eq hk hcoeff hdeg h₀
  exact h.mono fun y hy ↦ hy.1

/-- Smooth dependence of simple roots (book, ch. 3): the sorted root vector is `C^k` at a simple
point. -/
theorem contDiffAt_sortedRoots (hk : k ≠ 0)
    (hcoeff : ∀ m, ContDiffAt ℝ k (fun y ↦ (P y).coeff m) y₀)
    (hdeg : ∀ y, (P y).natDegree = n) (h₀ : SimpleRooted (P y₀)) :
    ContDiffAt ℝ k (fun y ↦ sortedRoots n (P y)) y₀ := by
  obtain ⟨ψ, hψ, -, h⟩ := exists_sortedRoots_eventually_eq hk hcoeff hdeg h₀
  exact (contDiffAt_pi.2 hψ).congr_of_eventuallyEq (h.mono fun y hy ↦ hy.2)

/-- Smooth dependence of simple roots (book, ch. 3), the derivative:
`∂γᵢ = -(∂P)(γᵢ) / P'(γᵢ)`. -/
theorem hasFDerivAt_sortedRoots (hk : k ≠ 0)
    (hcoeff : ∀ m, ContDiffAt ℝ k (fun y ↦ (P y).coeff m) y₀)
    (hdeg : ∀ y, (P y).natDegree = n) (h₀ : SimpleRooted (P y₀)) :
    HasFDerivAt (fun y ↦ sortedRoots n (P y))
      (ContinuousLinearMap.pi fun i ↦ -((derivative (P y₀)).eval (sortedRoots n (P y₀) i))⁻¹ •
        fderiv ℝ (fun y ↦ (P y).eval (sortedRoots n (P y₀) i)) y₀) y₀ := by
  obtain ⟨ψ, -, hψ', h⟩ := exists_sortedRoots_eventually_eq hk hcoeff hdeg h₀
  exact (hasFDerivAt_pi.2 hψ').congr_of_eventuallyEq (h.mono fun y hy ↦ hy.2)

/-- One-parameter families: the velocity of the `i`-th root is `-∂ₜP(γᵢ) / P'(γᵢ)`. -/
theorem hasDerivAt_sortedRoots {P : ℝ → ℝ[X]} {t₀ : ℝ} (hk : k ≠ 0)
    (hcoeff : ∀ m, ContDiffAt ℝ k (fun t ↦ (P t).coeff m) t₀)
    (hdeg : ∀ t, (P t).natDegree = n) (h₀ : SimpleRooted (P t₀)) :
    HasDerivAt (fun t ↦ sortedRoots n (P t))
      (fun i ↦ -((derivative (P t₀)).eval (sortedRoots n (P t₀) i))⁻¹ *
        deriv (fun t ↦ (P t).eval (sortedRoots n (P t₀) i)) t₀) t₀ := by
  refine (hasFDerivAt_sortedRoots hk hcoeff hdeg h₀).hasDerivAt.congr_deriv ?_
  funext i
  simp [fderiv_eq_smul_deriv]

end FiniteFree
