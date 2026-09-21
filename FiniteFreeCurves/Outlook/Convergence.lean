module

public import FiniteFreeCurves.Outlook.Coupling
public import ToMathlib.Algebra.BigOperators.Ring.Finset
public import ToMathlib.Analysis.Calculus.ContDiff.RCLike

import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Local convergence in root distance (paper Appendix B)

On the manifold `M_n` of increasingly ordered root vectors with mean `0` and squared Euclidean
length `n(n-1)` (paper eq. (116), `IsNormalizedRoots`), the *normalized self-convolution*

  `T_n(r) = roots↑(2^{-1/2} * (P_r ⊞[n] P_r))`   (eq. (117), `selfConvMap`)

fixes the Hermite vector `h = h⁽¹⁾` and contracts the Euclidean distance to it by `2^{-1/2}`.
This file proves the appendix's three numbered statements, and everything in it is
unconditional.

## Why the Euclidean length is written out

`Fin n → ℝ` carries the *sup* norm in this project (the design decision of
`ssec:poly-rootpoly`), so Mathlib's `‖·‖` is `maxᵢ |·ᵢ|`, not the length the appendix measures
with. The Euclidean length is `euclidNorm` of `Polynomial/Statistics.lean`, and its two
comparisons `norm_le_euclidNorm` and `euclidNorm_le_sqrt_card_mul_norm` are what lets the one
analytic input Mathlib supplies — a Taylor bound — be proved in Mathlib's norm and read here in
this one. Nothing is lost by the change of norm, because that bound's constant is existential
and the two norms differ by at most `√n`; the *linear* term, where `2^{-1/2}` is sharp, never
leaves the Euclidean length.

## Proposition B.1

`T_n` is `2^{-1/2} Ω(r, r)`, so `DT_n(h) = 2^{-1/2} · 2 · D₁Ω(h, h) = √2 E_n`: the two identical
inputs contribute the same partial derivative (`jacobian_diag`, `Score/RootMap.lean`) and the
output dilation contributes `2^{-1/2}`. Appendix A then reads everything off. `√2 E_n` scales
the `m`-th Hermite mode by `2^{(2-m)/2}` (`selfConvDeriv_hermiteMode`, eq. (121)), fixes
`h = -v⁽²⁾` (`selfConvDeriv_sortedRoots_heatPoly`: the radial multiplier is `1`), and has
Euclidean operator norm exactly `2^{-1/2}` on the tangent space
`T_h M_n = 1⊥ ∩ h⊥` of eq. (120) (`isGreatest_euclidNorm_selfConvDeriv`, attained at the third
mode, which is why the appendix assumes `n ≥ 3`). The sharpening of Appendix A that this needs —
the coupling kills *two* modes on `T_h M_n`, not one — is `sum_sq_hermiteCoupling_le_sq` of
`Outlook/Coupling.lean`.

## Theorem B.2 and Corollary B.3

Everything else follows from the one-step estimate of paper eq. (125),
`exists_forall_euclidNorm_selfConvMap_sub_le`:

  `‖T_n(r) - h‖₂ ≤ 2^{-1/2} ‖r - h‖₂ + K ‖r - h‖₂²`   for `r ∈ M_n` near `h`.

Its two halves are the quadratic Taylor remainder
(`ToMathlib/Analysis/Calculus/ContDiff/RCLike.lean`, which is new: Mathlib turns `C¹` into a
first-order expansion in every form but has nothing turning `C²` into a quadratic one) and the
*constraint*, which is what keeps the radial direction harmless: `‖r‖₂² = n(n-1)` forces
`d = r - h` to have radial part `a h` with `2a‖h‖₂² = -‖d‖₂²`, so the one direction with
multiplier `1` is entered only quadratically. Theorem B.2 (eq. (122)) and eq. (123) then come
from the shared induction `iterate_selfConvMap_of_forall` at the rate
`ρ = 2^{-1/2} + min(ε, (1 - 2^{-1/2})/2)`, and Corollary B.3 (eq. (126)) from the same induction
at `ρ = (1 + 2^{-1/2})/2` together with `∏ⱼ (1 + (K/q) eⱼ) ≤ exp((K/q) ∑ⱼ eⱼ)` and a geometric
bound on `∑ⱼ eⱼ`.

## What is not here

Paper eq. (118)–(119), the description of `T_n` by finite free cumulants,
`κ_m(P_{T_nᵏ(r)}) = 2^{k(1 - m/2)} κ_m(P_r)`, is the appendix's own aside on [AP18] and is not
formalized: it needs the formal logarithm of the differential symbol of
`Convolution/Symbol.lean`, a development of its own, and it proves nothing about the metric
statements above. Its consequence that `(κ₃, …, κ_n)` are analytic local coordinates on `M_n`
near `h` would need `M_n` as a manifold, which this file deliberately does not build: every
statement here is about the *set* `M_n` (`IsNormalizedRoots`), with its tangent directions
written out as the two orthogonality conditions of eq. (120).
-/

open Polynomial Finset Filter Topology
open scoped BigOperators ContDiff

namespace FiniteFree

variable {n m : ℕ}

/-! ### The normalized root manifold and the normalized self-convolution -/

/-- Paper eq. (116): membership in the ordered normalized root manifold `M_n`, the increasing
root vectors with mean `0` and squared Euclidean length `n(n-1)`. -/
structure IsNormalizedRoots {n : ℕ} (r : Fin n → ℝ) : Prop where
  /-- The coordinates increase. -/
  strictMono : StrictMono r
  /-- The mean vanishes. -/
  sum_eq_zero : ∑ i, r i = 0
  /-- The squared Euclidean length is `n(n-1)`, that of the Hermite vector `h⁽¹⁾`. -/
  sum_sq_eq : ∑ i, r i ^ 2 = n * ((n : ℝ) - 1)

/-- Paper eq. (117): the normalized self-convolution
`T_n(r) = roots↑(2^{-1/2} * (P_r ⊞[n] P_r))`. A nonnegative dilation of a polynomial dilates its
sorted root vector, so this is `2^{-1/2} Ω(r, r)`, which is the form every statement below uses;
`selfConvMap_eq_sortedRoots` is the paper's. -/
noncomputable def selfConvMap (r : Fin n → ℝ) : Fin n → ℝ := (Real.sqrt 2)⁻¹ • rootMap r r

theorem monotone_selfConvMap (r : Fin n → ℝ) : Monotone (selfConvMap r) := fun i j hij ↦ by
  simpa [selfConvMap] using
    mul_le_mul_of_nonneg_left (monotone_rootMap r r hij) (by positivity : (0:ℝ) ≤ (Real.sqrt 2)⁻¹)

/-- Paper eq. (117) as written: `T_n(r)` is the sorted root vector of the dilated
self-convolution. -/
theorem selfConvMap_eq_sortedRoots (r : Fin n → ℝ) :
    selfConvMap r = sortedRoots n ((rootPoly r ⊞[n] rootPoly r).scaleRoots (Real.sqrt 2)⁻¹) := by
  rw [← rootPoly_rootMap, scaleRoots_rootPoly]
  exact (sortedRoots_rootPoly (monotone_selfConvMap r)).symm

/-- `T_n(r)` is a root vector of the dilated self-convolution: `P_{T_n(r)} = 2^{-1/2} * P_r ⊞ P_r`,
by Walsh's theorem through `rootPoly_rootMap`. -/
theorem rootPoly_selfConvMap (r : Fin n → ℝ) :
    rootPoly (selfConvMap r) = (rootPoly r ⊞[n] rootPoly r).scaleRoots (Real.sqrt 2)⁻¹ := by
  rw [selfConvMap, ← rootPoly_rootMap, scaleRoots_rootPoly]

/-- Fujie's theorem makes the output simple, so the output vector increases. -/
theorem strictMono_selfConvMap {r : Fin n → ℝ} (hr : Function.Injective r) :
    StrictMono (selfConvMap r) := fun i j hij ↦ by
  simpa [selfConvMap] using mul_lt_mul_of_pos_left
    (strictMono_rootMap (simpleRooted_conv_of_injective_left hr r) hij)
    (by positivity : (0:ℝ) < (Real.sqrt 2)⁻¹)

/-- Paper eq. (23): the mean adds, so the dilated self-convolution has mean `2^{-1/2}·2 r̄`. -/
theorem sum_selfConvMap (r : Fin n → ℝ) :
    ∑ i, selfConvMap r i = (Real.sqrt 2)⁻¹ * (∑ i, r i + ∑ i, r i) := by
  simp only [selfConvMap, Pi.smul_apply, smul_eq_mul, ← mul_sum, sum_rootMap]

/-- Paper eq. (31): the variance adds, and the dilation by `2^{-1/2}` halves it back, so a
centered configuration keeps its squared length under `T_n`. -/
theorem sum_sq_selfConvMap {r : Fin n → ℝ} (hr : ∑ i, r i = 0) :
    ∑ i, selfConvMap r i ^ 2 = ∑ i, r i ^ 2 := by
  have hconv : ∑ i, rootMap r r i ^ 2 =
      ∑ i, r i ^ 2 + ∑ i, r i ^ 2 + 2 * n * (𝔼 i, r i) * (𝔼 i, r i) :=
    sum_sq_sortedRoots_conv r r (realRooted_rootPoly_conv r r)
  have hmean : (𝔼 i, r i) = 0 := by
    rw [Fintype.expect_eq_sum_div_card, hr, zero_div]
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 2⁻¹ := by
    rw [← Real.sqrt_inv, Real.sq_sqrt (by norm_num)]
  calc ∑ i, selfConvMap r i ^ 2 = ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 * ∑ i, rootMap r r i ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ ↦ by simp [selfConvMap, mul_pow]
    _ = ∑ i, r i ^ 2 := by rw [hsq, hconv, hmean]; ring

/-- Paper Appendix B: `M_n` is forward invariant under `T_n`. -/
theorem IsNormalizedRoots.selfConvMap {r : Fin n → ℝ} (hr : IsNormalizedRoots r) :
    IsNormalizedRoots (FiniteFree.selfConvMap r) where
  strictMono := strictMono_selfConvMap hr.strictMono.injective
  sum_eq_zero := by rw [sum_selfConvMap, hr.sum_eq_zero, add_zero, mul_zero]
  sum_sq_eq := by rw [sum_sq_selfConvMap hr.sum_eq_zero, hr.sum_sq_eq]

/-- The Hermite vector `h = h⁽¹⁾` lies on `M_n`: its roots are simple and increasing, they sum
to `0`, and `∑ᵢ hᵢ² = n(n-1)`. -/
theorem isNormalizedRoots_sortedRoots_heatPoly (n : ℕ) :
    IsNormalizedRoots (sortedRoots n (heatPoly n 1)) where
  strictMono := (strictMono_sortedRoots_iff (natDegree_heatPoly n 1)
    (realRooted_heatPoly zero_le_one)).2 (simpleRooted_heatPoly one_pos).nodup
  sum_eq_zero := sum_sortedRoots_heatPoly zero_le_one
  sum_sq_eq := by rw [sum_sq_sortedRoots_heatPoly zero_le_one, one_mul]

/-- Paper Appendix B: `h` is the fixed point of `T_n`. The semigroup law gives
`H_{n,1} ⊞[n] H_{n,1} = H_{n,2}`, and the dilation formula that the roots of `H_{n,2}` are `√2`
times those of `H_{n,1}`. -/
theorem selfConvMap_sortedRoots_heatPoly (n : ℕ) :
    selfConvMap (sortedRoots n (heatPoly n 1)) = sortedRoots n (heatPoly n 1) := by
  have hroot : rootMap (sortedRoots n (heatPoly n 1)) (sortedRoots n (heatPoly n 1)) =
      Real.sqrt 2 • sortedRoots n (heatPoly n 1) := by
    have hconv : rootMap (sortedRoots n (heatPoly n 1)) (sortedRoots n (heatPoly n 1)) =
        sortedRoots n (heatPoly n 2) := by
      rw [rootMap, rootPoly_sortedRoots_heatPoly zero_le_one, heatPoly_conv_heatPoly]
      norm_num
    have hdil := sortedRoots_heatPoly_sq_mul (n := n) (τ := 1) (c := Real.sqrt 2) zero_le_one
      (Real.sqrt_nonneg 2)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_one] at hdil
    rw [hconv, hdil]
  rw [selfConvMap, hroot, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-! ### Paper Proposition B.1: the derivative at the fixed point -/

/-- Paper Proposition B.1: the derivative `DT_n(h) = √2 E_n` of the normalized self-convolution
at the Hermite fixed point, with `E_n = E_{n;1,1}` the coupling operator of paper eq. (103). -/
noncomputable def selfConvDeriv (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  Real.sqrt 2 • hermiteCoupling n 1 1

theorem selfConvDeriv_apply (n : ℕ) (u : Fin n → ℝ) :
    selfConvDeriv n u = Real.sqrt 2 • hermiteCoupling n 1 1 u := rfl

/-- Fujie's theorem at the Hermite configuration: the self-convolution `H_{n,2}` is simple. -/
theorem simpleRooted_conv_self_sortedRoots_heatPoly (n : ℕ) :
    SimpleRooted (rootPoly (sortedRoots n (heatPoly n 1)) ⊞[n]
      rootPoly (sortedRoots n (heatPoly n 1))) :=
  simpleRooted_conv_of_injective_left (injective_sortedRoots_heatPoly one_pos) _

/-- `T_n` extends analytically to a neighbourhood of any configuration whose self-convolution is
simple, so in particular to one of `h` in the root chamber (paper eq. (124)). -/
theorem contDiffAt_selfConvMap {r : Fin n → ℝ} (h : SimpleRooted (rootPoly r ⊞[n] rootPoly r)) :
    ContDiffAt ℝ ω (selfConvMap (n := n)) r := by
  have hd : ContDiffAt ℝ ω (fun s : Fin n → ℝ ↦ ((s, s) : (Fin n → ℝ) × (Fin n → ℝ))) r :=
    contDiffAt_id.prodMk contDiffAt_id
  have hcomp : ContDiffAt ℝ ω (fun s : Fin n → ℝ ↦ rootMap s s) r := by
    simpa [Function.comp_def] using
      (contDiffAt_rootMap h).comp (f := fun s : Fin n → ℝ ↦ (s, s)) r hd
  exact hcomp.const_smul (Real.sqrt 2)⁻¹

/-- Paper Proposition B.1: `DT_n(h) = √2 E_n`. The two identical inputs contribute the same
partial derivative (`jacobian_diag`) and the output dilation contributes `2^{-1/2}`. -/
theorem hasFDerivAt_selfConvMap (n : ℕ) :
    HasFDerivAt (selfConvMap (n := n)) (selfConvDeriv n) (sortedRoots n (heatPoly n 1)) := by
  have hsimple := simpleRooted_conv_self_sortedRoots_heatPoly n
  have hd : HasFDerivAt
      (fun s : Fin n → ℝ ↦ ((s, s) : (Fin n → ℝ) × (Fin n → ℝ)))
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ)))
      (sortedRoots n (heatPoly n 1)) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_id _)
  have hcomp : HasFDerivAt (fun s : Fin n → ℝ ↦ rootMap s s)
      ((jacobian (sortedRoots n (heatPoly n 1)) (sortedRoots n (heatPoly n 1))).comp
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod
          (ContinuousLinearMap.id ℝ (Fin n → ℝ)))) (sortedRoots n (heatPoly n 1)) := by
    simpa [Function.comp_def] using
      (hasFDerivAt_rootMap hsimple).comp (f := fun s : Fin n → ℝ ↦ (s, s)) _ hd
  have hc : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  refine (hcomp.const_smul (Real.sqrt 2)⁻¹).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  change (Real.sqrt 2)⁻¹ •
      jacobian (sortedRoots n (heatPoly n 1)) (sortedRoots n (heatPoly n 1)) (u, u) =
    Real.sqrt 2 • hermiteCoupling n 1 1 u
  rw [jacobian_diag hsimple u, smul_smul, hc, hermiteCoupling_apply]

/-- Paper eq. (121): `DT_n(h)` scales the `m`-th Hermite mode by `2^{(2-m)/2}`. The modes
`m = 3, …, n` span the tangent space of paper eq. (120), so there the eigenvalues are
`2^{-1/2}, 2^{-2/2}, …, 2^{-(n-2)/2}`. -/
theorem selfConvDeriv_hermiteMode (hm : 2 ≤ m) (n : ℕ) :
    selfConvDeriv n (hermiteMode n m 1) = (Real.sqrt 2)⁻¹ ^ (m - 2) • hermiteMode n m 1 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [selfConvDeriv_apply, hermiteCoupling_self_hermiteMode one_pos (by lia), smul_smul]
  congr 1
  rw [show m - 1 = m - 2 + 1 by lia, pow_succ]
  field_simp

/-- Paper Proposition B.1: the radial mode has multiplier `1`, `DT_n(h) h = h`. This is what
makes the constraint `‖r‖₂² = n(n-1)` cost only a quadratic correction in paper eq. (125). -/
theorem selfConvDeriv_sortedRoots_heatPoly (n : ℕ) :
    selfConvDeriv n (sortedRoots n (heatPoly n 1)) = sortedRoots n (heatPoly n 1) := by
  rw [selfConvDeriv_apply, hermiteCoupling_sortedRoots_heatPoly one_pos zero_le_one, smul_smul,
    show (1 : ℝ) / (1 + 1) = 2⁻¹ by norm_num, Real.sqrt_inv,
    mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul]

/-- Paper Proposition B.1, last clause: on the tangent space of paper eq. (120) — the vectors
orthogonal to `1` and to `h` — the Euclidean operator norm of `DT_n(h)` is at most `2^{-1/2}`.
Killing the two modes `v⁽¹⁾ = -1` and `v⁽²⁾ = -h` gains one factor `2^{-1/2}` over the bound on
`1⊥` alone, which the dilation by `2^{-1/2}` then spends. -/
theorem euclidNorm_selfConvDeriv_le (n : ℕ) {u : Fin n → ℝ} (hu : ∑ i, u i = 0)
    (hu' : ∑ i, u i * sortedRoots n (heatPoly n 1) i = 0) :
    euclidNorm (selfConvDeriv n u) ≤ (Real.sqrt 2)⁻¹ * euclidNorm u := by
  have hcoup : ∑ i, hermiteCoupling n 1 1 u i ^ 2 ≤ 4⁻¹ * ∑ i, u i ^ 2 := by
    have h := sum_sq_hermiteCoupling_le_sq (n := n) (τ := 1) (σ := 1) one_pos zero_le_one hu hu'
    rwa [show ((1 : ℝ) / (1 + 1)) ^ 2 = 4⁻¹ by norm_num] at h
  have hterm : ∀ i, selfConvDeriv n u i ^ 2 = 2 * hermiteCoupling n 1 1 u i ^ 2 := fun i ↦ by
    rw [selfConvDeriv_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum : ∑ i, selfConvDeriv n u i ^ 2 ≤ 2⁻¹ * ∑ i, u i ^ 2 := by
    rw [sum_congr rfl fun i _ ↦ hterm i, ← mul_sum]
    calc (2 : ℝ) * ∑ i, hermiteCoupling n 1 1 u i ^ 2 ≤ 2 * (4⁻¹ * ∑ i, u i ^ 2) :=
          mul_le_mul_of_nonneg_left hcoup (by norm_num)
      _ = 2⁻¹ * ∑ i, u i ^ 2 := by ring
  calc euclidNorm (selfConvDeriv n u) = Real.sqrt (∑ i, selfConvDeriv n u i ^ 2) := rfl
    _ ≤ Real.sqrt (2⁻¹ * ∑ i, u i ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (Real.sqrt 2)⁻¹ * euclidNorm u := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_inv]
        rfl

/-- Paper Proposition B.1, last clause: `2^{-1/2}` *is* the Euclidean operator norm of `DT_n(h)`
on the tangent space `T_h M_n` of paper eq. (120), the bound of `euclidNorm_selfConvDeriv_le`
being attained at the third mode. That mode is a nonzero tangent vector as soon as `3 ≤ n`; for
`n = 2` the manifold `M_2` is a single point and there are no shape directions, which is why the
paper assumes `n ≥ 3` from here on. -/
theorem isGreatest_euclidNorm_selfConvDeriv (hn : 3 ≤ n) :
    IsGreatest {c : ℝ | ∃ u : Fin n → ℝ, u ≠ 0 ∧ ∑ i, u i = 0 ∧
        ∑ i, u i * sortedRoots n (heatPoly n 1) i = 0 ∧
        c = euclidNorm (selfConvDeriv n u) / euclidNorm u} (Real.sqrt 2)⁻¹ := by
  constructor
  · refine ⟨hermiteMode n 3 1, hermiteMode_ne_zero one_pos (by lia) hn,
      sum_hermiteMode one_pos (by lia) hn,
      sum_hermiteMode_mul_sortedRoots_heatPoly one_pos (by lia) hn (by lia), ?_⟩
    have hpos : 0 < euclidNorm (hermiteMode n 3 1) :=
      euclidNorm_pos (hermiteMode_ne_zero one_pos (by lia) hn)
    rw [selfConvDeriv_hermiteMode (by lia), euclidNorm_smul, abs_of_nonneg (by positivity),
      show (3 : ℕ) - 2 = 1 by lia, pow_one, mul_div_assoc, div_self hpos.ne', mul_one]
  · rintro c ⟨u, hu0, hu, hu', rfl⟩
    rw [div_le_iff₀ (euclidNorm_pos hu0)]
    exact euclidNorm_selfConvDeriv_le n hu hu'

/-! ### Paper Theorem B.2: the nonlinear local contraction -/

/-- The second constraint of paper eq. (116), to second order: on `M_n` the displacement
`d = r - h` satisfies `2⟨h, d⟩ + ‖d‖₂² = 0`, so its radial component is quadratic in its size. -/
theorem sum_sub_mul_sortedRoots_heatPoly {r : Fin n → ℝ} (hr : IsNormalizedRoots r) :
    ∑ i, (r i - sortedRoots n (heatPoly n 1) i) * sortedRoots n (heatPoly n 1) i =
      -(∑ i, (r i - sortedRoots n (heatPoly n 1) i) ^ 2) / 2 := by
  have hh := isNormalizedRoots_sortedRoots_heatPoly n
  have hexp := Finset.sum_sub_sq univ r (sortedRoots n (heatPoly n 1))
  rw [hr.sum_sq_eq, hh.sum_sq_eq] at hexp
  have hpair : ∑ i, (r i - sortedRoots n (heatPoly n 1) i) * sortedRoots n (heatPoly n 1) i =
      ∑ i, r i * sortedRoots n (heatPoly n 1) i - ∑ i, sortedRoots n (heatPoly n 1) i ^ 2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hpair, hh.sum_sq_eq]
  linarith

/-- Paper eq. (124)–(125): near the Hermite fixed point `T_n` contracts the Euclidean root
distance to `h` by `2^{-1/2}`, up to an error quadratic in that distance.

Two ingredients. The quadratic Taylor bound of `ToMathlib/Analysis/Calculus/ContDiff/RCLike.lean`
gives `T_n(h + d) - h = DT_n(h) d + R(d)` with `‖R(d)‖ ≤ C ‖d‖²` in Mathlib's *sup* norm; reading
it as a Euclidean bound costs a factor `√n`, which is invisible because the constant is
existential. And the constraint `‖r‖₂² = n(n-1)` forces the radial part of `d = r - h` to be
`a h` with `|a| ‖h‖₂ = ‖d‖₂²/(2‖h‖₂)`, again quadratic; on the remaining tangent part `DT_n(h)`
contracts by `2^{-1/2}` (`euclidNorm_selfConvDeriv_le`) and on `h` it is the identity
(`selfConvDeriv_sortedRoots_heatPoly`). -/
theorem exists_forall_euclidNorm_selfConvMap_sub_le (n : ℕ) :
    ∃ K > 0, ∃ R₀ > 0, ∀ r : Fin n → ℝ, IsNormalizedRoots r →
      euclidNorm (r - sortedRoots n (heatPoly n 1)) < R₀ →
        euclidNorm (selfConvMap r - sortedRoots n (heatPoly n 1)) ≤
          (Real.sqrt 2)⁻¹ * euclidNorm (r - sortedRoots n (heatPoly n 1)) +
            K * euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2 := by
  obtain ⟨C, R, hR, hC⟩ :=
    ((contDiffAt_selfConvMap (simpleRooted_conv_self_sortedRoots_heatPoly n)).of_le
      le_top).exists_forall_norm_sub_sub_fderiv_le_sq
  have hfd := (hasFDerivAt_selfConvMap n).fderiv
  have hfix := selfConvMap_sortedRoots_heatPoly n
  have hh := isNormalizedRoots_sortedRoots_heatPoly n
  have hC' : (0 : ℝ) < |C| + 1 := by positivity
  -- the Taylor remainder, read in the Euclidean length
  have hrem : ∀ r : Fin n → ℝ, euclidNorm (r - sortedRoots n (heatPoly n 1)) < R →
      euclidNorm (selfConvMap r - sortedRoots n (heatPoly n 1) -
          selfConvDeriv n (r - sortedRoots n (heatPoly n 1))) ≤
        Real.sqrt n * (|C| + 1) * euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2 := by
    intro r hlt
    have hball : r ∈ Metric.ball (sortedRoots n (heatPoly n 1)) R := by
      rw [mem_ball_iff_norm]
      exact lt_of_le_of_lt (norm_le_euclidNorm _) hlt
    have h1 := hC r hball
    rw [hfix, hfd] at h1
    have hnd : ‖r - sortedRoots n (heatPoly n 1)‖ ≤
        euclidNorm (r - sortedRoots n (heatPoly n 1)) := norm_le_euclidNorm _
    have hCle : C ≤ |C| + 1 := by have := le_abs_self C; linarith
    have h2 : C * ‖r - sortedRoots n (heatPoly n 1)‖ ^ 2 ≤
        (|C| + 1) * euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hCle (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnd 2) hC'.le)
    calc euclidNorm (selfConvMap r - sortedRoots n (heatPoly n 1) -
          selfConvDeriv n (r - sortedRoots n (heatPoly n 1)))
        ≤ Real.sqrt n * ‖selfConvMap r - sortedRoots n (heatPoly n 1) -
            selfConvDeriv n (r - sortedRoots n (heatPoly n 1))‖ :=
          euclidNorm_le_sqrt_card_mul_norm _
      _ ≤ Real.sqrt n * ((|C| + 1) * euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.sqrt_nonneg _)
      _ = Real.sqrt n * (|C| + 1) * euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2 := by ring
  rcases eq_or_lt_of_le (euclidNorm_nonneg (sortedRoots n (heatPoly n 1))) with hNh | hNh
  · -- `‖h‖₂ = 0` forces `n ≤ 1`, and then `M_n` is the single point `h`
    refine ⟨1, one_pos, R, hR, fun r hr _ ↦ ?_⟩
    have hr0 : euclidNorm r = 0 := by
      rw [euclidNorm, hr.sum_sq_eq, ← hh.sum_sq_eq, ← sq_euclidNorm, ← hNh]
      simp
    have hrh : r = sortedRoots n (heatPoly n 1) := by
      rw [euclidNorm_eq_zero_iff.1 hr0, euclidNorm_eq_zero_iff.1 hNh.symm]
    rw [hrh, hfix, sub_self, euclidNorm_zero]
    positivity
  · refine ⟨1 / (2 * euclidNorm (sortedRoots n (heatPoly n 1))) + Real.sqrt n * (|C| + 1),
      by positivity, R, hR, fun r hr hlt ↦ ?_⟩
    have hsq : euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2 =
        ∑ i, (r i - sortedRoots n (heatPoly n 1) i) ^ 2 := by
      rw [euclidNorm_sub, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hhsq : euclidNorm (sortedRoots n (heatPoly n 1)) ^ 2 =
        ∑ i, sortedRoots n (heatPoly n 1) i ^ 2 := sq_euclidNorm _
    -- the radial coefficient
    set a : ℝ := -(euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2) /
      (2 * euclidNorm (sortedRoots n (heatPoly n 1)) ^ 2) with ha
    set u : Fin n → ℝ := r - sortedRoots n (heatPoly n 1) - a • sortedRoots n (heatPoly n 1)
      with hu
    have hdh : ∑ i, (r i - sortedRoots n (heatPoly n 1) i) * sortedRoots n (heatPoly n 1) i =
        a * euclidNorm (sortedRoots n (heatPoly n 1)) ^ 2 := by
      rw [ha, sum_sub_mul_sortedRoots_heatPoly hr, hsq]
      field_simp
    have hue : ∀ i, u i = (r i - sortedRoots n (heatPoly n 1) i) -
        a * sortedRoots n (heatPoly n 1) i := fun i ↦ by simp [hu]
    have husum : ∑ i, u i = 0 := by
      rw [sum_congr rfl fun i _ ↦ hue i, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
        hr.sum_eq_zero, hh.sum_eq_zero]
      ring
    have hterm : ∀ i ∈ univ, u i * sortedRoots n (heatPoly n 1) i =
        (r i - sortedRoots n (heatPoly n 1) i) * sortedRoots n (heatPoly n 1) i -
          a * sortedRoots n (heatPoly n 1) i ^ 2 := fun i _ ↦ by rw [hue i]; ring
    have huh : ∑ i, u i * sortedRoots n (heatPoly n 1) i = 0 := by
      rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, hdh, hhsq]
      ring
    -- the tangent part is no longer than the displacement
    have hun : euclidNorm u ≤ euclidNorm (r - sortedRoots n (heatPoly n 1)) := by
      have hexp : ∑ i, u i ^ 2 = ∑ i, (r i - sortedRoots n (heatPoly n 1) i) ^ 2 -
          a ^ 2 * euclidNorm (sortedRoots n (heatPoly n 1)) ^ 2 := by
        have e1 : ∑ i, u i ^ 2 = ∑ i, (r i - sortedRoots n (heatPoly n 1) i) ^ 2 -
            2 * (a * ∑ i, (r i - sortedRoots n (heatPoly n 1) i) *
              sortedRoots n (heatPoly n 1) i) +
            a ^ 2 * ∑ i, sortedRoots n (heatPoly n 1) i ^ 2 := by
          simp only [mul_sum]
          rw [← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun i _ ↦ by rw [hue i]; ring
        rw [e1, hdh, hhsq]
        ring
      have hle : ∑ i, u i ^ 2 ≤ ∑ i, (r i - sortedRoots n (heatPoly n 1) i) ^ 2 := by
        rw [hexp]
        nlinarith [sq_nonneg a, sq_nonneg (euclidNorm (sortedRoots n (heatPoly n 1)))]
      rw [euclidNorm, euclidNorm_sub]
      exact Real.sqrt_le_sqrt hle
    -- the derivative, split into its tangent and radial parts
    have hEd : selfConvDeriv n (r - sortedRoots n (heatPoly n 1)) =
        selfConvDeriv n u + a • sortedRoots n (heatPoly n 1) := by
      have hsplit : r - sortedRoots n (heatPoly n 1) = u + a • sortedRoots n (heatPoly n 1) := by
        rw [hu]; abel
      rw [hsplit, map_add, map_smul, selfConvDeriv_sortedRoots_heatPoly]
    have hah : |a| * euclidNorm (sortedRoots n (heatPoly n 1)) =
        euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2 /
          (2 * euclidNorm (sortedRoots n (heatPoly n 1))) := by
      have habs : |a| = euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2 /
          (2 * euclidNorm (sortedRoots n (heatPoly n 1)) ^ 2) := by
        rw [ha, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (by positivity :
            (0 : ℝ) ≤ 2 * euclidNorm (sortedRoots n (heatPoly n 1)) ^ 2)]
      rw [habs]
      field_simp
    calc euclidNorm (selfConvMap r - sortedRoots n (heatPoly n 1))
        = euclidNorm (selfConvDeriv n (r - sortedRoots n (heatPoly n 1)) +
            (selfConvMap r - sortedRoots n (heatPoly n 1) -
              selfConvDeriv n (r - sortedRoots n (heatPoly n 1)))) := by
          congr 1
          abel
      _ ≤ euclidNorm (selfConvDeriv n (r - sortedRoots n (heatPoly n 1))) +
            euclidNorm (selfConvMap r - sortedRoots n (heatPoly n 1) -
              selfConvDeriv n (r - sortedRoots n (heatPoly n 1))) := euclidNorm_add_le _ _
      _ ≤ (euclidNorm (selfConvDeriv n u) +
            |a| * euclidNorm (sortedRoots n (heatPoly n 1))) +
            Real.sqrt n * (|C| + 1) * euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2 := by
          refine add_le_add ?_ (hrem r hlt)
          rw [hEd]
          exact le_trans (euclidNorm_add_le _ _)
            (by rw [euclidNorm_smul])
      _ ≤ ((Real.sqrt 2)⁻¹ * euclidNorm (r - sortedRoots n (heatPoly n 1)) +
            euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2 /
              (2 * euclidNorm (sortedRoots n (heatPoly n 1)))) +
            Real.sqrt n * (|C| + 1) * euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2 := by
          refine add_le_add (add_le_add ?_ (le_of_eq hah)) le_rfl
          exact le_trans (euclidNorm_selfConvDeriv_le n husum huh)
            (mul_le_mul_of_nonneg_left hun (by positivity))
      _ = (Real.sqrt 2)⁻¹ * euclidNorm (r - sortedRoots n (heatPoly n 1)) +
            (1 / (2 * euclidNorm (sortedRoots n (heatPoly n 1))) + Real.sqrt n * (|C| + 1)) *
              euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2 := by
          field_simp
          ring

/-- The one-step rate of paper Theorem B.2, `q = 2^{-1/2}`, is smaller than `1`. -/
theorem inv_sqrt_two_lt_one : (Real.sqrt 2)⁻¹ < 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  exact inv_lt_one_of_one_lt₀ (by nlinarith)

/-- The induction shared by paper Theorem B.2 and Corollary B.3: once the one-step estimate
(125) holds with constants `K` and `R₀`, a radius `δ ≤ R₀` with `2^{-1/2} + Kδ ≤ ρ < 1` makes
the `δ`-ball of `M_n` around `h` forward invariant and every iterate decay like `ρᵏ`. -/
theorem iterate_selfConvMap_of_forall {K R₀ δ ρ : ℝ}
    (hstep : ∀ r : Fin n → ℝ, IsNormalizedRoots r →
      euclidNorm (r - sortedRoots n (heatPoly n 1)) < R₀ →
        euclidNorm (selfConvMap r - sortedRoots n (heatPoly n 1)) ≤
          (Real.sqrt 2)⁻¹ * euclidNorm (r - sortedRoots n (heatPoly n 1)) +
            K * euclidNorm (r - sortedRoots n (heatPoly n 1)) ^ 2)
    (hK : 0 ≤ K) (hδR : δ ≤ R₀) (hρ : (Real.sqrt 2)⁻¹ + K * δ ≤ ρ) (hρ1 : ρ ≤ 1)
    {r : Fin n → ℝ} (hr : IsNormalizedRoots r)
    (hlt : euclidNorm (r - sortedRoots n (heatPoly n 1)) < δ) (k : ℕ) :
    IsNormalizedRoots (selfConvMap^[k] r) ∧
      euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1)) < δ ∧
      euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1)) ≤
        ρ ^ k * euclidNorm (r - sortedRoots n (heatPoly n 1)) := by
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) (le_trans (le_add_of_nonneg_right
    (mul_nonneg hK (le_trans (euclidNorm_nonneg _) hlt.le))) hρ)
  induction k with
  | zero => simpa using ⟨hr, hlt⟩
  | succ k ih =>
    obtain ⟨hrk, hltk, hbk⟩ := ih
    rw [Function.iterate_succ_apply']
    have he0 : 0 ≤ euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1)) :=
      euclidNorm_nonneg _
    have hnext : euclidNorm (selfConvMap (selfConvMap^[k] r) - sortedRoots n (heatPoly n 1)) ≤
        ρ * euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1)) := by
      calc euclidNorm (selfConvMap (selfConvMap^[k] r) - sortedRoots n (heatPoly n 1))
          ≤ (Real.sqrt 2)⁻¹ * euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1)) +
              K * euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1)) ^ 2 :=
            hstep _ hrk (lt_of_lt_of_le hltk hδR)
        _ = ((Real.sqrt 2)⁻¹ +
              K * euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1))) *
              euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1)) := by ring
        _ ≤ ρ * euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1)) :=
            mul_le_mul_of_nonneg_right (le_trans (by nlinarith) hρ) he0
    refine ⟨hrk.selfConvMap, lt_of_le_of_lt hnext ?_, ?_⟩
    · exact lt_of_le_of_lt (mul_le_of_le_one_left he0 hρ1) hltk
    · calc euclidNorm (selfConvMap (selfConvMap^[k] r) - sortedRoots n (heatPoly n 1))
          ≤ ρ * euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1)) := hnext
        _ ≤ ρ * (ρ ^ k * euclidNorm (r - sortedRoots n (heatPoly n 1))) :=
            mul_le_mul_of_nonneg_left hbk hρ0
        _ = ρ ^ (k + 1) * euclidNorm (r - sortedRoots n (heatPoly n 1)) := by ring

/-- The quantitative form behind paper Theorem B.2 and eq. (123): for every rate `ρ` strictly
between `2^{-1/2}` and `1` there is a `δ > 0` such that the `δ`-ball of `M_n` around `h` is
forward invariant under `T_n` and every iterate decays like `ρᵏ`. The radius is `δ = (ρ - q)/K`
capped by `R₀`, the two constants of paper eq. (125). -/
theorem exists_forall_euclidNorm_iterate_selfConvMap_sub_le_pow (n : ℕ) {ρ : ℝ}
    (hρ : (Real.sqrt 2)⁻¹ < ρ) (hρ1 : ρ ≤ 1) :
    ∃ δ > 0, ∀ r : Fin n → ℝ, IsNormalizedRoots r →
      euclidNorm (r - sortedRoots n (heatPoly n 1)) < δ → ∀ k : ℕ,
        IsNormalizedRoots (selfConvMap^[k] r) ∧
          euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1)) < δ ∧
          euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1)) ≤
            ρ ^ k * euclidNorm (r - sortedRoots n (heatPoly n 1)) := by
  obtain ⟨K, hK, R₀, hR₀, hstep⟩ := exists_forall_euclidNorm_selfConvMap_sub_le n
  refine ⟨min R₀ ((ρ - (Real.sqrt 2)⁻¹) / K),
    lt_min hR₀ (div_pos (by linarith) hK), fun r hr hlt k ↦ ?_⟩
  refine iterate_selfConvMap_of_forall hstep hK.le (min_le_left _ _) ?_ hρ1 hr hlt k
  have hKδ : K * min R₀ ((ρ - (Real.sqrt 2)⁻¹) / K) ≤ ρ - (Real.sqrt 2)⁻¹ := by
    calc K * min R₀ ((ρ - (Real.sqrt 2)⁻¹) / K) ≤ K * ((ρ - (Real.sqrt 2)⁻¹) / K) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = ρ - (Real.sqrt 2)⁻¹ := by field_simp
  linarith

/-- Paper Theorem B.2, eq. (122): for every `ε > 0` there is a `δ > 0` such that the `δ`-ball of
`M_n` around the Hermite vector is forward invariant under `T_n` and, on it, `T_n` contracts the
Euclidean root distance to `h` by `2^{-1/2} + ε`. -/
theorem exists_forall_euclidNorm_selfConvMap_sub_le_mul (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r : Fin n → ℝ, IsNormalizedRoots r →
      euclidNorm (r - sortedRoots n (heatPoly n 1)) < δ →
        euclidNorm (selfConvMap r - sortedRoots n (heatPoly n 1)) < δ ∧
          euclidNorm (selfConvMap r - sortedRoots n (heatPoly n 1)) ≤
            ((Real.sqrt 2)⁻¹ + ε) * euclidNorm (r - sortedRoots n (heatPoly n 1)) := by
  have hq1 := inv_sqrt_two_lt_one
  have hmin := min_le_left ε ((1 - (Real.sqrt 2)⁻¹) / 2)
  have hmin' := min_le_right ε ((1 - (Real.sqrt 2)⁻¹) / 2)
  have hm : 0 < min ε ((1 - (Real.sqrt 2)⁻¹) / 2) := lt_min hε (by linarith)
  obtain ⟨δ, hδ, hmain⟩ := exists_forall_euclidNorm_iterate_selfConvMap_sub_le_pow n
    (ρ := (Real.sqrt 2)⁻¹ + min ε ((1 - (Real.sqrt 2)⁻¹) / 2)) (by linarith) (by linarith)
  refine ⟨δ, hδ, fun r hr hlt ↦ ?_⟩
  obtain ⟨-, hb, hbd⟩ := hmain r hr hlt 1
  rw [Function.iterate_one] at hb
  rw [Function.iterate_one, pow_one] at hbd
  exact ⟨hb, le_trans hbd (mul_le_mul_of_nonneg_right (by linarith) (euclidNorm_nonneg _))⟩

/-- Paper eq. (123): iterating the contraction of Theorem B.2. -/
theorem exists_forall_euclidNorm_iterate_selfConvMap_sub_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r : Fin n → ℝ, IsNormalizedRoots r →
      euclidNorm (r - sortedRoots n (heatPoly n 1)) < δ → ∀ k : ℕ,
        euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1)) ≤
          ((Real.sqrt 2)⁻¹ + ε) ^ k * euclidNorm (r - sortedRoots n (heatPoly n 1)) := by
  have hq1 := inv_sqrt_two_lt_one
  have hmin := min_le_left ε ((1 - (Real.sqrt 2)⁻¹) / 2)
  have hmin' := min_le_right ε ((1 - (Real.sqrt 2)⁻¹) / 2)
  have hm : 0 < min ε ((1 - (Real.sqrt 2)⁻¹) / 2) := lt_min hε (by linarith)
  obtain ⟨δ, hδ, hmain⟩ := exists_forall_euclidNorm_iterate_selfConvMap_sub_le_pow n
    (ρ := (Real.sqrt 2)⁻¹ + min ε ((1 - (Real.sqrt 2)⁻¹) / 2)) (by linarith) (by linarith)
  refine ⟨δ, hδ, fun r hr hlt k ↦ le_trans (hmain r hr hlt k).2.2 ?_⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith) k) (euclidNorm_nonneg _)

/-! ### Paper Corollary B.3: the exact dyadic rate -/

/-- Paper Corollary B.3, eq. (126): the exact dyadic rate `2^{-k/2}`, with a prefactor
`exp(Bₙ e₀)` that tends to `1` as the initial root vector tends to `h`. The quadratic remainder
accumulates only through `∏ⱼ (1 + (K/q) eⱼ) ≤ exp((K/q) ∑ⱼ eⱼ)`, and the geometric decay of
Theorem B.2 — here at the intermediate rate `ρ = (1 + q)/2` — makes `∑ⱼ eⱼ` finite. -/
theorem exists_forall_euclidNorm_iterate_selfConvMap_sub_le_exp (n : ℕ) :
    ∃ δ > 0, ∃ B > 0, ∀ r : Fin n → ℝ, IsNormalizedRoots r →
      euclidNorm (r - sortedRoots n (heatPoly n 1)) < δ → ∀ k : ℕ,
        euclidNorm (selfConvMap^[k] r - sortedRoots n (heatPoly n 1)) ≤
          Real.exp (B * euclidNorm (r - sortedRoots n (heatPoly n 1))) *
            ((Real.sqrt 2)⁻¹ ^ k * euclidNorm (r - sortedRoots n (heatPoly n 1))) := by
  obtain ⟨K, hK, R₀, hR₀, hstep⟩ := exists_forall_euclidNorm_selfConvMap_sub_le n
  have hq0 : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have hq1 := inv_sqrt_two_lt_one
  set q := (Real.sqrt 2)⁻¹ with hqdef
  set ρ := (1 + q) / 2 with hρdef
  have hρ1 : ρ < 1 := by rw [hρdef]; linarith
  have hρ0 : 0 < ρ := by rw [hρdef]; linarith
  have hqρ : q < ρ := by rw [hρdef]; linarith
  refine ⟨min R₀ ((ρ - q) / K), lt_min hR₀ (div_pos (by linarith) hK),
    K / (q * (1 - ρ)), by positivity, fun r hr hlt k ↦ ?_⟩
  have hδR : min R₀ ((ρ - q) / K) ≤ R₀ := min_le_left _ _
  have hKδ : q + K * min R₀ ((ρ - q) / K) ≤ ρ := by
    have h1 : K * min R₀ ((ρ - q) / K) ≤ K * ((ρ - q) / K) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
    have h2 : K * ((ρ - q) / K) = ρ - q := by field_simp
    linarith
  have hdec := fun j ↦ iterate_selfConvMap_of_forall hstep hK.le hδR hKδ hρ1.le hr hlt j
  -- the distances along the orbit, named so that the induction can speak about them
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ,
      ∀ j, E j = euclidNorm (selfConvMap^[j] r - sortedRoots n (heatPoly n 1)) := ⟨_, fun _ ↦ rfl⟩
  have hE0 : ∀ j, 0 ≤ E j := fun j ↦ by rw [hE j]; exact euclidNorm_nonneg _
  have hEinit : E 0 = euclidNorm (r - sortedRoots n (heatPoly n 1)) := by rw [hE 0]; simp
  have hEdec : ∀ j, E j ≤ ρ ^ j * E 0 := fun j ↦ by
    rw [hE j, hEinit]; exact (hdec j).2.2
  have hEstep : ∀ j, E (j + 1) ≤ q * E j + K * E j ^ 2 := fun j ↦ by
    rw [hE (j + 1), hE j, Function.iterate_succ_apply']
    exact hstep _ (hdec j).1 (lt_of_lt_of_le (hdec j).2.1 hδR)
  -- the accumulated remainder
  have hmain : ∀ j, E j ≤ q ^ j * E 0 * Real.exp (K / q * ∑ i ∈ range j, E i) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hfac : q * E j + K * E j ^ 2 = q * E j * (1 + K / q * E j) := by
        field_simp
      calc E (j + 1) ≤ q * E j + K * E j ^ 2 := hEstep j
        _ = q * E j * (1 + K / q * E j) := hfac
        _ ≤ q * E j * Real.exp (K / q * E j) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (K / q * E j)])
              (mul_nonneg hq0.le (hE0 j))
        _ ≤ q * (q ^ j * E 0 * Real.exp (K / q * ∑ i ∈ range j, E i)) *
              Real.exp (K / q * E j) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih hq0.le) (Real.exp_nonneg _)
        _ = q ^ (j + 1) * E 0 * Real.exp (K / q * ∑ i ∈ range (j + 1), E i) := by
            rw [sum_range_succ, mul_add, Real.exp_add]; ring
  -- the geometric bound on the accumulated remainder
  have hgeom : ∀ j : ℕ, (1 - ρ) * ∑ i ∈ range j, ρ ^ i = 1 - ρ ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  have hsumρ : ∑ i ∈ range k, ρ ^ i ≤ 1 / (1 - ρ) := by
    rw [le_div_iff₀ (by linarith), mul_comm, hgeom k]
    nlinarith [pow_nonneg hρ0.le k]
  have hsumE : ∑ i ∈ range k, E i ≤ E 0 / (1 - ρ) :=
    calc ∑ i ∈ range k, E i ≤ ∑ i ∈ range k, ρ ^ i * E 0 := sum_le_sum fun i _ ↦ hEdec i
      _ = (∑ i ∈ range k, ρ ^ i) * E 0 := by rw [sum_mul]
      _ ≤ 1 / (1 - ρ) * E 0 := mul_le_mul_of_nonneg_right hsumρ (hE0 0)
      _ = E 0 / (1 - ρ) := by ring
  have hfinal : K / q * ∑ i ∈ range k, E i ≤ K / (q * (1 - ρ)) * E 0 :=
    calc K / q * ∑ i ∈ range k, E i ≤ K / q * (E 0 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left hsumE (by positivity)
      _ = K / (q * (1 - ρ)) * E 0 := by field_simp
  rw [← hE k, ← hEinit]
  calc E k ≤ q ^ k * E 0 * Real.exp (K / q * ∑ i ∈ range k, E i) := hmain k
    _ ≤ q ^ k * E 0 * Real.exp (K / (q * (1 - ρ)) * E 0) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hfinal)
          (mul_nonneg (pow_nonneg hq0.le k) (hE0 0))
    _ = Real.exp (K / (q * (1 - ρ)) * E 0) * (q ^ k * E 0) := by ring

/-- Paper Appendix B, last paragraph: at the fixed point the derivative cocycle is `DT_n(h)ᵏ`,
whose multiplier on the `m`-th mode is `exp(k Λ_{m-2})` with the Lyapunov exponent
`Λ_j = -(j/2) log 2`, `1 ≤ j ≤ n - 2`. -/
theorem iterate_selfConvDeriv_hermiteMode (hm : 2 ≤ m) (n : ℕ) (k : ℕ) :
    (selfConvDeriv n)^[k] (hermiteMode n m 1) =
      Real.exp (k * (-(((m : ℝ) - 2) / 2) * Real.log 2)) • hermiteMode n m 1 := by
  have hpow : (selfConvDeriv n)^[k] (hermiteMode n m 1) =
      ((Real.sqrt 2)⁻¹ ^ (m - 2)) ^ k • hermiteMode n m 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, selfConvDeriv_hermiteMode hm, smul_smul,
        pow_succ]
  rw [hpow]
  congr 1
  rw [← Real.exp_log (show (0 : ℝ) < ((Real.sqrt 2)⁻¹ ^ (m - 2)) ^ k by positivity)]
  congr 1
  rw [Real.log_pow, Real.log_pow, Real.log_inv, Real.log_sqrt (by norm_num), Nat.cast_sub hm]
  push_cast
  ring

end FiniteFree
