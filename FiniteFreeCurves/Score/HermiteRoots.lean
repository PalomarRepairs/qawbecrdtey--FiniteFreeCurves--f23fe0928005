module

public import FiniteFreeCurves.Polynomial.Affine
public import FiniteFreeCurves.Score.Hermite
public import FiniteFreeCurves.Score.Information
public import ToMathlib.Analysis.Calculus.LocalExtr.Rolle
public import ToMathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The real roots of the heat polynomials and their statistics

Book §4.3.3, paper eq. (26)–(27). For `τ > 0` the heat polynomial `H_{n,τ}` of
`Score/Hermite.lean` has `n` distinct real roots, and the sorted root vector `h` of `H_{n,τ}`
has mean `0`, variance `(n - 1) τ`, the *radial score* `s(h) = h / (2τ)`, and Fisher
information `1 / ((n - 1) τ)`. This file is the point where the algebra of `Score/Hermite.lean`,
valid over any field of characteristic zero, meets the real line.

**Real-rootedness by Rolle's theorem against a Gaussian.** The recursion
`H_{n+1,τ} = X H_{n,τ} - τ H_{n,τ}'` (`heatPoly_succ`) says exactly that

  `d/dx (H_{n,τ}(x) e^{-x²/(2τ)}) = -τ⁻¹ H_{n+1,τ}(x) e^{-x²/(2τ)}`.

So if `H_{n,τ}` has `n` distinct real roots then `g(x) = H_{n,τ}(x) e^{-x²/(2τ)}` vanishes at
each of them and at `±∞` (`Polynomial.tendsto_eval_mul_exp_neg_mul_sq_cocompact`), and Rolle's
theorem gives a critical point of `g`, that is a root of `H_{n+1,τ}`, between consecutive roots
(`exists_hasDerivAt_eq_zero`, counted by `Finset.card_le_of_interleaved`) and beyond each
extreme root (the half-line versions `exists_hasDerivAt_eq_zero_of_tendsto_atTop`/`_atBot` of
`ToMathlib/`): `n + 1` distinct real roots of a polynomial of degree `n + 1`, which is
`SimpleRooted` by `simpleRooted_of_natDegree_le_card_roots_toFinset`. This is the classical
proof for the Hermite polynomials, and it runs for every `τ > 0` at once, so Mathlib's
`Polynomial.hermite` is never dilated: the real Hermite polynomial is `H_{n,1}`
(`heatPoly_one`), and its simple real roots are the case `τ = 1` (`simpleRooted_map_hermite`).
No `hermiteR` is defined for the same reason.

**Statistics from the Hermite equation.** The mean and the variance are Vieta's formulas
(`coeff_rootPoly_succ`, `two_mul_coeff_rootPoly`) applied to the two top coefficients of
`H_{n,τ}` below the leading one (`coeff_heatPoly_succ`, `coeff_heatPoly_add_two`, which are
read off the Hermite equation). The radial score is the Hermite equation
`τ H'' - X H' + n H = 0` evaluated at a root `hᵢ`, where the last term vanishes, combined with
`s(h)ᵢ = H''(hᵢ) / (2 H'(hᵢ))` (`score_eq_derivative_ratio`). The Fisher information follows.

**Hypotheses.** Distinct real roots need `0 < τ`; at `τ = 0` the heat polynomial is `Xⁿ`, still
real-rooted, and every statement that does not use distinctness (real-rootedness, the mean, the
variance, the sums of the roots) is stated for `0 ≤ τ`. The statements about the score need
`0 < τ`, since the score of a repeated root vector is not the paper's score.
-/

open Polynomial Finset Filter Topology Set
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ}

/-! ### Real roots -/

/-- The logarithmic-Gaussian derivative identity behind the induction: with
`g(x) = H_{n,τ}(x) e^{-x²/(2τ)}` one has `g'(x) = -τ⁻¹ H_{n+1,τ}(x) e^{-x²/(2τ)}`. -/
theorem hasDerivAt_eval_heatPoly_mul_exp {τ : ℝ} (hτ : τ ≠ 0) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x ↦ (heatPoly n τ).eval x * Real.exp (-(2 * τ)⁻¹ * x ^ 2))
      (-τ⁻¹ * (heatPoly (n + 1) τ).eval x * Real.exp (-(2 * τ)⁻¹ * x ^ 2)) x := by
  have h := (Polynomial.hasDerivAt (heatPoly n τ) x).mul
    ((((hasDerivAt_id x).pow 2).const_mul (-(2 * τ)⁻¹)).exp)
  refine h.congr_deriv ?_
  rw [heatPoly_succ, eval_sub, eval_mul, eval_X, eval_smul, smul_eq_mul]
  simp only [Pi.pow_apply, id_eq, Nat.add_one_sub_one, pow_one, mul_one]
  generalize Real.exp (-(2 * τ)⁻¹ * x ^ 2) = e
  field_simp
  ring

/-- A root of `H_{n,τ}` is a zero of `g`, and a zero of `g'` is a root of `H_{n+1,τ}`. -/
theorem eval_heatPoly_succ_eq_zero_of_hasDerivAt_eq_zero {τ : ℝ} (hτ : τ ≠ 0) {n : ℕ} {c : ℝ}
    (h : -τ⁻¹ * (heatPoly (n + 1) τ).eval c * Real.exp (-(2 * τ)⁻¹ * c ^ 2) = 0) :
    (heatPoly (n + 1) τ).eval c = 0 := by
  have h2 := (Real.exp_pos (-(2 * τ)⁻¹ * c ^ 2)).ne'
  simpa [hτ, h2] using h

/-- The inductive step of the Gaussian Rolle argument: if `H_{n,τ}` (with `1 ≤ n`) has `n`
distinct real roots, then `H_{n+1,τ}` has `n + 1` of them. -/
theorem simpleRooted_heatPoly_succ {τ : ℝ} (hτ : 0 < τ) (hn : 1 ≤ n)
    (h : SimpleRooted (heatPoly n τ)) : SimpleRooted (heatPoly (n + 1) τ) := by
  set H := heatPoly n τ with hH
  set H' := heatPoly (n + 1) τ with hH'
  set g : ℝ → ℝ := fun x ↦ H.eval x * Real.exp (-(2 * τ)⁻¹ * x ^ 2) with hg
  set g' : ℝ → ℝ := fun x ↦ -τ⁻¹ * H'.eval x * Real.exp (-(2 * τ)⁻¹ * x ^ 2) with hg'
  have hd : ∀ x, HasDerivAt g (g' x) x := fun x ↦ hasDerivAt_eval_heatPoly_mul_exp hτ.ne' n x
  have hcont : ∀ x, ContinuousAt g x := fun x ↦ (hd x).continuousAt
  have hlim : Tendsto g (cocompact ℝ) (𝓝 0) :=
    H.tendsto_eval_mul_exp_neg_mul_sq_cocompact (by positivity)
  -- the root sets
  set s := H.roots.toFinset with hs
  set t := H'.roots.toFinset with ht
  have hH0 : H ≠ 0 := (heatPoly_monic n τ).ne_zero
  have hH'0 : H' ≠ 0 := (heatPoly_monic (n + 1) τ).ne_zero
  have hs_card : s.card = n := by
    rw [hs, Multiset.toFinset_card_of_nodup h.nodup, ← h.realRooted.natDegree_eq_card_roots,
      hH, natDegree_heatPoly]
  have hs_ne : s.Nonempty := card_pos.1 (by lia)
  have hgs : ∀ x ∈ s, g x = 0 := fun x hx ↦ by
    have : H.eval x = 0 := (mem_roots hH0).1 (Multiset.mem_toFinset.1 hx)
    simp [hg, this]
  have hmem_t : ∀ c, g' c = 0 → c ∈ t := fun c hc ↦
    Multiset.mem_toFinset.2 ((mem_roots hH'0).2
      (eval_heatPoly_succ_eq_zero_of_hasDerivAt_eq_zero hτ.ne' hc))
  -- a root of `H'` beyond the largest root of `H`
  obtain ⟨cp, hcp, hcp'⟩ := exists_hasDerivAt_eq_zero_of_tendsto_atTop (hgs _ (s.max'_mem hs_ne))
    (hcont _).continuousWithinAt (hlim.mono_left atTop_le_cocompact) fun x _ ↦ hd x
  -- and one below the smallest root of `H`
  obtain ⟨cm, hcm, hcm'⟩ := exists_hasDerivAt_eq_zero_of_tendsto_atBot (hgs _ (s.min'_mem hs_ne))
    (hcont _).continuousWithinAt (hlim.mono_left atBot_le_cocompact) fun x _ ↦ hd x
  have hcmt : cm ∈ t := hmem_t _ hcm'
  have hcpt : cp ∈ t := hmem_t _ hcp'
  have hlt : cm < cp := by
    have := s.min'_le_max' hs_ne
    rw [Set.mem_Iio] at hcm
    rw [Set.mem_Ioi] at hcp
    linarith
  -- between consecutive roots of `H` there is a root of `H'`, distinct from `cm` and `cp`
  set t' := (t.erase cm).erase cp with ht'
  have hcard : s.card ≤ t'.card + 1 := by
    refine card_le_of_interleaved fun x hx y hy hxy _ ↦ ?_
    obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_zero hxy
      (fun w _ ↦ (hcont w).continuousWithinAt) (by rw [hgs x hx, hgs y hy]) fun w _ ↦ hd w
    refine ⟨z, ?_, hz.1, hz.2⟩
    have h1 : s.min' hs_ne ≤ x := s.min'_le x hx
    have h2 : y ≤ s.max' hs_ne := s.le_max' y hy
    rw [Set.mem_Iio] at hcm
    rw [Set.mem_Ioi] at hcp
    refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, hmem_t z hz'⟩⟩
    · exact ne_of_lt (by linarith [hz.2])
    · exact ne_of_gt (by linarith [hz.1])
  have ht'_card : t'.card = t.card - 2 := by
    rw [ht', card_erase_of_mem (mem_erase.2 ⟨hlt.ne', hcpt⟩), card_erase_of_mem hcmt]
    lia
  have ht_pos : 2 ≤ t.card := by
    have hsub : ({cm, cp} : Finset ℝ) ⊆ t := by
      intro c hc
      rcases mem_insert.1 hc with rfl | hc
      · exact hcmt
      · rw [mem_singleton.1 hc]
        exact hcpt
    have := Finset.card_le_card hsub
    rwa [card_pair hlt.ne] at this
  refine simpleRooted_of_natDegree_le_card_roots_toFinset ?_
  rw [natDegree_heatPoly]
  lia

/-- Book §4.3.3 (2), paper eq. (26): for `τ > 0` the heat polynomial `H_{n,τ}` has `n` distinct
real roots. -/
theorem simpleRooted_heatPoly {τ : ℝ} (hτ : 0 < τ) : SimpleRooted (heatPoly n τ) := by
  induction n with
  | zero =>
    rw [heatPoly_zero_left]
    exact ⟨Splits.of_natDegree_le_one (by simp), by simp⟩
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : heatPoly 1 τ = X := by
        rw [heatPoly_succ, heatPoly_zero_left]
        simp
      rw [this]
      exact ⟨Splits.of_natDegree_le_one (by simp), by simp⟩
    · exact simpleRooted_heatPoly_succ hτ hn ih

/-- For `τ ≥ 0` the heat polynomial is real-rooted; at `τ = 0` it is `Xⁿ`. -/
theorem realRooted_heatPoly {τ : ℝ} (hτ : 0 ≤ τ) : RealRooted (heatPoly n τ) := by
  rcases hτ.eq_or_lt with rfl | hτ
  · rw [heatPoly_zero_right]
    exact Splits.X_pow n
  · exact (simpleRooted_heatPoly hτ).realRooted

/-- `H_{n,τ}` is the root polynomial of its own sorted root vector. -/
theorem rootPoly_sortedRoots_heatPoly {τ : ℝ} (hτ : 0 ≤ τ) :
    rootPoly (sortedRoots n (heatPoly n τ)) = heatPoly n τ :=
  rootPoly_sortedRoots (heatPoly_monic n τ) (natDegree_heatPoly n τ) (realRooted_heatPoly hτ)

/-- Mathlib's probabilists' Hermite polynomial `Heₙ`, read over `ℝ`, has `n` distinct real
roots: it is `H_{n,1}`. -/
theorem simpleRooted_map_hermite (n : ℕ) :
    SimpleRooted ((hermite n).map (Int.castRingHom ℝ)) := by
  rw [← heatPoly_one]
  exact simpleRooted_heatPoly one_pos

/-- Paper eq. (5): `H_{n,τ} = τ^{n/2} Heₙ(x / √τ)` for `τ ≥ 0`, with Mathlib's `scaleRoots` as
the dilation. This is the paper's definition of `H_{n,τ}`, recovered from the heat-operator
definition through `scaleRoots_heatPoly` with `c = √τ`. -/
theorem heatPoly_eq_scaleRoots_sqrt {τ : ℝ} (hτ : 0 ≤ τ) :
    heatPoly n τ = ((hermite n).map (Int.castRingHom ℝ)).scaleRoots (Real.sqrt τ) := by
  rw [← heatPoly_one, scaleRoots_heatPoly, Real.sq_sqrt hτ, mul_one]

/-- The root vector of `H_{n,τ}` is `√τ` times the root vector of `H_{n,1}`: the roots of the
heat polynomials form one ray, parametrised by the square root of the heat parameter. Every
statistic of the roots of `H_{n,τ}` therefore follows from the case `τ = 1` and the scaling
laws of `Score/Information.lean` — which is how `Equality/Hermite.lean` computes the entropy
and the entropy power of a Hermite root vector. -/
theorem sortedRoots_heatPoly_eq_smul {τ : ℝ} (hτ : 0 ≤ τ) :
    sortedRoots n (heatPoly n τ) = Real.sqrt τ • sortedRoots n (heatPoly n 1) := by
  have h1 : rootPoly (Real.sqrt τ • sortedRoots n (heatPoly n 1)) = heatPoly n τ := by
    rw [← scaleRoots_rootPoly, rootPoly_sortedRoots_heatPoly zero_le_one, scaleRoots_heatPoly,
      Real.sq_sqrt hτ, mul_one]
  rw [← h1, sortedRoots_rootPoly]
  exact fun i j hij ↦ by
    simpa using mul_le_mul_of_nonneg_left
      (sortedRoots_monotone (p := heatPoly n 1) (by
        rw [← (realRooted_heatPoly zero_le_one).natDegree_eq_card_roots, natDegree_heatPoly]) hij)
      (Real.sqrt_nonneg τ)

/-- For `τ > 0` the root vector of `H_{n,τ}` has pairwise distinct coordinates. -/
theorem injective_sortedRoots_heatPoly {τ : ℝ} (hτ : 0 < τ) :
    Function.Injective (sortedRoots n (heatPoly n τ)) :=
  ((strictMono_sortedRoots_iff (natDegree_heatPoly n τ)
    (realRooted_heatPoly hτ.le)).2 (simpleRooted_heatPoly hτ).nodup).injective

/-- At a root of `H_{n,τ}` the derivative does not vanish: the roots are simple. -/
theorem eval_derivative_heatPoly_ne_zero {τ : ℝ} (hτ : 0 < τ) (i : Fin n) :
    (derivative (heatPoly n τ)).eval (sortedRoots n (heatPoly n τ) i) ≠ 0 := by
  have hne := eval_derivative_rootPoly_ne_zero (injective_sortedRoots_heatPoly hτ) i
  rwa [rootPoly_sortedRoots_heatPoly hτ.le] at hne

/-- Each root of `H_{n,τ}` is a root: `H_{n,τ}(hᵢ) = 0`. -/
theorem eval_heatPoly_sortedRoots {τ : ℝ} (hτ : 0 ≤ τ) (i : Fin n) :
    (heatPoly n τ).eval (sortedRoots n (heatPoly n τ) i) = 0 := by
  have hz := eval_rootPoly_self (sortedRoots n (heatPoly n τ)) i
  rwa [rootPoly_sortedRoots_heatPoly hτ] at hz

/-- The general form of `sortedRoots_heatPoly_eq_smul`: dilating the heat parameter by `c²`
dilates the root vector by `c`. -/
theorem sortedRoots_heatPoly_sq_mul {τ c : ℝ} (hτ : 0 ≤ τ) (hc : 0 ≤ c) :
    sortedRoots n (heatPoly n (c ^ 2 * τ)) = c • sortedRoots n (heatPoly n τ) := by
  rw [sortedRoots_heatPoly_eq_smul (by positivity), sortedRoots_heatPoly_eq_smul hτ,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ c ^ 2), Real.sqrt_sq hc, smul_smul]

/-! ### Mean and variance -/

/-- The roots of `H_{n,τ}` add up to `0`: the coefficient of `Xⁿ⁻¹` vanishes. -/
theorem sum_sortedRoots_heatPoly {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ i, sortedRoots n (heatPoly n τ) i = 0 := by
  rcases n with _ | n
  · simp
  · have h := coeff_rootPoly_succ (sortedRoots (n + 1) (heatPoly (n + 1) τ))
    rw [rootPoly_sortedRoots_heatPoly hτ, coeff_heatPoly_succ] at h
    linarith

/-- The sum of the squared roots of `H_{n,τ}` is `τ n (n - 1)`: Vieta applied to the
coefficient of `Xⁿ⁻²`. -/
theorem sum_sq_sortedRoots_heatPoly {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ i, sortedRoots n (heatPoly n τ) i ^ 2 = τ * n * ((n : ℝ) - 1) := by
  rcases n with _ | _ | n
  · simp
  · have h := sum_sortedRoots_heatPoly (n := 1) hτ
    rw [Fin.sum_univ_one] at h
    rw [Fin.sum_univ_one, h]
    simp
  · have h := two_mul_coeff_rootPoly (sortedRoots (n + 2) (heatPoly (n + 2) τ))
    rw [rootPoly_sortedRoots_heatPoly hτ, coeff_heatPoly_add_two,
      sum_sortedRoots_heatPoly hτ] at h
    push_cast
    linarith

/-- Book §4.3.3 (2): the roots of `H_{n,τ}` have mean `0`. -/
theorem expect_sortedRoots_heatPoly {τ : ℝ} (hτ : 0 ≤ τ) :
    𝔼 i, sortedRoots n (heatPoly n τ) i = 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_sortedRoots_heatPoly hτ, zero_div]

/-- Book §4.3.3 (2), paper eq. (26): the roots of `H_{n,τ}` have variance `(n - 1) τ`. -/
theorem variance_sortedRoots_heatPoly {τ : ℝ} (hτ : 0 ≤ τ) (hn : 1 ≤ n) :
    variance (sortedRoots n (heatPoly n τ)) = ((n : ℝ) - 1) * τ := by
  rw [variance_eq_sum_sq_div_sub_sq, expect_sortedRoots_heatPoly hτ, sum_sq_sortedRoots_heatPoly hτ]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
  field_simp
  ring

/-! ### The radial score -/

/-- Book §4.3.3 (3), paper eq. (27): the score of the roots of `H_{n,τ}` is radial,
`s(h) = h / (2τ)`. The Hermite equation at a root `hᵢ` reads `τ H''(hᵢ) = hᵢ H'(hᵢ)`. -/
theorem score_sortedRoots_heatPoly {τ : ℝ} (hτ : 0 < τ) :
    score (sortedRoots n (heatPoly n τ)) = (2 * τ)⁻¹ • sortedRoots n (heatPoly n τ) := by
  set h := sortedRoots n (heatPoly n τ) with hh
  have hP : rootPoly h = heatPoly n τ := rootPoly_sortedRoots_heatPoly hτ.le
  have hinj : Function.Injective h := injective_sortedRoots_heatPoly hτ
  funext i
  have hroot : (heatPoly n τ).eval (h i) = 0 := eval_heatPoly_sortedRoots hτ.le i
  have hode := congrArg (eval (h i)) (heatPoly_ode n τ)
  simp only [eval_add, eval_sub, eval_smul, eval_mul, eval_X, smul_eq_mul, hroot, mul_zero,
    add_zero, eval_zero] at hode
  have hne := eval_derivative_rootPoly_ne_zero hinj i
  rw [hP] at hne
  rw [score_eq_derivative_ratio hinj i, hP, Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination hode

/-- Book §4.3.3 (4): the Fisher information of `H_{n,τ}` is `1 / ((n - 1) τ)`; in particular
the unit-variance Hermite polynomial `H_{n,1/(n-1)}` has Fisher information `1`. -/
theorem fisherInfo_sortedRoots_heatPoly {τ : ℝ} (hτ : 0 < τ) (hn : 2 ≤ n) :
    fisherInfo (sortedRoots n (heatPoly n τ)) = 1 / (((n : ℝ) - 1) * τ) := by
  rw [fisherInfo, score_sortedRoots_heatPoly hτ]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, sum_sq_sortedRoots_heatPoly hτ.le]
  have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast (by lia : n ≠ 0)
  have h2 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp
  ring

end FiniteFree
