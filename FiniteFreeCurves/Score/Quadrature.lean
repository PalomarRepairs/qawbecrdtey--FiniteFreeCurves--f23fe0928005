module

public import FiniteFreeCurves.Score.HermiteRoots

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gauss–Hermite quadrature

The paper's Appendix A proves that the modes `v⁽ᵐ'τ⁾` of eq. (104) are mutually orthogonal by
citing Gauss–Hermite quadrature (Szegő). Mathlib has no Gaussian quadrature (it has the
trapezoidal rule, `trapezoidal_integral`) and no orthogonality of the Hermite
polynomials, so this file builds both, and builds them *algebraically*: no integral, no measure,
no Gaussian density appears.

The substitute for the Gaussian integral is the **moment functional**

  `𝓛_τ p = (exp((τ/2) ∂²) p)(0) = (heatOp _ (-τ) p).eval 0`,

the inverse heat operator of `Score/Hermite.lean` read at the origin (`gaussExpect`). It is the
integral of `p` against the centered Gaussian of variance `τ`, but nothing below needs to know
that. The truncation index of `heatOp` is taken to be `p.natDegree`, which is always large
enough, and `gaussExpect_eq_eval_heatOp` says that any other large enough index gives the same
value; that is what makes `gaussExpect` additive with no degree hypothesis.

Three facts carry the file.

* **Integration by parts**, `gaussExpect_X_mul`: `𝓛(X p) = τ 𝓛(p')`. It is the commutator
  `heatOp_X_mul` evaluated at `0`, where the term `X · heatOp p` dies. Classically it is
  `∫ x p e^{-x²/2τ} = τ ∫ p' e^{-x²/2τ}`.
* **Orthogonality**, `gaussExpect_heatPoly_mul_heatPoly`: `𝓛(H_{a,τ} H_{b,τ}) = δ_{a,b} a! τᵃ`.
  From `𝓛(H_{k,τ}) = δ_{k,0}` (the inverse heat operator turns `H_{k,τ}` back into `Xᵏ`) and
  integration by parts, the recursion `H_{a+1,τ} = X H_{a,τ} - τ H_{a,τ}'` gives
  `𝓛(H_{a+1,τ} H_{b,τ}) = τ 𝓛(H_{a,τ} H_{b,τ}')`, and the Appell property finishes the
  induction. No three-term recurrence and no case split on `a = 0` are needed.
* **Christoffel–Darboux**, `christoffelDarboux`: `(X - y) Kₙ(X, y)` telescopes, where `Kₙ` is
  the kernel `cdKernel`, cleared of denominators so that its `k`-th coefficient is
  `(n! τⁿ)/(k! τᵏ) · H_{k,τ}(y)`. The induction step is the three-term recurrence and the
  scalar identity `(n+1)! τⁿ⁺¹ = (n+1) τ · n! τⁿ` (`cdKernel_succ`).

At a root `hᵢ` of `H_{n+1,τ}` the right-hand side of Christoffel–Darboux collapses to a multiple
of the cofactor `H_{n+1,τ}/(X - hᵢ)`, so the cofactor *is* the kernel up to a scalar
(`gaussExpect_cofactor`), and `𝓛` reads off its `H_{0,τ}` coefficient:
`𝓛(H_{n+1,τ}/(X - hᵢ)) = (n+1)! τⁿ / H'(hᵢ)`. That single value is the whole quadrature rule:
dividing by `H'(hᵢ)` once more gives the weight

  `ωᵢ = n! τⁿ⁻¹ / H_{n,τ}'(hᵢ)`²  (`gaussWeight`),

and `gaussExpect_eq_sum_gaussWeight` is exactness on every polynomial of degree `< 2n`: divide
by `H_{n,τ}`, whose quotient has degree `< n` and is therefore `𝓛`-orthogonal to `H_{n,τ}`
(`gaussExpect_mul_heatPoly`, through the graded basis `exists_sum_heatPoly`), and interpolate
the remainder at the nodes (`eq_sum_smul_rootPoly_succAbove`, Lagrange interpolation done by
hand through `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`, since only the cofactors
`P_{h ∘ i.succAbove}` of `Polynomial/RootVector.lean` are needed and not Mathlib's
`Lagrange.interpolate`).

The consumer is `Outlook/Coupling.lean`, which needs exactly `sum_eval_heatPoly_mul_div_sq`,
paper eq. (112): the heat polynomials of degree `< n` are orthogonal for the discrete inner
product at the roots of `H_{n,τ}` weighted by `H_{n,τ}'(hᵢ)⁻²`.
-/

open Polynomial Finset

namespace FiniteFree

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-! ### The Gaussian moment functional -/

/-- The Gaussian moment functional of variance `τ`, `𝓛 p = (exp((τ/2) ∂²) p)(0)`: the inverse
heat operator read at the origin. The truncation index is `p.natDegree`, which is always large
enough; `gaussExpect_eq_eval_heatOp` says any larger index gives the same value. -/
noncomputable def gaussExpect (τ : K) (p : K[X]) : K := (heatOp p.natDegree (-τ) p).eval 0

omit [CharZero K] in
theorem gaussExpect_eq_eval_heatOp {p : K[X]} {N : ℕ} (hp : p.natDegree ≤ 2 * N + 1) (τ : K) :
    gaussExpect τ p = (heatOp N (-τ) p).eval 0 := by
  rcases le_total N p.natDegree with h | h
  · rw [gaussExpect, heatOp_eq_of_le hp h]
  · rw [gaussExpect, heatOp_eq_of_le (by lia) h]

omit [CharZero K] in
@[simp]
theorem gaussExpect_zero (τ : K) : gaussExpect τ (0 : K[X]) = 0 := by simp [gaussExpect]

omit [CharZero K] in
theorem gaussExpect_add (τ : K) (p q : K[X]) :
    gaussExpect τ (p + q) = gaussExpect τ p + gaussExpect τ q := by
  set N := max p.natDegree q.natDegree with hN
  rw [gaussExpect_eq_eval_heatOp (N := N) (by have := natDegree_add_le p q; lia),
    gaussExpect_eq_eval_heatOp (N := N) (by lia), gaussExpect_eq_eval_heatOp (N := N) (by lia),
    map_add, eval_add]

omit [CharZero K] in
theorem gaussExpect_smul (τ c : K) (p : K[X]) :
    gaussExpect τ (c • p) = c * gaussExpect τ p := by
  rw [gaussExpect_eq_eval_heatOp (N := p.natDegree) ((natDegree_smul_le c p).trans (by lia)),
    gaussExpect_eq_eval_heatOp (N := p.natDegree) (by lia), map_smul, eval_smul, smul_eq_mul]

omit [CharZero K] in
theorem gaussExpect_neg (τ : K) (p : K[X]) : gaussExpect τ (-p) = -gaussExpect τ p := by
  simpa using gaussExpect_smul τ (-1) p

omit [CharZero K] in
theorem gaussExpect_sub (τ : K) (p q : K[X]) :
    gaussExpect τ (p - q) = gaussExpect τ p - gaussExpect τ q := by
  rw [sub_eq_add_neg, gaussExpect_add, gaussExpect_neg, sub_eq_add_neg]

omit [CharZero K] in
theorem gaussExpect_sum {ι : Type*} (τ : K) (s : Finset ι) (f : ι → K[X]) :
    gaussExpect τ (∑ i ∈ s, f i) = ∑ i ∈ s, gaussExpect τ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, gaussExpect_add, ih]

omit [CharZero K] in
@[simp]
theorem gaussExpect_C (τ c : K) : gaussExpect τ (C c) = c := by
  rw [gaussExpect_eq_eval_heatOp (N := 0) (by simp), heatOp_apply]
  simp

/-- Integration by parts for the Gaussian: `𝓛(X p) = τ 𝓛(p')`. -/
theorem gaussExpect_X_mul (τ : K) (p : K[X]) :
    gaussExpect τ (X * p) = τ * gaussExpect τ (derivative p) := by
  have hXp : (X * p).natDegree ≤ 2 * p.natDegree + 1 :=
    (natDegree_mul_le).trans (by simp [natDegree_X]; lia)
  rw [gaussExpect_eq_eval_heatOp hXp,
    heatOp_X_mul (n := p.natDegree) (by lia),
    gaussExpect_eq_eval_heatOp (N := p.natDegree) ((natDegree_derivative_le p).trans (by lia)),
    derivative_heatOp]
  simp

/-! ### The heat polynomials are orthogonal for it -/

/-- `𝓛(H_{k,τ}) = δ_{k,0}`: the inverse heat operator turns `H_{k,τ}` back into `Xᵏ`. -/
theorem gaussExpect_heatPoly (τ : K) (k : ℕ) :
    gaussExpect τ (heatPoly k τ) = if k = 0 then 1 else 0 := by
  rw [gaussExpect_eq_eval_heatOp (N := k) (by rw [natDegree_heatPoly]; lia), heatPoly,
    heatOp_heatOp (by rw [natDegree_X_pow]; lia), neg_add_cancel, heatOp_zero]
  rcases k with _ | k <;> simp

/-- Hermite orthogonality, algebraically: `𝓛(H_{a,τ} H_{b,τ}) = δ_{a,b} a! τᵃ`. -/
theorem gaussExpect_heatPoly_mul_heatPoly (τ : K) (a b : ℕ) :
    gaussExpect τ (heatPoly a τ * heatPoly b τ) =
      if a = b then (a.factorial : K) * τ ^ a else 0 := by
  induction a generalizing b with
  | zero =>
    rw [heatPoly_zero_left, one_mul, gaussExpect_heatPoly]
    rcases b with _ | b <;> simp
  | succ a ih =>
    have hmul : heatPoly (a + 1) τ * heatPoly b τ =
        X * (heatPoly a τ * heatPoly b τ) - τ • (derivative (heatPoly a τ) * heatPoly b τ) := by
      rw [heatPoly_succ, sub_mul, smul_mul_assoc, mul_assoc]
    have key : gaussExpect τ (heatPoly (a + 1) τ * heatPoly b τ) =
        τ * gaussExpect τ (heatPoly a τ * derivative (heatPoly b τ)) := by
      rw [hmul, gaussExpect_sub, gaussExpect_smul, gaussExpect_X_mul, derivative_mul,
        gaussExpect_add]
      ring
    rcases b with _ | b
    · rw [key, heatPoly_zero_left, derivative_one, mul_zero, gaussExpect_zero, mul_zero]
      simp
    · rw [key, derivative_heatPoly, mul_smul_comm, gaussExpect_smul, ih]
      rcases eq_or_ne a b with rfl | hab
      · rw [ite_eq_left rfl, ite_eq_left rfl, Nat.factorial_succ]
        push_cast
        ring
      · rw [ite_eq_right hab, ite_eq_right (by lia : a + 1 ≠ b + 1)]
        ring

/-! ### The heat polynomials as a graded basis -/

omit [CharZero K] in
/-- Every polynomial of degree `< d` is a combination of `H_{0,τ}, …, H_{d-1,τ}`: the heat
polynomials are monic of increasing degree. -/
theorem exists_sum_heatPoly (τ : K) (d : ℕ) {p : K[X]} (hp : ∀ m, d ≤ m → p.coeff m = 0) :
    ∃ c : ℕ → K, p = ∑ k ∈ range d, c k • heatPoly k τ := by
  induction d generalizing p with
  | zero => exact ⟨0, by simpa using Polynomial.ext fun m ↦ by simpa using hp m (Nat.zero_le m)⟩
  | succ d ih =>
    have hcoeff : (heatPoly d τ).coeff d = 1 := by
      have := (heatPoly_monic (K := K) d τ).coeff_natDegree
      rwa [natDegree_heatPoly] at this
    have hp' : ∀ m, d ≤ m → (p - p.coeff d • heatPoly d τ).coeff m = 0 := by
      intro m hm
      rcases eq_or_lt_of_le hm with rfl | hm'
      · rw [coeff_sub, coeff_smul, hcoeff, smul_eq_mul, mul_one, sub_self]
      · rw [coeff_sub, coeff_smul, hp m (by lia),
          coeff_eq_zero_of_natDegree_lt (p := heatPoly d τ) (n := m)
            (by rw [natDegree_heatPoly]; lia), smul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih hp'
    refine ⟨Function.update c d (p.coeff d), ?_⟩
    have hlow : ∑ k ∈ range d, Function.update c d (p.coeff d) k • heatPoly k τ =
        ∑ k ∈ range d, c k • heatPoly k τ :=
      sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (mem_range.1 hk).ne _ _]
    rw [sum_range_succ, hlow, Function.update_self, ← hc, sub_add_cancel]

/-- `H_{n,τ}` is orthogonal to every polynomial of degree `< n`. -/
theorem gaussExpect_mul_heatPoly (τ : K) {q : K[X]} (hq : ∀ m, n ≤ m → q.coeff m = 0) :
    gaussExpect τ (q * heatPoly n τ) = 0 := by
  obtain ⟨c, rfl⟩ := exists_sum_heatPoly τ n hq
  rw [sum_mul, gaussExpect_sum]
  refine sum_eq_zero fun k hk ↦ ?_
  rw [smul_mul_assoc, gaussExpect_smul, gaussExpect_heatPoly_mul_heatPoly,
    ite_eq_right (mem_range.1 hk).ne, mul_zero]

/-! ### The Christoffel–Darboux kernel -/

/-- The Christoffel–Darboux kernel of the heat polynomials, cleared of denominators:
`Kₙ(X, y) = ∑_{k ≤ n} (n! τⁿ)/(k! τᵏ) · H_{k,τ}(y) · H_{k,τ}(X)`. -/
noncomputable def cdKernel (n : ℕ) (τ y : K) : K[X] :=
  ∑ k ∈ range (n + 1),
    ((n.factorial : K) * τ ^ n / ((k.factorial : K) * τ ^ k) * (heatPoly k τ).eval y) •
      heatPoly k τ

theorem cdKernel_succ {τ : K} (hτ : τ ≠ 0) (n : ℕ) (y : K) :
    cdKernel (n + 1) τ y = (((n : K) + 1) * τ) • cdKernel n τ y +
      ((heatPoly (n + 1) τ).eval y) • heatPoly (n + 1) τ := by
  have hfac : ∀ m : ℕ, ((m.factorial : K)) ≠ 0 := fun m ↦ Nat.cast_ne_zero.2 m.factorial_ne_zero
  rw [cdKernel, sum_range_succ, cdKernel, smul_sum]
  congr 1
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
    congr 1
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  · rw [div_self (mul_ne_zero (hfac _) (pow_ne_zero _ hτ)), one_mul]

/-- The Christoffel–Darboux formula for the heat polynomials. -/
theorem christoffelDarboux {τ : K} (hτ : τ ≠ 0) (n : ℕ) (y : K) :
    (X - C y) * cdKernel n τ y = ((heatPoly n τ).eval y) • heatPoly (n + 1) τ -
      ((heatPoly (n + 1) τ).eval y) • heatPoly n τ := by
  induction n with
  | zero =>
    have h1 : heatPoly 1 τ = (X : K[X]) := by
      rw [heatPoly_succ, heatPoly_zero_left]
      simp
    rw [cdKernel, sum_range_one, heatPoly_zero_left, h1]
    simp [smul_eq_C_mul]
  | succ n ih =>
    have hrec : heatPoly (n + 2) τ =
        X * heatPoly (n + 1) τ - (τ * ((n : K) + 1)) • heatPoly n τ := by
      rw [heatPoly_succ (n + 1) τ, derivative_heatPoly, smul_smul]
    have hrecy : (heatPoly (n + 2) τ).eval y =
        y * (heatPoly (n + 1) τ).eval y - τ * ((n : K) + 1) * (heatPoly n τ).eval y := by
      rw [hrec]
      simp
    rw [cdKernel_succ hτ, mul_add, mul_smul_comm, ih, hrecy, hrec]
    simp only [smul_eq_C_mul, map_sub, map_mul, map_add, map_one, map_natCast]
    ring

/-- The total Gaussian mass of the Christoffel–Darboux kernel: only its `H_{0,τ}` term
survives. -/
theorem gaussExpect_cdKernel (τ : K) (n : ℕ) (y : K) :
    gaussExpect τ (cdKernel n τ y) = (n.factorial : K) * τ ^ n := by
  rw [cdKernel, gaussExpect_sum, sum_eq_single 0]
  · rw [gaussExpect_smul, gaussExpect_heatPoly, ite_eq_left rfl, heatPoly_zero_left]
    simp
  · intro k _ hk
    rw [gaussExpect_smul, gaussExpect_heatPoly, ite_eq_right hk, mul_zero]
  · intro h
    exact absurd (mem_range.2 n.succ_pos) h

/-- The Gaussian mass of a cofactor: if `H_{n+1,τ} = (X - y) G` with `y` a root, then
`𝓛(G) H_{n,τ}(y) = n! τⁿ`. This is Christoffel–Darboux at `y`, where the kernel collapses to a
multiple of `G`. -/
theorem gaussExpect_cofactor {τ : K} (hτ : τ ≠ 0) (n : ℕ) {y : K} {G : K[X]}
    (hG : heatPoly (n + 1) τ = (X - C y) * G) (hy : (heatPoly (n + 1) τ).eval y = 0) :
    gaussExpect τ G * (heatPoly n τ).eval y = (n.factorial : K) * τ ^ n := by
  have hX : (X - C y : K[X]) ≠ 0 := X_sub_C_ne_zero y
  have hcd := christoffelDarboux hτ n y
  rw [hy, zero_smul, sub_zero, hG, smul_eq_C_mul, ← mul_assoc, mul_comm (C _),
    mul_assoc] at hcd
  have hker : cdKernel n τ y = C ((heatPoly n τ).eval y) * G := mul_left_cancel₀ hX hcd
  have hval := congrArg (gaussExpect τ) hker
  rw [gaussExpect_cdKernel, ← smul_eq_C_mul, gaussExpect_smul] at hval
  linear_combination -hval

/-! ### Gauss–Hermite quadrature -/

section Real

variable {τ : ℝ}

/-- The Gauss–Hermite weight at the `i`-th root of `H_{n,τ}`, paper Appendix A after
eq. (111). -/
noncomputable def gaussWeight (n : ℕ) (τ : ℝ) (i : Fin n) : ℝ :=
  (n.factorial : ℝ) * τ ^ (n - 1) /
    ((derivative (heatPoly n τ)).eval (sortedRoots n (heatPoly n τ) i)) ^ 2

/-- `H_{n+1,τ}` splits off the linear factor at its `i`-th root; the cofactor is the root
polynomial of the remaining coordinates. -/
theorem heatPoly_eq_X_sub_C_mul (hτ : 0 ≤ τ) (i : Fin (n + 1)) :
    heatPoly (n + 1) τ = (X - C (sortedRoots (n + 1) (heatPoly (n + 1) τ) i)) *
      rootPoly (sortedRoots (n + 1) (heatPoly (n + 1) τ) ∘ i.succAbove) := by
  conv_lhs => rw [← rootPoly_sortedRoots_heatPoly hτ]
  exact rootPoly_eq_X_sub_C_mul _ i

/-- The cofactor at the `i`-th root takes the value `H'(hᵢ)` there, and vanishes at every
other root. -/
theorem eval_rootPoly_succAbove (hτ : 0 ≤ τ) (i j : Fin (n + 1)) :
    (rootPoly (sortedRoots (n + 1) (heatPoly (n + 1) τ) ∘ i.succAbove)).eval
        (sortedRoots (n + 1) (heatPoly (n + 1) τ) j) =
      if j = i then (derivative (heatPoly (n + 1) τ)).eval
        (sortedRoots (n + 1) (heatPoly (n + 1) τ) i) else 0 := by
  rcases eq_or_ne j i with rfl | hji
  · rw [ite_eq_left rfl]
    have hd := congrArg derivative (heatPoly_eq_X_sub_C_mul (n := n) hτ j)
    rw [derivative_mul] at hd
    rw [hd]
    simp
  · rw [ite_eq_right hji, eval_rootPoly]
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hji
    exact prod_eq_zero (mem_univ k) (by simp [hk])

/-- The Gaussian mass of the `i`-th cofactor: `𝓛(H_{n+1,τ}/(X - hᵢ)) = (n+1)! τⁿ / H'(hᵢ)`.
This is Christoffel–Darboux at the node `hᵢ`. -/
theorem gaussExpect_rootPoly_succAbove (hτ : 0 < τ) (i : Fin (n + 1)) :
    gaussExpect τ (rootPoly (sortedRoots (n + 1) (heatPoly (n + 1) τ) ∘ i.succAbove)) =
      ((n + 1).factorial : ℝ) * τ ^ n /
        (derivative (heatPoly (n + 1) τ)).eval
          (sortedRoots (n + 1) (heatPoly (n + 1) τ) i) := by
  have hfac := heatPoly_eq_X_sub_C_mul (n := n) hτ.le i
  have hroot := eval_heatPoly_sortedRoots (n := n + 1) hτ.le i
  have hD : (derivative (heatPoly (n + 1) τ)).eval
      (sortedRoots (n + 1) (heatPoly (n + 1) τ) i) =
      ((n : ℝ) + 1) * (heatPoly n τ).eval (sortedRoots (n + 1) (heatPoly (n + 1) τ) i) := by
    rw [derivative_heatPoly, eval_smul, smul_eq_mul]
  have key := gaussExpect_cofactor hτ.ne' n hfac hroot
  rw [eq_div_iff (eval_derivative_heatPoly_ne_zero hτ i), hD, Nat.factorial_succ]
  push_cast
  linear_combination ((n : ℝ) + 1) * key

/-- Lagrange interpolation at the roots of `H_{n+1,τ}`: a polynomial of degree `≤ n` is the
combination of the cofactors with coefficients `r(hⱼ)/H'(hⱼ)`. -/
theorem eq_sum_smul_rootPoly_succAbove (hτ : 0 < τ) {r : ℝ[X]} (hr : r.natDegree ≤ n) :
    r = ∑ j, (r.eval (sortedRoots (n + 1) (heatPoly (n + 1) τ) j) /
        (derivative (heatPoly (n + 1) τ)).eval (sortedRoots (n + 1) (heatPoly (n + 1) τ) j)) •
      rootPoly (sortedRoots (n + 1) (heatPoly (n + 1) τ) ∘ j.succAbove) := by
  have hdeg : (r - ∑ j, (r.eval (sortedRoots (n + 1) (heatPoly (n + 1) τ) j) /
      (derivative (heatPoly (n + 1) τ)).eval (sortedRoots (n + 1) (heatPoly (n + 1) τ) j)) •
        rootPoly (sortedRoots (n + 1) (heatPoly (n + 1) τ) ∘ j.succAbove)).natDegree
      < Fintype.card (Fin (n + 1)) := by
    refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le hr ?_)) (by simp)
    exact natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (natDegree_smul_le _ _).trans (natDegree_rootPoly _).le
  refine sub_eq_zero.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (injective_sortedRoots_heatPoly hτ) (fun i ↦ ?_) hdeg)
  rw [eval_sub, eval_finsetSum, sum_eq_single i]
  · rw [eval_smul, smul_eq_mul, eval_rootPoly_succAbove hτ.le i i, ite_eq_left rfl,
      div_mul_cancel₀ _ (eval_derivative_heatPoly_ne_zero hτ i), sub_self]
  · intro j _ hji
    rw [eval_smul, smul_eq_mul, eval_rootPoly_succAbove hτ.le j i, ite_eq_right hji.symm, mul_zero]
  · intro hi
    exact absurd (mem_univ i) hi

/-- Gauss–Hermite quadrature: the `n` roots of `H_{n,τ}`, with the weights
`n! τⁿ⁻¹/H'(hᵢ)²`, integrate every polynomial of degree `< 2n` exactly against the centered
Gaussian of variance `τ`. -/
theorem gaussExpect_eq_sum_gaussWeight (hτ : 0 < τ) (hn : 1 ≤ n) {p : ℝ[X]}
    (hp : p.natDegree < 2 * n) :
    gaussExpect τ p = ∑ i, gaussWeight n τ i * p.eval (sortedRoots n (heatPoly n τ) i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hmonic := heatPoly_monic (K := ℝ) (m + 1) τ
  have hone : heatPoly (m + 1) τ ≠ 1 := fun hc ↦ by
    have := natDegree_heatPoly (K := ℝ) (m + 1) τ
    rw [hc, natDegree_one] at this
    lia
  have hmod : p %ₘ heatPoly (m + 1) τ + heatPoly (m + 1) τ * (p /ₘ heatPoly (m + 1) τ) = p :=
    modByMonic_add_div p _
  have hrdeg : (p %ₘ heatPoly (m + 1) τ).natDegree ≤ m := by
    have := natDegree_modByMonic_lt p hmonic hone
    rw [natDegree_heatPoly] at this
    lia
  have hqdeg : (p /ₘ heatPoly (m + 1) τ).natDegree ≤ m := by
    rw [natDegree_divByMonic _ hmonic, natDegree_heatPoly]
    lia
  -- the quotient part is Gaussian-orthogonal to `H_{m+1,τ}`
  have hquot : gaussExpect τ (heatPoly (m + 1) τ * (p /ₘ heatPoly (m + 1) τ)) = 0 := by
    rw [mul_comm]
    exact gaussExpect_mul_heatPoly τ fun k hk ↦
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hqdeg (by lia))
  -- the nodes see only the remainder
  have hnode : ∀ i, p.eval (sortedRoots (m + 1) (heatPoly (m + 1) τ) i) =
      (p %ₘ heatPoly (m + 1) τ).eval (sortedRoots (m + 1) (heatPoly (m + 1) τ) i) := by
    intro i
    have hroot := eval_heatPoly_sortedRoots (n := m + 1) hτ.le i
    have hev := congrArg (Polynomial.eval (sortedRoots (m + 1) (heatPoly (m + 1) τ) i)) hmod
    rw [eval_add, eval_mul, hroot, zero_mul, add_zero] at hev
    exact hev.symm
  conv_lhs => rw [← hmod]
  rw [gaussExpect_add, hquot, add_zero]
  conv_lhs => rw [eq_sum_smul_rootPoly_succAbove hτ hrdeg]
  rw [gaussExpect_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [gaussExpect_smul, gaussExpect_rootPoly_succAbove hτ, hnode i, gaussWeight,
    Nat.add_sub_cancel]
  field_simp

/-- The Gauss–Hermite weights are positive. -/
theorem gaussWeight_pos (hτ : 0 < τ) (i : Fin n) : 0 < gaussWeight n τ i := by
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  exact div_pos (by positivity) (sq_pos_of_ne_zero (eval_derivative_heatPoly_ne_zero hτ i))

/-- Paper eq. (112): the heat polynomials of degree `< n` are orthogonal for the discrete inner
product at the roots of `H_{n,τ}` weighted by `H'(hᵢ)⁻²`. This is Gauss–Hermite quadrature
applied to `H_{a,τ} H_{b,τ}`, whose degree `a + b` is at most `2n - 2`. -/
theorem sum_eval_heatPoly_mul_div_sq (hτ : 0 < τ) (hn : 1 ≤ n) {a b : ℕ}
    (ha : a < n) (hb : b < n) :
    (n.factorial : ℝ) * τ ^ (n - 1) *
        ∑ i, (heatPoly a τ).eval (sortedRoots n (heatPoly n τ) i) *
          (heatPoly b τ).eval (sortedRoots n (heatPoly n τ) i) /
            ((derivative (heatPoly n τ)).eval (sortedRoots n (heatPoly n τ) i)) ^ 2 =
      if a = b then (a.factorial : ℝ) * τ ^ a else 0 := by
  have hdeg : (heatPoly a τ * heatPoly b τ).natDegree < 2 * n :=
    lt_of_le_of_lt (natDegree_mul_le.trans
      (by rw [natDegree_heatPoly, natDegree_heatPoly])) (by lia)
  have hq := gaussExpect_eq_sum_gaussWeight hτ hn hdeg
  rw [gaussExpect_heatPoly_mul_heatPoly] at hq
  rw [hq, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [gaussWeight, eval_mul]; ring

end Real

end FiniteFree
