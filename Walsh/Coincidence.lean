module

public import Walsh.Polarization
public import FiniteFreeCurves.Convolution.Def
public import FiniteFreeCurves.Polynomial.RootVector
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The coincidence theorem for `⊞[n]` on half-planes

Walsh's coincidence theorem in the form the proof of Walsh's theorem needs (book, chapter on
Walsh's theorem, §"The coincidence theorem"): if the root vector `α ∈ ℂⁿ` lies in an open
half-plane `H`, `q` has degree `≤ n`, and `x` is a root of `P_α ⊞[n] q`, then `x - ζ` is a root
of `q` for some `ζ ∈ H`; that is, the roots of `P_α ⊞[n] q` lie in `H + roots(q)`.

The proof is the two-line reduction to the Grace–Walsh–Szegő theorem of
`Walsh/Polarization.lean`. The function `P ↦ (P ⊞[n] q)(x)` is a linear functional of `P` of
degree `≤ n`, and by the differential-operator form of the convolution
(`FiniteFree.conv_eq_sum_iterate_derivative`) it is the polarization pairing `pair n g P` with

  `g = shiftPoly n q x = ∑ₖ (-1)ᵏ (hasseDeriv k q)(x) Xᵏ`,

the polynomial `ζ ↦ q(x - ζ)` (`eval_conv_eq_pair`, `eval_shiftPoly`). Grace–Walsh–Szegő
turns `pair n g P_α` into `g(ζ) = q(x - ζ)` for some `ζ ∈ H`.

The book describes this step through the permutation formula (paper Lemma 2.1); the formal proof
does not need it, because the pairing form of `(P_z ⊞[n] q)(x)` already exhibits it as a
symmetric multi-affine function of `z`.
-/

open Polynomial Finset FiniteFree
open scoped BigOperators

namespace Walsh

/-- The polynomial `ζ ↦ q(x - ζ)`, written through its Taylor coefficients at `x` and truncated
at degree `n`: `∑ₖ (-1)ᵏ (hasseDeriv k q)(x) · Xᵏ`. For `q` of degree `≤ n` nothing is lost by
the truncation (`eval_shiftPoly`). -/
noncomputable def shiftPoly (n : ℕ) (q : ℂ[X]) (x : ℂ) : ℂ[X] :=
  ∑ k ∈ range (n + 1), C ((-1) ^ k * (q.hasseDeriv k).eval x) * X ^ k

/-- The coefficients of `shiftPoly n q x` below the truncation degree. -/
theorem coeff_shiftPoly {n : ℕ} (q : ℂ[X]) (x : ℂ) {k : ℕ} (hk : k ≤ n) :
    (shiftPoly n q x).coeff k = (-1) ^ k * (hasseDeriv k q).eval x := by
  simp only [shiftPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_range.2 (by lia)) h

/-- `shiftPoly n q x` has degree at most `n`. -/
theorem natDegree_shiftPoly_le (n : ℕ) (q : ℂ[X]) (x : ℂ) : (shiftPoly n q x).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (natDegree_C_mul_X_pow_le _ _).trans (by rw [Finset.mem_range] at hk; lia)

/-- `shiftPoly n q x` is the polynomial `ζ ↦ q(x - ζ)`. -/
theorem eval_shiftPoly {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) (x ζ : ℂ) :
    (shiftPoly n q x).eval ζ = q.eval (x - ζ) := by
  rw [shiftPoly, eval_finsetSum, show q.eval (x - ζ) = (taylor x q).eval (-ζ) by
    rw [taylor_eval, neg_add_eq_sub],
    eval_eq_sum_range' (n := n + 1) (by rw [natDegree_taylor]; lia)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, taylor_coeff, neg_pow]
  ring

/-- The link between the convolution and the polarization pairing:
`(P ⊞[n] q)(x) = ⟨shiftPoly n q x, P⟩ₙ` for `q` of degree `≤ n` (and any `P`: both sides only
read the coefficients of `P` in degrees `≤ n`). -/
theorem eval_conv_eq_pair {n : ℕ} (P : ℂ[X]) {q : ℂ[X]} (hq : q.natDegree ≤ n) (x : ℂ) :
    (P ⊞[n] q).eval x = pair n (shiftPoly n q x) P := by
  rw [conv_comm, conv_eq_sum_iterate_derivative hq, eval_finsetSum, pair]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hD : (derivative^[k] q).eval x = k.factorial * (hasseDeriv k q).eval x := by
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul]
  have h2 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  rw [eval_smul, coeff_shiftPoly q x (by lia), smul_eq_mul, hD,
    mul_right_comm ((-1 : ℂ) ^ k), h2, one_mul]
  have hc : (n.choose k : ℂ) = n.factorial / (k.factorial * (n - k).factorial) :=
    Nat.cast_choose ℂ (show k ≤ n by lia)
  have h4 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h6 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h7 : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (n - k).factorial_ne_zero
  rw [hc]
  field_simp

/-- Walsh's coincidence theorem for `⊞[n]` and an open half-plane `H = {z | c < im (u z)}`,
`u ≠ 0`: if every coordinate of `α` lies in `H` and `x` is a root of `P_α ⊞[n] q`, where `q` has
degree `≤ n`, then `x - ζ` is a root of `q` for some `ζ ∈ H`. -/
theorem exists_eval_sub_eq_zero {u : ℂ} (hu : u ≠ 0) {c : ℝ} {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i, c < (u * α i).im) {q : ℂ[X]} (hq : q.natDegree ≤ n) {x : ℂ}
    (hx : (rootPoly α ⊞[n] q).eval x = 0) :
    ∃ ζ : ℂ, c < (u * ζ).im ∧ q.eval (x - ζ) = 0 := by
  obtain ⟨ζ, hζ, hpair⟩ := exists_pair_eq_eval hu (natDegree_shiftPoly_le n q x) hα
  refine ⟨ζ, hζ, ?_⟩
  rw [← eval_shiftPoly hq, ← hpair]
  exact (hx ▸ eval_conv_eq_pair (rootPoly α) hq x).symm

end Walsh
