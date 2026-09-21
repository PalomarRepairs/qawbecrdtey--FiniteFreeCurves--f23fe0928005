module

public import FiniteFreeCurves.Convolution.Atoms
public import FiniteFreeCurves.Convolution.Symbol
public import FiniteFreeCurves.Polynomial.Rolle
public import ToMathlib.Algebra.Polynomial.RingDivision
public import ToMathlib.Analysis.Polynomial.Wronskian

@[expose] public section

/-!
# The one-root pencil

Paper Section 5, eq. (66), book §9.1.1. Hold the fixed factor `q` and all but one root of
`P_α`, and let the `j`-th root travel: `f_t = (x - t) pⱼ` with `pⱼ = ∏_{k ≠ j} (x - α_k)`.
Because the frozen operator `T_q` of `Convolution/Symbol.lean` is linear, the output is an
*affine* function of the position `t`,

  `T_q f_t = aⱼ - t bⱼ`,  `aⱼ = T_q (x pⱼ)`,  `bⱼ = T_q pⱼ`,

which is `conv_rootPoly_update` below; here `f_t` is `rootPoly (Function.update α j t)` and
`aⱼ`, `bⱼ` are `pencilConst` and `pencilSlope`. Everything is stated in degree `n + 1`, so that
the cofactor `pⱼ = rootPoly (α ∘ j.succAbove)` is an honest root vector on `Fin n` and no
truncated subtraction appears.

Three facts about the pencil are what paper Theorem 5.1 needs.

* `bⱼ` is **simple-rooted** of degree `n` (`simpleRooted_pencilSlope`). By paper eq. (65)
  (`conv_succ`, here `pencilSlope_eq_conv_normDeriv`) it is `pⱼ ⊞[n] (q'/(n+1))`, a convolution
  of the simple `pⱼ` with the real-rooted `q'/(n+1)` (Rolle), so Fujie's theorem applies.
* **Every** member of the pencil is simple-rooted (`simpleRooted_conv_rootPoly_update`), as soon
  as `q` is not a point mass: `f_t` has multiplicities at most `2` and `q` at most `n`, while a
  repeated output root would need them to add up to at least `n + 3` (Fujie again).
* Hence the **Wronskian** `W(bⱼ, aⱼ) = bⱼ aⱼ' - bⱼ' aⱼ` is strictly positive on `ℝ`
  (`eval_wronskian_pencil_pos`), by `Polynomial.eval_wronskian_pos` in
  `ToMathlib/Analysis/Polynomial/Wronskian.lean`. This replaces the book's planned
  Hermite–Kakeya–Obreschkoff milestone: `W` is monic of degree `2n` and, by the two previous
  points, has no real root at all, so it never changes sign. The one-sided Jacobian entry is
  `Eᵢⱼ = bⱼ(γᵢ)/r'(γᵢ) = W(γᵢ)/r'(γᵢ)²` (`Contraction/Jacobian.lean`), whence its positivity.

"`q` is not a point mass" is carried here as `∀ b, q ≠ (X - C b) ^ (n + 1)`; on root vectors it
is "`β` is not constant", and `rootPoly_eq_pow_iff` connects the two.
-/

open Polynomial Finset

namespace FiniteFree

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-! ### The two polynomials of the pencil -/

/-- Paper eq. (66): the value `aⱼ = T_q(x pⱼ)` of the one-root pencil at `t = 0`. -/
noncomputable def pencilConst (q : K[X]) (α : Fin (n + 1) → K) (j : Fin (n + 1)) : K[X] :=
  (X * rootPoly (α ∘ j.succAbove)) ⊞[n + 1] q

/-- Paper eq. (66): the slope `bⱼ = T_q pⱼ` of the one-root pencil. -/
noncomputable def pencilSlope (q : K[X]) (α : Fin (n + 1) → K) (j : Fin (n + 1)) : K[X] :=
  rootPoly (α ∘ j.succAbove) ⊞[n + 1] q

variable (q : K[X]) (α : Fin (n + 1) → K) (j : Fin (n + 1))

omit [CharZero K] in
/-- Paper eq. (66): the output of the one-root pencil is affine in the position `t` of the
moving root, because `T_q` is linear. -/
theorem conv_rootPoly_update (t : K) :
    rootPoly (Function.update α j t) ⊞[n + 1] q = pencilConst q α j - t • pencilSlope q α j := by
  rw [rootPoly_update, sub_mul, ← smul_eq_C_mul, conv_sub_left, conv_smul_left]
  rfl

omit [CharZero K] in
/-- At `t = αⱼ` the pencil is the convolution itself. -/
theorem conv_rootPoly_eq_pencil :
    rootPoly α ⊞[n + 1] q = pencilConst q α j - α j • pencilSlope q α j := by
  rw [← conv_rootPoly_update, Function.update_eq_self]

/-- Paper eq. (65): the slope of the pencil is a convolution one degree down,
`bⱼ = pⱼ ⊞[n] (q'/(n+1))`. -/
theorem pencilSlope_eq_conv_normDeriv :
    pencilSlope q α j = rootPoly (α ∘ j.succAbove) ⊞[n] normDeriv (n + 1) q :=
  conv_succ (natDegree_rootPoly _).le q

variable {q}

/-- `bⱼ` is monic. -/
theorem monic_pencilSlope (hq : q.Monic) (hqn : q.natDegree = n + 1) :
    (pencilSlope q α j).Monic := by
  rw [pencilSlope_eq_conv_normDeriv]
  exact conv_monic (rootPoly_monic _) (monic_normDeriv hq hqn) (natDegree_rootPoly _)
    (natDegree_normDeriv hq hqn)

/-- `bⱼ` has degree `n`, one less than the degree of the convolution. -/
theorem natDegree_pencilSlope (hq : q.Monic) (hqn : q.natDegree = n + 1) :
    (pencilSlope q α j).natDegree = n := by
  rw [pencilSlope_eq_conv_normDeriv]
  exact natDegree_conv (by rw [coeff_rootPoly_self]; exact one_ne_zero)
    (by rw [coeff_normDeriv_self hq hqn]; exact one_ne_zero)

/-- `aⱼ` is monic. -/
theorem monic_pencilConst (hq : q.Monic) (hqn : q.natDegree = n + 1) :
    (pencilConst q α j).Monic :=
  conv_monic (monic_X_mul_rootPoly _) hq (natDegree_X_mul_rootPoly _) hqn

/-- `aⱼ` has degree `n + 1`. -/
theorem natDegree_pencilConst (hq : q.Monic) (hqn : q.natDegree = n + 1) :
    (pencilConst q α j).natDegree = n + 1 := by
  have hX : (X * rootPoly (α ∘ j.succAbove)).coeff (n + 1) = 1 := by
    have h := (monic_X_mul_rootPoly (α ∘ j.succAbove)).coeff_natDegree
    rwa [natDegree_X_mul_rootPoly] at h
  exact natDegree_conv (by rw [hX]; exact one_ne_zero)
    (by rw [← hqn, hq.coeff_natDegree]; exact one_ne_zero)

/-! ### Simplicity, over `ℝ` -/

section Real

variable {α : Fin (n + 1) → ℝ} {q : ℝ[X]} (j : Fin (n + 1))

/-- The multiplicities of a monic polynomial that is not a point mass are at most one less than
its degree. -/
theorem rootMultiplicity_le_of_ne_pow (hq : q.Monic) (hqn : q.natDegree = n + 1)
    (hpm : ∀ b : ℝ, q ≠ (X - C b) ^ (n + 1)) (b : ℝ) : q.rootMultiplicity b ≤ n := by
  by_contra h
  exact hpm b (hqn ▸ eq_pow_X_sub_C_of_natDegree_le_rootMultiplicity hq (by lia))

/-- Paper eq. (65) plus Rolle: `q'/(n+1)` is monic real-rooted of degree `n`. -/
theorem realRooted_normDeriv (hq : RealRooted q) : RealRooted (normDeriv (n + 1) q) := by
  rw [normDeriv, smul_eq_C_mul]
  exact hq.derivative.C_mul _

/-- The slope `bⱼ = pⱼ ⊞[n] (q'/(n+1))` is simple-rooted: `pⱼ` is simple because the
coordinates of `α` are pairwise distinct, `q'/(n+1)` is real-rooted by Rolle, and Fujie's
theorem does the rest. -/
theorem simpleRooted_pencilSlope (hα : Function.Injective α) (hq : RealRooted q) (hqm : q.Monic)
    (hqn : q.natDegree = n + 1) : SimpleRooted (pencilSlope q α j) := by
  rw [pencilSlope_eq_conv_normDeriv]
  exact SimpleRooted.conv_of_left
    ((simpleRooted_rootPoly_iff _).2 (hα.comp Fin.succAbove_right_injective))
    (realRooted_normDeriv hq) (natDegree_rootPoly _) (natDegree_normDeriv hqm hqn)

/-- Every member of the one-root pencil is simple-rooted, provided `α` is simple and `q` is not
a point mass: `f_t` has multiplicities at most `2` and `q` at most `n`, whereas Fujie's atom
theorem makes a repeated output root cost at least `n + 3`. -/
theorem simpleRooted_conv_rootPoly_update (hα : Function.Injective α) (hq : RealRooted q)
    (hqm : q.Monic) (hqn : q.natDegree = n + 1) (hpm : ∀ b : ℝ, q ≠ (X - C b) ^ (n + 1))
    (t : ℝ) : SimpleRooted (rootPoly (Function.update α j t) ⊞[n + 1] q) := by
  refine simpleRooted_of_rootMultiplicity_le_one
    ((realRooted_rootPoly (Function.update α j t)).conv hq (natDegree_rootPoly _) hqn)
    fun c ↦ ?_
  by_contra hc
  obtain ⟨a, b, -, -, -, hab⟩ := exists_atom_of_two_le_rootMultiplicity_conv
    (realRooted_rootPoly (Function.update α j t)) hq (natDegree_rootPoly _) hqn (c := c)
    (by lia)
  -- `f_t = (X - t) pⱼ` has multiplicities at most two, the roots of `pⱼ` being distinct
  have hfa : (rootPoly (Function.update α j t)).rootMultiplicity a ≤ 2 := by
    have hp : SimpleRooted (rootPoly (α ∘ j.succAbove)) :=
      (simpleRooted_rootPoly_iff _).2 (hα.comp Fin.succAbove_right_injective)
    have h0 : (X - C t) * rootPoly (α ∘ j.succAbove) ≠ 0 :=
      ((monic_X_sub_C t).mul (rootPoly_monic _)).ne_zero
    have h1 : (X - C t).rootMultiplicity a ≤ 1 := by
      simpa [natDegree_X_sub_C] using rootMultiplicity_le_natDegree (X_sub_C_ne_zero t) a
    have h2 : (rootPoly (α ∘ j.succAbove)).rootMultiplicity a ≤ 1 := hp.rootMultiplicity_le_one a
    rw [rootPoly_update, rootMultiplicity_mul h0]
    lia
  have hqb : q.rootMultiplicity b ≤ n := rootMultiplicity_le_of_ne_pow hqm hqn hpm b
  lia

/-- Paper Theorem 5.1, the sign that makes every entry of the one-sided Jacobian positive: the
Wronskian `bⱼ aⱼ' - bⱼ' aⱼ` of the one-root pencil is strictly positive on `ℝ`. It is monic of
degree `2n` and, every member of the pencil having simple roots, it has no real root at all. -/
theorem eval_wronskian_pencil_pos (hα : Function.Injective α) (hq : RealRooted q)
    (hqm : q.Monic) (hqn : q.natDegree = n + 1) (hpm : ∀ b : ℝ, q ≠ (X - C b) ^ (n + 1))
    (x : ℝ) : 0 < (Polynomial.wronskian (pencilSlope q α j) (pencilConst q α j)).eval x := by
  refine Polynomial.eval_wronskian_pos (m := n)
    ⟨natDegree_pencilConst α j hqm hqn, monic_pencilConst α j hqm hqn⟩
    ⟨natDegree_pencilSlope α j hqm hqn, monic_pencilSlope α j hqm hqn⟩
    (simpleRooted_pencilSlope j hα hq hqm hqn).nodup (fun t ↦ ?_) x
  rw [← smul_eq_C_mul, ← conv_rootPoly_update]
  exact (simpleRooted_conv_rootPoly_update j hα hq hqm hqn hpm t).nodup

end Real

end FiniteFree
