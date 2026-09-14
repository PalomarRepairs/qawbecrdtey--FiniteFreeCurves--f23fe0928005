module

public import FiniteFreeCurves.Polynomial.RootVector
public import FiniteFreeCurves.Polynomial.Statistics
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section

/-!
# Affine changes of the roots

Two operations on polynomials correspond to the two operations on root vectors that the split
locus is made of (book, §2.3.1). *Translation* by `a` sends `P_α` to `P_{α + a 1}`, that is
`p(x) ↦ p(x - a)`. *Dilation* by `c` is the paper's `c ∗ p = cⁿ p(x / c)`, so that
`c ∗ P_α = P_{c α}`; the factor `cⁿ` keeps the polynomial monic.

Both operations are already in Mathlib and this file uses them rather than redefining them:

* translation is `Polynomial.taylor r`, an `ℝ[X] →ₗ[ℝ] ℝ[X]` with `taylor r p = p(X + r)`, so
  the paper's translation by `a` is `taylor (-a)`. It comes with `natDegree_taylor`,
  `leadingCoeff_taylor`, `taylor_taylor`, `taylor_mul` and `taylor_zero`;
* dilation is `Polynomial.scaleRoots p c`, whose `i`-th coefficient is
  `p.coeff i * c ^ (p.natDegree - i)` — exactly `cⁿ p(x / c)` when `c ≠ 0`, and the right thing
  at `c = 0`, where it is `p.leadingCoeff • Xⁿ`. It comes with `natDegree_scaleRoots`,
  `monic_scaleRoots_iff`, `scaleRoots_mul` (composition), `scaleRoots_one` and
  `roots_scaleRoots`.

Because `scaleRoots` reads the degree off `p.natDegree` and treats `c = 0` correctly, the
dilation lemmas below need no hypothesis on `c` at all.
-/

open Polynomial Finset
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ}

/-! ### Translation and dilation of `P_α` -/

/-- Translating `P_α`: `taylor r` moves every root down by `r`. The paper's translation of
`P_α` by `a`, giving `P_{α + a 1}`, is `taylor (-a)`. -/
theorem taylor_rootPoly (r : ℝ) (α : Fin n → ℝ) :
    taylor r (rootPoly α) = rootPoly (α · - r) := by
  simp only [taylor_apply, rootPoly, Polynomial.prod_comp, sub_comp, X_comp, C_comp, C_sub]
  exact prod_congr rfl fun _ _ ↦ by ring

/-- `scaleRoots` of a product of monic linear factors, the shape `P_α` has. -/
theorem scaleRoots_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∏ i ∈ s, (X - C (f i))).scaleRoots c = ∏ i ∈ s, (X - C (f i * c)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, mul_scaleRoots_of_noZeroDivisors, X_sub_C_scaleRoots, ih]

/-- Dilating `P_α` scales its roots by `c`. No hypothesis on `c`: at `c = 0` both sides are
`Xⁿ`, because `rootPoly 0 = Xⁿ` and `scaleRoots` sends a monic polynomial of degree `n` to
`Xⁿ`. -/
theorem scaleRoots_rootPoly (c : ℝ) (α : Fin n → ℝ) :
    (rootPoly α).scaleRoots c = rootPoly (c • α) := by
  simpa [rootPoly, mul_comm] using scaleRoots_prod_X_sub_C univ α c

/-! ### The effect on the mean and the variance -/

/-- Centering commutes with scaling: `(c ρ)° = c ρ°`. -/
theorem balance_smul (c : ℝ) (ρ : Fin n → ℝ) :
    Fintype.balance (c • ρ) = c • Fintype.balance ρ := by
  funext i
  simp only [Fintype.balance_apply, Pi.smul_apply, smul_eq_mul, ← mul_expect]
  ring

/-- Centering kills a constant: `(ρ + a 1)° = ρ°`. No hypothesis on `n`: for `n = 0` the two
sides are functions out of an empty type. -/
theorem balance_add_const (a : ℝ) (ρ : Fin n → ℝ) :
    Fintype.balance (ρ · + a) = Fintype.balance ρ := by
  funext i
  have : Nonempty (Fin n) := ⟨i⟩
  simp only [Fintype.balance_apply, expect_add_distrib, expect_const univ_nonempty]
  ring

/-- The variance of a scaled root vector. -/
theorem variance_smul (c : ℝ) (ρ : Fin n → ℝ) : variance (c • ρ) = c ^ 2 * variance ρ := by
  simp only [variance, balance_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_expect]

/-- The variance is invariant under translation. -/
theorem variance_add_const (a : ℝ) (ρ : Fin n → ℝ) :
    variance (ρ · + a) = variance ρ := by
  rw [variance, variance, balance_add_const]

end FiniteFree
