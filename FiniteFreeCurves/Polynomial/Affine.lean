module

public import FiniteFreeCurves.Polynomial.RootVector
public import Mathlib.RingTheory.Polynomial.ScaleRoots

import Mathlib.Tactic.Ring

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

All three lemmas are stated over an arbitrary commutative ring, as `rootPoly` itself is
(`Polynomial/RootVector.lean`): `taylor_rootPoly` needs nothing more, and the two `scaleRoots`
lemmas need only `NoZeroDivisors`, which is what `Polynomial.mul_scaleRoots_of_noZeroDivisors`
asks for. This is what lets the dilation covariance of `⊞[n]` be stated over the same field `K`
as the convolution itself (`rootPoly_smul_conv`, `Convolution/Covariance.lean`), and it is why
this file does not mention `ℝ` at all: what the same two operations do to the mean and the
variance of a root vector is `balance_smul`, `balance_add_const`, `variance_smul` and
`variance_add_const` in `Polynomial/Statistics.lean`, where `variance` is defined.
-/

open Polynomial Finset

namespace FiniteFree

variable {n : ℕ}

/-! ### Translation and dilation of `P_α` -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Translating `P_α`: `taylor r` moves every root down by `r`. The paper's translation of
`P_α` by `a`, giving `P_{α + a 1}`, is `taylor (-a)`. -/
theorem taylor_rootPoly (r : R) (α : Fin n → R) :
    taylor r (rootPoly α) = rootPoly (α · - r) := by
  simp only [taylor_apply, rootPoly, Polynomial.prod_comp, sub_comp, X_comp, C_comp, C_sub]
  exact prod_congr rfl fun _ _ ↦ by ring

variable [NoZeroDivisors R]

/-- `scaleRoots` of a product of monic linear factors, the shape `P_α` has. -/
theorem scaleRoots_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → R) (c : R) :
    (∏ i ∈ s, (X - C (f i))).scaleRoots c = ∏ i ∈ s, (X - C (f i * c)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [prod_insert ha, mul_scaleRoots_of_noZeroDivisors, X_sub_C_scaleRoots, ih]

/-- Dilating `P_α` scales its roots by `c`. No hypothesis on `c`: at `c = 0` both sides are
`Xⁿ`, because `rootPoly 0 = Xⁿ` and `scaleRoots` sends a monic polynomial of degree `n` to
`Xⁿ`. -/
theorem scaleRoots_rootPoly (c : R) (α : Fin n → R) :
    (rootPoly α).scaleRoots c = rootPoly (c • α) := by
  simpa [rootPoly, mul_comm] using scaleRoots_prod_X_sub_C univ α c

end CommRing

end FiniteFree
