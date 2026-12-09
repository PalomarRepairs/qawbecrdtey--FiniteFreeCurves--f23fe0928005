module

public import Mathlib.RingTheory.Polynomial.ScaleRoots

import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# `scaleRoots` as a composition

Destined for `Mathlib/RingTheory/Polynomial/ScaleRoots.lean`, which already has everything the
proof uses except `Polynomial.comp_C_mul_X_coeff` (`Mathlib/Algebra/Polynomial/Eval/Degree.lean`,
which it imports).

Over a field, and for a nonzero scale factor `c`, `p.scaleRoots c` is `cⁿ · p(X / c)` with
`n = natDegree p`: the coefficient of `Xⁱ` on both sides is `p.coeff i · cⁿ⁻ⁱ`. This is the
formula by which the paper *defines* the dilation of a monic polynomial; Mathlib's `scaleRoots`
is defined coefficientwise instead, which is what makes it well behaved at `c = 0` too.

Used in `FiniteFreeCurves/Score/Hermite.lean` to identify the heat polynomial `H_{n,c²}` with
the dilation of `H_{n,1}` by `c` (paper eq. (5)).
-/

namespace Polynomial

variable {K : Type*} [Field K]

/-- For `c ≠ 0`, `p.scaleRoots c = cⁿ · p(X / c)` with `n = natDegree p`. -/
theorem scaleRoots_eq_smul_comp (p : K[X]) {c : K} (hc : c ≠ 0) :
    p.scaleRoots c = c ^ p.natDegree • p.comp (C c⁻¹ * X) := by
  ext i
  rw [coeff_scaleRoots, AddMonoidAlgebra.coeff_smul_apply, comp_C_mul_X_coeff, smul_eq_mul]
  rcases le_or_gt i p.natDegree with hi | hi
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    rw [hd, Nat.add_sub_cancel_left, pow_add, inv_pow]
    field_simp
  · rw [coeff_eq_zero_of_natDegree_lt hi]
    simp

end Polynomial
