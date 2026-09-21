module

public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# The powers of `finRotate`

Destined for `Mathlib/GroupTheory/Perm/Fin.lean`, the home of `sign_finRotate` and
`cycleType_finRotate`; it is the lowest Mathlib file that has both `finRotate` and the group
structure on `Equiv.Perm`, so the merge would cost no new import. (`finRotate` itself lives in
`Mathlib/Logic/Equiv/Fin/Rotate.lean`, which has no `Monoid (Equiv.Perm α)` instance and so
cannot state a power.)

`finRotate m` adds one, so its `k`-th power adds `k`. Mathlib has the iterate form for an
exponent in `Fin n` (`finCycle_eq_finRotate_iterate`) but nothing for the group power with a
natural exponent, which is the form `orderOf_pow` produces. The name follows `coe_finRotate`,
the same statement for `k = 1`.
-/

/-- The `k`-th power of `finRotate m` is the rotation by `k`. -/
theorem coe_finRotate_pow {m : ℕ} (k : ℕ) (i : Fin m) :
    (((finRotate m ^ k) i : Fin m) : ℕ) = ((i : ℕ) + k) % m := by
  induction k generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ q ih =>
    have : NeZero m := i.neZero
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, Fin.val_one', ih,
      Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1
