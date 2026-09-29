module

public import Mathlib.Algebra.DualNumber

@[expose] public section

/-!
# Scalar towers of the dual numbers

Destined for `Mathlib/Algebra/DualNumber.lean`, next to `DualNumber.commute_eps_left`; the merge
costs no import.

* `DualNumber.instIsScalarTower`, `DualNumber.instSMulCommClass`: `k[ε]` acting on itself is
  compatible with the coordinatewise action of `k`. Instance search does not find these from
  `IsScalarTower.right` and `Algebra.to_smulCommClass`, because the `k`-action on `k[ε]` it finds
  is the coordinatewise one of `TrivSqZeroExt`, which is not reducibly the action packaged in the
  algebra structure (they agree only after unfolding). For the same reason the first-order flow of
  a derivation is developed for a general algebra with a square-zero element (`Derivation.flow`,
  in `Mathlib/RingTheory/Derivation/Flow.lean`) and specialised to `k[ε]` only at the end.
* `DualNumber.eps_mul_inl`: `ε · inl c = inr c`.
-/

open scoped DualNumber

namespace DualNumber

variable (k : Type*) [CommSemiring k]

/-- The action of `k[ε]` on itself is compatible with the coordinatewise action of `k`. Instance
search does not find this from `IsScalarTower.right`, because the `k`-action on `k[ε]` it finds
is the coordinatewise one and not the one packaged in the algebra structure (they agree only after
unfolding); the same holds for `SMulCommClass`. -/
instance instIsScalarTower : IsScalarTower k k[ε] k[ε] := @IsScalarTower.right k k[ε] _ _ _

instance instSMulCommClass : SMulCommClass k k[ε] k[ε] := @Algebra.to_smulCommClass k k[ε] _ _ _

theorem eps_mul_inl (c : k) : (ε : k[ε]) * TrivSqZeroExt.inl c = TrivSqZeroExt.inr c := by
  rw [(DualNumber.commute_eps_left _).eq, DualNumber.eps, TrivSqZeroExt.inl_mul_inr, smul_eq_mul,
    mul_one]

end DualNumber
