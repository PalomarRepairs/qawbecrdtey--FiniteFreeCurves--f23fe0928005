module

public import Mathlib.RingTheory.KrullDimension.Zero

@[expose] public section

/-!
# Domains of dimension one

Destined for `Mathlib/RingTheory/KrullDimension/Zero.lean`, next to
`Ring.KrullDimLE.isField_of_isDomain`; the merge costs nothing.

* `Ring.KrullDimLE.ringKrullDim_eq_one`: a domain of dimension at most one that is not a field has
  dimension exactly one. Mathlib's `IsPrincipalIdealRing.ringKrullDim_eq_one`
  (`Mathlib/RingTheory/KrullDimension/PID.lean`) is the case of a principal ideal domain and has
  the same proof; the general form covers Dedekind domains, through the instance
  `Ring.KrullDimLE 1` Mathlib derives from `Ring.DimensionLEOne`.
-/

/-- **A domain of dimension at most one that is not a field has dimension one.** -/
theorem Ring.KrullDimLE.ringKrullDim_eq_one {R : Type*} [CommRing R] [IsDomain R]
    [Ring.KrullDimLE 1 R] (h : ¬ IsField R) : ringKrullDim R = 1 := by
  refine eq_of_le_of_not_lt ?_ fun h' ↦ h ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · have h'' : ringKrullDim R ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact Ring.KrullDimLE.isField_of_isDomain
