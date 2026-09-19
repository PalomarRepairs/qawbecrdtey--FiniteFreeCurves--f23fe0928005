module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

open scoped PowerSeries

/-!
# Power series over a field are complete for the maximal-adic topology

Destined for `Mathlib/RingTheory/AdicCompletion/Completeness.lean`, next to the instance
`IsAdicComplete (Ideal.span {X}) (PowerSeries R)`, of which this is the restatement for the
maximal ideal of `k⟦X⟧`. The merge costs no import: `PowerSeries.maximalIdeal_eq_span_X` is
already reachable from that file, through `RingTheory/MvPowerSeries/Equiv.lean` and
`RingTheory/PowerSeries/Ideal.lean`.

Without this instance the Weierstrass preparation theorem, which is stated for a ring complete
with respect to `IsLocalRing.maximalIdeal`, does not apply to `k⟦X⟧`.
-/

instance {k : Type*} [Field k] :
    IsAdicComplete (IsLocalRing.maximalIdeal k⟦X⟧) k⟦X⟧ := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance
