module

public import Mathlib.RingTheory.Algebraic.Basic

@[expose] public section

/-!
# Transcendence of an inverse

Destined for `Mathlib/RingTheory/Algebraic/Basic.lean`, next to `IsAlgebraic.inv_iff`, of which
it is the negation. The merge costs nothing. Mathlib states the algebraicity of an inverse and
aliases one direction as `IsAlgebraic.inv`; the transcendence form is what one needs to pass
from a chart of a curve to the chart at infinity.
-/

/-- An element of a field is transcendental over a subring exactly when its inverse is. -/
theorem Transcendental.inv_iff {R K : Type*} [CommRing R] [Field K] [Algebra R K] {x : K} :
    Transcendental R x⁻¹ ↔ Transcendental R x :=
  not_congr IsAlgebraic.inv_iff

alias ⟨_, Transcendental.inv⟩ := Transcendental.inv_iff
