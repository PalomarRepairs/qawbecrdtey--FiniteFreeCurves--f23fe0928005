module

public import Mathlib.NumberTheory.FunctionField
public import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate

@[expose] public section

/-!
# A function field of one variable is finite over every non-constant element

Destined for `Mathlib/NumberTheory/FunctionField.lean`, in its `AdjoinTranscendental` section,
just before `FunctionField.finiteDimensional_of_adjoin_transcendental`, which becomes the case
`x = X` of it. The merge costs nothing: the proof is Mathlib's own, with the rational function
field replaced by an arbitrary transcendental element, and everything it uses is already in that
section. (The one lemma from outside, `IsAlgebraic.adjoin_singleton`, comes from
`Mathlib/RingTheory/Adjoin/Polynomial/Bivariate.lean`, which that file imports privately; this
mirror imports it publicly only because a private import does not reach a downstream file.)

Mathlib's `FunctionField.finiteDimensional_of_adjoin_transcendental` says that in a function
field `K` over `F` — which for Mathlib presupposes a chosen `Algebra F⟮X⟯ K` — every
transcendental `y` has `FiniteDimensional F⟮y⟯ K`. The chosen rational subfield plays no part in
the statement, and none in the proof either: what is used is that `K` is finite over `F⟮x⟯` for
*some* transcendental `x`.
-/

open IntermediateField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- If `F` is finite over `k⟮x⟯` for one transcendental `x`, it is finite over `k⟮y⟯` for every
transcendental `y`: a function field of one variable is finite over every non-constant element.

This is `FunctionField.finiteDimensional_of_adjoin_transcendental` with the rational function
field replaced by an arbitrary transcendental element. -/
theorem FiniteDimensional.adjoin_of_transcendental {x y : F} (hx : Transcendental k x)
    (hy : Transcendental k y) [FiniteDimensional ↥k⟮x⟯ F] : FiniteDimensional ↥k⟮y⟯ F :=
  let Fyx := restrictScalars k k⟮y⟯⟮x⟯
  let Fxy := restrictScalars k k⟮x⟯⟮y⟯
  -- Recalling the instances, as Mathlib's proof does, to speed up the search.
  let _ : Algebra ↥k⟮y⟯ Fyx := k⟮y⟯⟮x⟯.algebra
  let _ : Module ↥k⟮y⟯ Fyx := Algebra.toModule
  let _ : SMul ↥k⟮y⟯ Fyx := Algebra.toSMul
  let _ : Algebra ↥k⟮x⟯ Fxy := k⟮x⟯⟮y⟯.algebra
  let _ : Module ↥k⟮x⟯ Fxy := Algebra.toModule
  let _ : SMul ↥k⟮x⟯ Fxy := Algebra.toSMul
  -- `y` is algebraic over `k⟮x⟯`, so `x` is algebraic over `k⟮y⟯`.
  have hyx : IsAlgebraic ↥k⟮y⟯ x :=
    isAlgebraic_adjoin_iff.mpr (by
      simpa using IsAlgebraic.adjoin_singleton (A := F) (B := F) hx hy
        (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic (R := ↥k⟮x⟯) y)))
  have : FiniteDimensional ↥k⟮y⟯ Fyx :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp hyx)
  have : FiniteDimensional Fyx F := by
    change FiniteDimensional ↥(restrictScalars k k⟮y⟯⟮x⟯) F
    rw [adjoin_simple_comm]
    have : IsScalarTower ↥k⟮x⟯ Fxy F := isScalarTower_mid' k⟮x⟯⟮y⟯
    exact .right ↥k⟮x⟯ Fxy F
  have : IsScalarTower ↥k⟮y⟯ Fyx F := isScalarTower_mid' k⟮y⟯⟮x⟯
  .trans ↥k⟮y⟯ Fyx F
