module

public import Mathlib.AlgebraicGeometry.Group.Affine

@[expose] public section

/-!
# `Spec` is monoidal on `R`-algebras, for `R` given as a type

Destined for `Mathlib/AlgebraicGeometry/Group/Affine.lean`; the merge costs nothing.

Mathlib's instance `AlgebraicGeometry.braidedAlgSpec : (algSpec R).Braided` is stated for
`R : CommRingCat`, and instance search does **not** find it at `R = CommRingCat.of k`: the
discrimination-tree key of its type contains the coercion `↑R` stuck on a variable, while a query
at `CommRingCat.of k` reduces `↑(CommRingCat.of k)` to `k`, so the lookup returns no candidate at
all (`set_option trace.Meta.synthInstance true` reports "no instances"). Every scheme over a field
in this library lives over `Spec (CommRingCat.of k)`, so the same instance is restated there.
-/

namespace AlgebraicGeometry

universe u

/-- `Spec` is a braided monoidal functor from `R`-algebras to `R`-schemes, at `CommRingCat.of R`.
This is Mathlib's `AlgebraicGeometry.braidedAlgSpec`, restated so that instance search finds it. -/
noncomputable instance braidedAlgSpecOf (R : Type u) [CommRing R] :
    (algSpec (CommRingCat.of R)).Braided :=
  braidedAlgSpec

end AlgebraicGeometry
