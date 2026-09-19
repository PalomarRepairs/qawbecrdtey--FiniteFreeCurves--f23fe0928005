module

public import Mathlib.RingTheory.HahnSeries.Multiplication

@[expose] public section

/-!
# The coefficientwise map of Hahn series, bundled

Destined for `Mathlib/RingTheory/HahnSeries/Multiplication.lean`, next to `HahnSeries.map_mul`
and `HahnSeries.map_one`, of which it is the bundling. No new import is needed.

Mathlib has `HahnSeries.map`, the coefficientwise image of a Hahn series under a map of
coefficients, and proves it multiplicative and unital, but only as separate lemmas; the bundled
ring homomorphism is what `Polynomial.map` and `RingHom.fieldRange` consume.
-/

namespace HahnSeries

variable {Γ R S : Type*} [LinearOrder Γ] [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ]
  [Semiring R] [Semiring S]

/-- The map of Hahn series induced by a ring homomorphism on the coefficients. -/
def mapRingHom (f : R →+* S) : HahnSeries Γ R →+* HahnSeries Γ S where
  toFun x := x.map f
  map_one' := by
    change (1 : HahnSeries Γ R).map f = 1
    exact HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' x y := by
    change (x * y).map f = x.map f * y.map f
    exact HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := by
    change (0 : HahnSeries Γ R).map f = 0
    exact HahnSeries.map_zero f.toMonoidWithZeroHom.toZeroHom
  map_add' x y := by
    change (x + y).map f = x.map f + y.map f
    exact HahnSeries.map_add f.toAddMonoidHom

@[simp]
theorem mapRingHom_apply (f : R →+* S) (x : HahnSeries Γ R) : mapRingHom f x = x.map f := rfl

@[simp]
theorem coeff_mapRingHom (f : R →+* S) (x : HahnSeries Γ R) (g : Γ) :
    (mapRingHom f x).coeff g = f (x.coeff g) := rfl

/-- The coefficientwise map is injective when the map of coefficients is. -/
theorem mapRingHom_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (mapRingHom (Γ := Γ) f) := fun x y h ↦ by
  ext g
  exact hf (congrArg (fun z : HahnSeries Γ S ↦ z.coeff g) h)

end HahnSeries
