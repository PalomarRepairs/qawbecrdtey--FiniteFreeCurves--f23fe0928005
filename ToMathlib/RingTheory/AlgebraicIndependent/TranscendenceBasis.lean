module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

/-!
# A localization has the transcendence degree of the ring it localizes

Destined for `Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean`, just after
`trdeg_add_eq`, of which this is the special case where the upper step is algebraic. The merge
costs nothing: that file already reaches `Mathlib/RingTheory/Localization/FractionRing.lean`
transitively, through `Mathlib/FieldTheory/IntermediateField/Adjoin/Algebra.lean`.

* `Algebra.lift_trdeg_eq_of_isLocalization`, `Algebra.trdeg_eq_of_isLocalization`: inverting
  elements changes no transcendence degree, because a localization is algebraic over the ring it
  localizes (`IsLocalization.isAlgebraic`).
* `Algebra.trdeg_eq_of_isFractionRing`: the case of a fraction field. This is what makes the
  transcendence degree of a domain a *birational* invariant, and hence — with
  `ringKrullDim_eq_trdeg` — the dimension of an affine variety one.
-/

open Cardinal

namespace Algebra

section Lift

variable (R : Type*) {A : Type v} (S : Type w) [CommRing R] [CommRing A] [CommRing S]
  [Nontrivial R] [Nontrivial A] [NoZeroDivisors S] [Algebra R A] [Algebra R S] [Algebra A S]
  [IsScalarTower R A S] [FaithfulSMul R A] [FaithfulSMul A S]

/-- A localization of `A` has the same transcendence degree over `R` as `A` itself. -/
theorem lift_trdeg_eq_of_isLocalization (M : Submonoid A) [IsLocalization M S] :
    lift.{w} (trdeg R A) = lift.{v} (trdeg R S) := by
  have : Algebra.IsAlgebraic A S := _root_.IsLocalization.isAlgebraic (R := A) S M
  have h := lift_trdeg_add_eq R A S
  rwa [trdeg_eq_zero (R := A) (A := S), lift_zero, add_zero] at h

end Lift

section

variable (R : Type*) {A S : Type v} [CommRing R] [CommRing A] [CommRing S]
  [Nontrivial R] [Nontrivial A] [NoZeroDivisors S] [Algebra R A] [Algebra R S] [Algebra A S]
  [IsScalarTower R A S] [FaithfulSMul R A] [FaithfulSMul A S]

/-- A localization of `A` has the same transcendence degree over `R` as `A` itself. -/
theorem trdeg_eq_of_isLocalization (M : Submonoid A) [IsLocalization M S] :
    trdeg R A = trdeg R S := by
  simpa using lift_trdeg_eq_of_isLocalization R S M

/-- A fraction field of `A` has the same transcendence degree over `R` as `A` itself: the
transcendence degree of a domain is a birational invariant. -/
theorem trdeg_eq_of_isFractionRing [IsFractionRing A S] : trdeg R A = trdeg R S :=
  trdeg_eq_of_isLocalization R (nonZeroDivisors A)

end

end Algebra
