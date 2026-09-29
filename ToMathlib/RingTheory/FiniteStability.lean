module

public import Mathlib.RingTheory.FiniteStability

@[expose] public section

/-!
# Tensor products of algebras of finite type

Destined for `Mathlib/RingTheory/FiniteStability.lean`, which has the base change
`Algebra.FiniteType B (B ⊗[R] A)` and `Algebra.FiniteType.trans`; the merge costs no import.

* `Algebra.TensorProduct.finiteType`: the tensor product over `R` of two `R`-algebras of finite
  type is of finite type over `R` — the fibre product of two schemes of finite type over a base is
  of finite type, in the affine case.
-/

open TensorProduct

/-- The tensor product of two algebras of finite type is of finite type. -/
instance Algebra.TensorProduct.finiteType {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FiniteType R A] [Algebra.FiniteType R B] :
    Algebra.FiniteType R (A ⊗[R] B) :=
  Algebra.FiniteType.trans (S := A) inferInstance inferInstance
