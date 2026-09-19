module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.SumsOfSquares

@[expose] public section

/-!
# Sums of squares under ring maps and division

Mathlib's `IsSumSq` is stable under addition and multiplication. It is preserved by ring
homomorphisms, and in a semifield it is stable under inversion and division as well, because
`x⁻¹ = x * (x⁻¹)²` — an identity that holds at `x = 0` too, so no nonvanishing hypothesis is
needed.

Destined for `Mathlib/Algebra/Ring/SumsOfSquares.lean`. The merge costs no import:
`Mathlib/Algebra/Field/Basic.lean`, which the semifield lemmas need, is already a transitive
import of that file (through `Algebra/Group/Subgroup/Even.lean`), and it does not import the
sums-of-squares file, so there is no cycle either.
-/

/-- The image of a sum of squares under a ring homomorphism is a sum of squares. -/
theorem IsSumSq.map {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S) {x : R}
    (hx : IsSumSq x) : IsSumSq (f x) := by
  induction hx with
  | zero => simp
  | sq_add a _ ih => simpa using (IsSumSq.mul_self (f a)).add ih

variable {F : Type*} [Semifield F] {x y : F}

/-- The inverse of a sum of squares is a sum of squares: `x⁻¹ = x * (x⁻¹)²`. -/
theorem IsSumSq.inv (hx : IsSumSq x) : IsSumSq x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hxx : x⁻¹ = x * (x⁻¹ * x⁻¹) := by
      rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
    exact hxx ▸ hx.mul (IsSumSq.mul_self _)

/-- A quotient of sums of squares is a sum of squares. -/
theorem IsSumSq.div (hx : IsSumSq x) (hy : IsSumSq y) : IsSumSq (x / y) :=
  div_eq_mul_inv x y ▸ hx.mul hy.inv
