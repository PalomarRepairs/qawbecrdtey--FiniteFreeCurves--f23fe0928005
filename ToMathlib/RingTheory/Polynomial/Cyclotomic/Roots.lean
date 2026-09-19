module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

/-!
# Primitive roots of unity in an algebraically closed field

Destined for `Mathlib/RingTheory/Polynomial/Cyclotomic/Roots.lean`, next to
`Polynomial.isRoot_cyclotomic_iff`, from which it is two lines. The merge costs no import:
`Mathlib/FieldTheory/IsAlgClosed/Basic.lean` is already a transitive import of that file
(through `RingTheory/Polynomial/Cyclotomic/Basic.lean`), and it does not import the cyclotomic
files, so there is no cycle either.

Mathlib knows that an `n`-th root of unity of order `n` exists in a cyclotomic extension
(`IsCyclotomicExtension.exists_prim_root`) but not in an algebraically closed field, where it is
the same two-line argument: the `n`-th cyclotomic polynomial has positive degree, hence a root,
and its roots are exactly the primitive `n`-th roots of unity.
-/

open Polynomial

namespace IsAlgClosed

variable (K : Type*) [Field K] [IsAlgClosed K] (n : ℕ) [NeZero (n : K)]

/-- An algebraically closed field in which `n` is invertible has a primitive `n`-th root of
unity. -/
theorem exists_isPrimitiveRoot : ∃ ζ : K, IsPrimitiveRoot ζ n := by
  have hn : n ≠ 0 := fun h ↦ NeZero.ne (n : K) (by simp [h])
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic n K)
    (by simpa using (degree_cyclotomic_pos n K (Nat.pos_of_ne_zero hn)).ne')
  exact ⟨ζ, isRoot_cyclotomic_iff.1 hζ⟩

/-- An algebraically closed field in which `n` is invertible has a primitive `n`-th root of unity
in its group of units. -/
theorem exists_units_isPrimitiveRoot : ∃ u : Kˣ, IsPrimitiveRoot u n := by
  have hn : n ≠ 0 := fun h ↦ NeZero.ne (n : K) (by simp [h])
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot K n
  exact ⟨(hζ.isUnit hn).unit, by rwa [← IsPrimitiveRoot.coe_units_iff, IsUnit.unit_spec]⟩

end IsAlgClosed
