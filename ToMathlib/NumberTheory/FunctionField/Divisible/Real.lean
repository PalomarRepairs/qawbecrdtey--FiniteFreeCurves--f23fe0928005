module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import ToMathlib.NumberTheory.FunctionField.Divisible

@[expose] public section

/-!
# The class group of a smooth affine curve over `ℝ` with a square root of `-1` is divisible

Destined for a new file `Mathlib/NumberTheory/FunctionField/Divisible/Real.lean`, above
`Mathlib/NumberTheory/FunctionField/Divisible.lean` and
`Mathlib/Analysis/Complex/Polynomial/Basic.lean` (for `Complex.isAlgClosed`, and through it
`Mathlib/LinearAlgebra/Complex/Module.lean` for `Complex.liftAux`). Being a new file it costs no
import of an existing one; it is a file of its own so that the function-field files do not import
the fundamental theorem of algebra.

* `ClassGroup.exists_pow_eq_of_isSquare_neg_one`: the class group of a Dedekind domain finitely
  generated over `ℝ` in which `-1` is a square is divisible. A square root `i` of `-1` makes the
  ring an algebra over `ℝ[i] ≅ ℂ` (`Complex.liftAux`), generators over `ℝ` generate over `ℂ` as
  well, and `ClassGroup.exists_pow_eq_of_isAlgClosed` applies with `k = ℂ`.

**Why the `ℂ`-structure is built inside the proof.** Declaring `Algebra ℂ R` for a *concrete* `R`
that already carries an `Algebra ℝ R` instance sets off Mathlib's `Algebra.complexToReal`, which
has priority `900` against the `500` of `Subalgebra.algebra'` and so silently replaces the
`ℝ`-structure `R` already had, after which a scalar tower through it such as
`IsScalarTower ℝ ℝ[x] R` stops being found. Here `R` is a variable and its `Algebra ℝ R` is a local
instance, which outranks every global one, so the two structures stay compatible; that is why the
statement is over `ℝ` with `-1` a square, and not over `ℂ` for a ring that happens to be a
`ℂ`-algebra.
-/

/-- **Hanselka's Theorem 4.1 over `ℝ`**: the class group of a Dedekind domain finitely generated
over `ℝ` in which `-1` is a square is divisible. Such a ring contains `ℝ[i] ≅ ℂ`, and generators
over `ℝ` generate over `ℂ` as well, so this is `ClassGroup.exists_pow_eq_of_isAlgClosed` for
`k = ℂ`. -/
theorem ClassGroup.exists_pow_eq_of_isSquare_neg_one {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra ℝ R] [Algebra.FiniteType ℝ R] (hi : IsSquare (-1 : R))
    {n : ℕ} (hn : n ≠ 0) (C : ClassGroup R) :
    ∃ D, D ^ n = C := by
  obtain ⟨i, hi⟩ := hi
  -- the `ℂ`-structure is introduced only here, where `Algebra ℝ R` is a local instance and so
  -- is not displaced by Mathlib's `Algebra.complexToReal`
  let _ : Algebra ℂ R := (Complex.liftAux i hi.symm).toRingHom.toAlgebra
  have : IsScalarTower ℝ ℂ R := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact ((Complex.liftAux i hi.symm).commutes a).symm
  have : Algebra.FiniteType ℂ R := Algebra.FiniteType.of_restrictScalars_finiteType ℝ ℂ R
  exact ClassGroup.exists_pow_eq_of_isAlgClosed ℂ hn C
