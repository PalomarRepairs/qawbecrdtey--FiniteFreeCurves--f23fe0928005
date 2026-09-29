module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import ToMathlib.FieldTheory.SeparableDegree
public import ToMathlib.NumberTheory.FunctionField

@[expose] public section

/-!
# Algebraic function fields of one variable

Destined for a new file `Mathlib/NumberTheory/FunctionField/Defs.lean`, a sibling of
`Mathlib/NumberTheory/FunctionField/Chart.lean` (neither imports the other; `Place.lean` imports
both). Being a new file it costs no import of an existing one; it needs
`Mathlib/NumberTheory/FunctionField.lean` for `FiniteDimensional.adjoin_of_transcendental`.

`Algebra.IsFunctionField k F` says that `F` is an algebraic function field of one variable over
`k` with a *separating element*: some transcendental `t : F` has `F` finite and separable over
`k(t)`. Over a perfect `k` — in particular in characteristic zero, where
`Algebra.IsSeparable ↥k⟮t⟯ F` is found by instance search — the separability is automatic, but
Mathlib has neither F. K. Schmidt's theorem nor Krull–Akizuki, and every theorem about the
places of `F/k` goes through a chart that is Dedekind because the extension is separable.

This is not Mathlib's `FunctionField`, which is an abbreviation for `FiniteDimensional F⟮X⟯ K`
and so presupposes a chosen `Algebra F⟮X⟯ K`: the choice of the rational subfield is data that
every statement about `F/k` would then have to carry. Here the transcendental element is
existentially quantified, so `Algebra.IsFunctionField` is a property of the `k`-algebra `F`
alone, and `Algebra.IsFunctionField.of_transcendental` builds it from any one choice. The base
case `Algebra.IsFunctionField k (RatFunc k)` is an instance, and so is
`Algebra.IsFunctionField.bot`: `F` is a function field over the copy `⊥` of `k` inside it, which
is how a statement proved for `k` and `F` in one universe reaches a base field of another.
-/

open IntermediateField

namespace Algebra

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- `F` is an algebraic function field of one variable over `k`, with a separating element:
there is a transcendental `t : F` such that `F` is a finite separable extension of `k(t)`. -/
class IsFunctionField : Prop where
  /-- Some transcendental element of `F` is a separating element. -/
  exists_separatingElement : ∃ t : F, Transcendental k t ∧ FiniteDimensional ↥k⟮t⟯ F ∧
    Algebra.IsSeparable ↥k⟮t⟯ F

variable {k F}

/-- A transcendental element over which `F` is finite and separable exhibits `F` as a function
field of one variable. In characteristic zero the separability is found by instance search. -/
theorem IsFunctionField.of_transcendental (t : F) (ht : Transcendental k t)
    [FiniteDimensional ↥k⟮t⟯ F] [Algebra.IsSeparable ↥k⟮t⟯ F] : IsFunctionField k F :=
  ⟨t, ht, ‹_›, ‹_›⟩

/-- Over a function field of one variable, *every* transcendental element is a generator of a
subfield of finite index: the separating element of the class is one choice among many. -/
theorem IsFunctionField.finiteDimensional_adjoin [IsFunctionField k F] {y : F}
    (hy : Transcendental k y) : FiniteDimensional ↥k⟮y⟯ F := by
  obtain ⟨t, ht, hfin, -⟩ := IsFunctionField.exists_separatingElement (k := k) (F := F)
  have := hfin
  exact FiniteDimensional.adjoin_of_transcendental ht hy

/-- In characteristic zero every transcendental element is a separating element. Outside
characteristic zero this needs F. K. Schmidt's theorem, which Mathlib does not have. -/
theorem IsFunctionField.isSeparable_adjoin [CharZero k] [IsFunctionField k F] {y : F}
    (hy : Transcendental k y) : Algebra.IsSeparable ↥k⟮y⟯ F :=
  have := IsFunctionField.finiteDimensional_adjoin hy
  inferInstance

/-- The rational function field in one variable is a function field of one variable: the base
case, and the model of which every other one is a finite extension. -/
instance : IsFunctionField k (RatFunc k) := by
  have hfin : FiniteDimensional (↥k⟮(RatFunc.X : RatFunc k)⟯) (RatFunc k) := by
    rw [RatFunc.adjoin_X]
    exact Module.Finite.top_left _ _
  have hsep : Algebra.IsSeparable (↥k⟮(RatFunc.X : RatFunc k)⟯) (RatFunc k) := by
    rw [RatFunc.adjoin_X]
    infer_instance
  exact IsFunctionField.of_transcendental RatFunc.X RatFunc.transcendental_X

/-- A function field of one variable over `k` is one over the copy `⊥` of `k` inside it: the
separating element stays transcendental (`Transcendental.ringHom_of_comp_eq`, the map `k → ⊥`
being onto), and `⊥⟮t⟯` is `k⟮t⟯` (`IntermediateField.restrictScalars_adjoin_eq_sup`). -/
instance IsFunctionField.bot [IsFunctionField k F] :
    IsFunctionField ↥(⊥ : IntermediateField k F) F := by
  obtain ⟨t, ht, hfin, hsep⟩ := IsFunctionField.exists_separatingElement (k := k) (F := F)
  have hsurj : Function.Surjective (algebraMap k ↥(⊥ : IntermediateField k F)) := fun x ↦
    ⟨IntermediateField.botEquiv k F x, by
      rw [← IntermediateField.botEquiv_symm, AlgEquiv.symm_apply_apply]⟩
  have ht' : Transcendental ↥(⊥ : IntermediateField k F) t :=
    ht.ringHom_of_comp_eq (algebraMap k ↥(⊥ : IntermediateField k F)) (RingHom.id F) hsurj
      (RingHom.id F).injective
      ((IsScalarTower.algebraMap_eq k _ F).symm.trans (RingHom.id_comp _).symm)
  have heq : (⊥ : IntermediateField k F)⟮t⟯.restrictScalars k = k⟮t⟯ := by
    rw [restrictScalars_adjoin_eq_sup, bot_sup_eq]
  rw [← heq] at hfin hsep
  exact ⟨t, ht', hfin, hsep⟩

end Algebra
