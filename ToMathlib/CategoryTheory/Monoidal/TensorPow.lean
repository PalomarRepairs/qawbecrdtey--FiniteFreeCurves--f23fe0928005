module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Tensor powers of an object of a monoidal category

Destined for a new file `Mathlib/CategoryTheory/Monoidal/TensorPow.lean`, above
`Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean`. Being a new file it costs no import of an
existing one. Mathlib has the binary tensor product and nothing iterated.

* `CategoryTheory.MonoidalCategory.tensorPow X n`: the `n`-th tensor power `X^{⊗n}`, bracketed to
  the left: `X^{⊗0} = 𝟙_ C` and `X^{⊗(n+1)} = X^{⊗n} ⊗ X`. In `Over S` for a category with
  pullbacks it is the `n`-th fibre power over `S`.
* `CategoryTheory.MonoidalCategory.tensorPowMap f n`: the `n`-th tensor power of a morphism.
* `CategoryTheory.Functor.Monoidal.tensorPowIso`: a monoidal functor preserves tensor powers.

In a Cartesian monoidal category the tensor power is the `n`-fold product:
* `CategoryTheory.CartesianMonoidalCategory.tensorPowProj X n i`: the `i`-th projection;
* `tensorPowLift` and `tensorPowHomEquiv`: **maps into `X^{⊗n}` are `n`-tuples of maps into `X`**;
* `tensorPowMap_tensorPowProj` and `tensorPowLift_comp_tensorPowMap`: the power of a morphism is
  that morphism on each coordinate;
* `Functor.Monoidal.tensorPowIso_hom_map_tensorPowProj`: a monoidal functor between Cartesian
  monoidal categories preserves the projections, through `tensorPowIso`.
-/

namespace CategoryTheory

open MonoidalCategory

section Monoidal

variable {C : Type*} [Category C] [MonoidalCategory C]

namespace MonoidalCategory

/-- The `n`-th tensor power of an object, bracketed to the left: `X^{⊗0} = 𝟙_ C` and
`X^{⊗(n+1)} = X^{⊗n} ⊗ X`. Reducible, so that `simp` sees `X^{⊗(n+1)}` as a tensor product and
the lemmas about `fst`, `snd` and `lift` apply to it. -/
@[reducible]
def tensorPow (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => tensorPow X n ⊗ X

theorem tensorPow_zero (X : C) : tensorPow X 0 = 𝟙_ C := rfl

theorem tensorPow_succ (X : C) (n : ℕ) : tensorPow X (n + 1) = tensorPow X n ⊗ X := rfl

/-- The `n`-th tensor power of a morphism. -/
def tensorPowMap {X Y : C} (f : X ⟶ Y) : ∀ n, tensorPow X n ⟶ tensorPow Y n
  | 0 => 𝟙 _
  | n + 1 => tensorPowMap f n ⊗ₘ f

theorem tensorPowMap_zero {X Y : C} (f : X ⟶ Y) : tensorPowMap f 0 = 𝟙 (𝟙_ C) := rfl

theorem tensorPowMap_succ {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    tensorPowMap f (n + 1) = tensorPowMap f n ⊗ₘ f := rfl

end MonoidalCategory

namespace Functor.Monoidal

variable {D : Type*} [Category D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- **A monoidal functor preserves tensor powers.** -/
noncomputable def tensorPowIso (X : C) : ∀ n, tensorPow (F.obj X) n ≅ F.obj (tensorPow X n)
  | 0 => εIso F
  | n + 1 => tensorIso (tensorPowIso X n) (Iso.refl _) ≪≫ μIso F _ _

theorem tensorPowIso_zero (X : C) : tensorPowIso F X 0 = εIso F := rfl

theorem tensorPowIso_succ (X : C) (n : ℕ) :
    tensorPowIso F X (n + 1) = tensorIso (tensorPowIso F X n) (Iso.refl _) ≪≫ μIso F _ _ := rfl

end Functor.Monoidal

end Monoidal

namespace CartesianMonoidalCategory

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]

/-- The `i`-th projection of the `n`-th tensor power, which is the `n`-fold product. -/
def tensorPowProj (X : C) : ∀ n, Fin n → (tensorPow X n ⟶ X)
  | 0, i => i.elim0
  | n + 1, i => Fin.lastCases (snd _ _) (fun j ↦ fst _ _ ≫ tensorPowProj X n j) i

@[simp]
theorem tensorPowProj_last (X : C) (n : ℕ) :
    tensorPowProj X (n + 1) (Fin.last n) = snd (tensorPow X n) X := by
  simp only [tensorPowProj, Fin.lastCases_last]

@[simp]
theorem tensorPowProj_castSucc (X : C) (n : ℕ) (i : Fin n) :
    tensorPowProj X (n + 1) i.castSucc = fst (tensorPow X n) X ≫ tensorPowProj X n i := by
  simp only [tensorPowProj, Fin.lastCases_castSucc]

/-- The map into the `n`-th tensor power with prescribed coordinates. -/
def tensorPowLift {X Z : C} : ∀ {n : ℕ}, (Fin n → (Z ⟶ X)) → (Z ⟶ tensorPow X n)
  | 0, _ => toUnit Z
  | n + 1, f => lift (tensorPowLift fun i ↦ f i.castSucc) (f (Fin.last n))

@[reassoc (attr := simp)]
theorem tensorPowLift_tensorPowProj {X Z : C} {n : ℕ} (f : Fin n → (Z ⟶ X)) (i : Fin n) :
    tensorPowLift f ≫ tensorPowProj X n i = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => simp [tensorPowLift]
    | cast j => simp [tensorPowLift, ih]

/-- Two maps into a tensor power agreeing on every coordinate are equal. -/
theorem tensorPow_hom_ext {X Z : C} {n : ℕ} {g h : Z ⟶ tensorPow X n}
    (H : ∀ i, g ≫ tensorPowProj X n i = h ≫ tensorPowProj X n i) : g = h := by
  induction n with
  | zero => exact toUnit_unique g h
  | succ n ih =>
    refine hom_ext _ _ (ih fun i ↦ ?_) ?_
    · simpa using H i.castSucc
    · simpa using H (Fin.last n)

/-- **Maps into the `n`-th tensor power are `n`-tuples of maps into the object.** -/
@[simps]
def tensorPowHomEquiv (X Z : C) (n : ℕ) : (Z ⟶ tensorPow X n) ≃ (Fin n → (Z ⟶ X)) where
  toFun g i := g ≫ tensorPowProj X n i
  invFun := tensorPowLift
  left_inv g := tensorPow_hom_ext fun i ↦ by simp
  right_inv f := funext fun i ↦ by simp

/-- The projection of the `n`-th power onto the `m`-th along an index map `ι : Fin m → Fin n`: the
`l`-th coordinate of the image is the `ι l`-th coordinate of the source. -/
def tensorPowProjMap (X : C) {m n : ℕ} (ι : Fin m → Fin n) : tensorPow X n ⟶ tensorPow X m :=
  tensorPowLift fun l ↦ tensorPowProj X n (ι l)

@[reassoc (attr := simp)]
theorem tensorPowProjMap_tensorPowProj (X : C) {m n : ℕ} (ι : Fin m → Fin n) (l : Fin m) :
    tensorPowProjMap X ι ≫ tensorPowProj X m l = tensorPowProj X n (ι l) :=
  tensorPowLift_tensorPowProj _ l

/-- The power of a morphism acts coordinatewise. -/
@[reassoc (attr := simp)]
theorem tensorPowMap_tensorPowProj {X Y : C} (f : X ⟶ Y) (n : ℕ) (i : Fin n) :
    tensorPowMap f n ≫ tensorPowProj Y n i = tensorPowProj X n i ≫ f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => simp [tensorPowMap_succ]
    | cast j => simp [tensorPowMap_succ, ih]

/-- Coordinates of a map into a tensor power, followed by the power of a morphism. -/
@[reassoc]
theorem tensorPowLift_comp_tensorPowMap {X Y Z : C} {n : ℕ} (f : Fin n → (Z ⟶ X)) (g : X ⟶ Y) :
    tensorPowLift f ≫ tensorPowMap g n = tensorPowLift fun i ↦ f i ≫ g :=
  tensorPow_hom_ext fun i ↦ by simp

end CartesianMonoidalCategory

namespace Functor.Monoidal

open CartesianMonoidalCategory

variable {C D : Type*} [Category C] [Category D] [CartesianMonoidalCategory C]
  [CartesianMonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- **A monoidal functor between Cartesian monoidal categories preserves the projections of a
tensor power.** -/
@[reassoc (attr := simp)]
theorem tensorPowIso_hom_map_tensorPowProj (X : C) (n : ℕ) (i : Fin n) :
    (tensorPowIso F X n).hom ≫ F.map (tensorPowProj X n i) = tensorPowProj (F.obj X) n i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => simp [tensorPowIso_succ]
    | cast j => simp [tensorPowIso_succ, ← ih]

end Functor.Monoidal

end CategoryTheory
