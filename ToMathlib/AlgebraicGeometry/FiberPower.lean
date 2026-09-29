module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ToMathlib.CategoryTheory.Monoidal.TensorPow

@[expose] public section

/-!
# Fibre powers of schemes over a base

Destined for a new file `Mathlib/AlgebraicGeometry/FiberPower.lean`, above
`Mathlib/AlgebraicGeometry/AlgClosed/Basic.lean` and
`Mathlib/AlgebraicGeometry/Morphisms/Proper.lean`. Being a new file it costs no import of an
existing one.

Mathlib makes `Over S` a Cartesian monoidal category through pullbacks, so the `n`-th fibre power
of `X` over `S` is the tensor power `CategoryTheory.MonoidalCategory.tensorPow X n`. This file
records what the rest of the programme needs about it.

* The binary product and the fibre power of proper (resp. locally of finite type) `S`-schemes are
  proper (resp. locally of finite type), and a product or power of open immersions is an open
  immersion — instances. Mathlib's own `AlgebraicGeometry/Group/Abelian.lean` proves the first
  one inline (`have : IsProper (G ⊗ G).hom := by dsimp; infer_instance`).
* `AlgebraicGeometry.isClosedMap_snd_left`: projecting away a proper factor is a closed map;
  more generally any morphism from a proper `S`-scheme to a separated one is proper
  (`AlgebraicGeometry.isProper_left_of_isProper`), hence closed.
* `AlgebraicGeometry.Over.homUnitEquiv`: the sections of an `S`-scheme are the morphisms from
  the monoidal unit.
* `AlgebraicGeometry.closedPointsTensorPowEquiv`: **over an algebraically closed field `K`, the
  closed points of the `n`-th fibre power of a `K`-scheme locally of finite type are the
  `n`-tuples of closed points**, the `i`-th coordinate being the image under the `i`-th projection
  (`coe_closedPointsTensorPowEquiv_apply`). The proof goes through `K`-points
  (`AlgebraicGeometry.pointEquivClosedPoint`) and the universal property of the product
  (`CategoryTheory.CartesianMonoidalCategory.tensorPowHomEquiv`), so no point of a pullback is
  ever computed. A morphism of `K`-schemes locally of finite type carries closed points to closed
  points (`left_apply_mem_closedPoints`), and the projection of a fibre power along an index map
  acts on them by reindexing (`closedPointsTensorPowEquiv_tensorPowProjMap_left`).
-/

namespace AlgebraicGeometry

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe u

section Over

variable {S : Scheme.{u}}

instance isProper_tensorObj_hom (X Y : Over S) [IsProper X.hom] [IsProper Y.hom] :
    IsProper (X ⊗ Y).hom := by
  dsimp; infer_instance

instance locallyOfFiniteType_tensorObj_hom (X Y : Over S) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] : LocallyOfFiniteType (X ⊗ Y).hom := by
  dsimp; infer_instance

instance isOpenImmersion_tensorHom_left {X X' Y Y' : Over S} (f : X ⟶ X') (g : Y ⟶ Y')
    [IsOpenImmersion f.left] [IsOpenImmersion g.left] : IsOpenImmersion (f ⊗ₘ g).left := by
  rw [Over.tensorHom_left]; infer_instance

instance isProper_tensorPow_hom (X : Over S) [IsProper X.hom] (n : ℕ) :
    IsProper (tensorPow X n).hom := by
  induction n with
  | zero => dsimp; infer_instance
  | succ n ih => exact isProper_tensorObj_hom _ _

instance locallyOfFiniteType_tensorPow_hom (X : Over S) [LocallyOfFiniteType X.hom] (n : ℕ) :
    LocallyOfFiniteType (tensorPow X n).hom := by
  induction n with
  | zero => dsimp; infer_instance
  | succ n ih => exact locallyOfFiniteType_tensorObj_hom _ _

instance isOpenImmersion_tensorPowMap_left {X Y : Over S} (f : X ⟶ Y) [IsOpenImmersion f.left]
    (n : ℕ) : IsOpenImmersion (tensorPowMap f n).left := by
  induction n with
  | zero => dsimp [tensorPowMap_zero]; infer_instance
  | succ n ih => exact isOpenImmersion_tensorHom_left _ _

/-- **Projecting away a proper factor is a closed map**: `X ⊗ Y ⟶ Y` is the base change of the
proper `X ⟶ S`. -/
theorem isClosedMap_snd_left (X Y : Over S) [IsProper X.hom] :
    IsClosedMap (snd X Y).left := by
  have : UniversallyClosed (snd X Y).left := by simp only [Over.snd_left]; infer_instance
  exact (snd X Y).left.isClosedMap

/-- **A morphism from a proper `S`-scheme to a separated one is proper**, hence closed. -/
theorem isProper_left_of_isProper {X Y : Over S} (f : X ⟶ Y) [IsProper X.hom]
    [IsSeparated Y.hom] : IsProper f.left := by
  have : IsProper (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  exact IsProper.of_comp f.left Y.hom

theorem isClosedMap_left_of_isProper {X Y : Over S} (f : X ⟶ Y) [IsProper X.hom]
    [IsSeparated Y.hom] : IsClosedMap f.left :=
  have := isProper_left_of_isProper f
  f.left.isClosedMap

/-- A proper scheme over a base with compact underlying space is compact. -/
theorem compactSpace_of_isProper (X : Over S) [IsProper X.hom] [CompactSpace S] :
    CompactSpace X.left :=
  QuasiCompact.compactSpace_of_compactSpace X.hom

/-- The sections of an `S`-scheme are the morphisms from the unit of `Over S`. -/
@[simps]
noncomputable def Over.homUnitEquiv (X : Over S) :
    (𝟙_ (Over S) ⟶ X) ≃ {p : S ⟶ X.left // p ≫ X.hom = 𝟙 S} where
  toFun f := ⟨f.left, Over.w f⟩
  invFun p := Over.homMk p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

end Over

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field, **the closed points of a scheme locally of finite type are
its `K`-points**, as morphisms from the unit of `Over (Spec K)`. -/
noncomputable def closedPointsEquivHomUnit (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] :
    closedPoints X.left ≃ (𝟙_ (Over (Spec (.of K))) ⟶ X) :=
  (pointEquivClosedPoint X.hom).symm.trans (Over.homUnitEquiv X).symm

theorem closedPointsEquivHomUnit_symm_apply (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom]
    (f : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    ((closedPointsEquivHomUnit X).symm f : X.left) = f.left (IsLocalRing.closedPoint K) :=
  rfl

theorem closedPointsEquivHomUnit_apply_left_apply (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] (x : closedPoints X.left) :
    (closedPointsEquivHomUnit X x).left (IsLocalRing.closedPoint K) = x := by
  rw [← closedPointsEquivHomUnit_symm_apply, Equiv.symm_apply_apply]

/-- A morphism of `K`-schemes locally of finite type sends closed points to closed points: they
are the `K`-points. -/
theorem left_apply_mem_closedPoints {X Y : Over (Spec (.of K))} [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] (f : X ⟶ Y) {x : X.left} (hx : x ∈ closedPoints X.left) :
    f.left x ∈ closedPoints Y.left := by
  obtain ⟨t, ht⟩ : ∃ t : 𝟙_ (Over (Spec (.of K))) ⟶ X, t.left (IsLocalRing.closedPoint K) = x :=
    ⟨_, closedPointsEquivHomUnit_apply_left_apply X ⟨x, hx⟩⟩
  rw [← ht]
  exact ((closedPointsEquivHomUnit Y).symm (t ≫ f)).2

/-- **Over an algebraically closed field, the closed points of the `n`-th fibre power are the
`n`-tuples of closed points.** -/
noncomputable def closedPointsTensorPowEquiv (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom]
    (n : ℕ) : closedPoints (tensorPow X n).left ≃ (Fin n → closedPoints X.left) :=
  (closedPointsEquivHomUnit (tensorPow X n)).trans ((tensorPowHomEquiv X _ n).trans
    (Equiv.piCongrRight fun _ ↦ (closedPointsEquivHomUnit X).symm))

/-- The `i`-th coordinate of a closed point of a fibre power is its image under the `i`-th
projection. -/
@[simp]
theorem coe_closedPointsTensorPowEquiv_apply (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom]
    (n : ℕ) (z : closedPoints (tensorPow X n).left) (i : Fin n) :
    (closedPointsTensorPowEquiv X n z i : X.left) = (tensorPowProj X n i).left z := by
  rw [closedPointsTensorPowEquiv, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.piCongrRight_apply, Pi.map_apply, closedPointsEquivHomUnit_symm_apply,
    tensorPowHomEquiv_apply, Over.comp_left]
  exact congrArg (tensorPowProj X n i).left (closedPointsEquivHomUnit_apply_left_apply _ z)

/-- The closed points of a fibre power under the projection along an index map: the `l`-th
coordinate of the image is the `ι l`-th coordinate of the point. -/
theorem closedPointsTensorPowEquiv_tensorPowProjMap_left (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] {m n : ℕ} (ι : Fin m → Fin n)
    (z : closedPoints (tensorPow X n).left) (l : Fin m) :
    closedPointsTensorPowEquiv X m
      ⟨(tensorPowProjMap X ι).left z, left_apply_mem_closedPoints (tensorPowProjMap X ι) z.2⟩ l =
      closedPointsTensorPowEquiv X n z (ι l) := by
  refine Subtype.ext ?_
  rw [coe_closedPointsTensorPowEquiv_apply, coe_closedPointsTensorPowEquiv_apply]
  exact congrArg (fun g : tensorPow X n ⟶ X ↦ g.left z) (tensorPowProjMap_tensorPowProj X ι l)

end AlgClosed

end AlgebraicGeometry
