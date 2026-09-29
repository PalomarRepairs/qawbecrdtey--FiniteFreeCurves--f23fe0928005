module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import ToMathlib.RingTheory.FiniteStability
public import ToMathlib.CategoryTheory.Monoidal.TensorPow
public import ToMathlib.RingTheory.KrullDimension.TensorProduct
public import ToMathlib.RingTheory.TensorProduct.IsDomain

@[expose] public section

/-!
# Tensor powers of a commutative algebra

Destined for a new file `Mathlib/Algebra/Category/CommAlgCat/TensorPow.lean`, above
`Mathlib/Algebra/Category/CommAlgCat/Monoidal.lean`, `Mathlib/RingTheory/FiniteStability.lean` and
the three `ToMathlib` files it uses. Being a new file it costs no import of an existing one.

In the Cartesian monoidal category `(CommAlgCat k)ᵒᵖ` the tensor power of `op O` is
`op (O ⊗[k] ⋯ ⊗[k] O)`, the `n`-fold tensor product bracketed to the left (`k` for `n = 0`), so
`Spec` of it is the `n`-th fibre power of `Spec O` over `k` (`AlgebraicGeometry.algSpec` is
monoidal). This file records the coordinate inclusions `O → O^{⊗n}` (`CommAlgCat.tensorPowIncl`, the
projections of the tensor power in `(CommAlgCat k)ᵒᵖ`) and the properties of that ring the
dimension count uses:

* `CommAlgCat.finiteType_unop_tensorPow`: it is of finite type when `O` is;
* `CommAlgCat.nontrivial_unop_tensorPow`: it is nontrivial when `O` is;
* `CommAlgCat.isDomain_unop_tensorPow`: over an algebraically closed field it is a domain when `O`
  is (`Algebra.TensorProduct.isDomain_of_isAlgClosed`) — a power of an integral variety is
  integral;
* `CommAlgCat.ringKrullDim_unop_tensorPow`: its dimension is `n • dim O`
  (`ringKrullDim_tensorProduct`);
* `CommAlgCat.tensorPowAlgHom`, `tensorPow_algHom_ext`, `tensorPowProjAlgHom`: the algebra maps
  out of `O^{⊗n}` are the `n`-tuples of algebra maps out of `O` (the universal property of the
  tensor power, read through `(CommAlgCat k)ᵒᵖ`), and an index map `Fin m → Fin n` gives the
  algebra map `O^{⊗m} → O^{⊗n}` sending the `l`-th factor to the `ι l`-th.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite TensorProduct

namespace CommAlgCat

universe u

variable {k : Type u} [Field k]

theorem unop_tensorPow_zero (O : CommAlgCat.{u} k) :
    ((tensorPow (op O) 0).unop : Type u) = k :=
  rfl

theorem unop_tensorPow_succ (O : CommAlgCat.{u} k) (n : ℕ) :
    ((tensorPow (op O) (n + 1)).unop : Type u) = ((tensorPow (op O) n).unop ⊗[k] O) :=
  rfl

/-- **The `i`-th coordinate inclusion `O → O^{⊗n}`**: the `i`-th projection of the tensor power in
`(CommAlgCat k)ᵒᵖ`, read as an algebra map. -/
def tensorPowIncl (O : CommAlgCat.{u} k) (n : ℕ) (i : Fin n) :
    O →ₐ[k] (tensorPow (op O) n).unop :=
  (CartesianMonoidalCategory.tensorPowProj (op O) n i).unop.hom

/-- A tensor power of an algebra of finite type is of finite type. -/
instance finiteType_unop_tensorPow (O : CommAlgCat.{u} k) [Algebra.FiniteType k O] (n : ℕ) :
    Algebra.FiniteType k (tensorPow (op O) n).unop := by
  induction n with
  | zero => exact inferInstanceAs (Algebra.FiniteType k k)
  | succ n ih => exact inferInstanceAs (Algebra.FiniteType k ((tensorPow (op O) n).unop ⊗[k] O))

/-- A tensor power of a nontrivial algebra over a field is nontrivial. -/
instance nontrivial_unop_tensorPow (O : CommAlgCat.{u} k) [Nontrivial O] (n : ℕ) :
    Nontrivial (tensorPow (op O) n).unop := by
  induction n with
  | zero => exact inferInstanceAs (Nontrivial k)
  | succ n ih =>
    exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left k _ _
      (algebraMap k O).injective

/-- **Over an algebraically closed field, a tensor power of a domain is a domain.** -/
instance isDomain_unop_tensorPow [IsAlgClosed k] (O : CommAlgCat.{u} k) [IsDomain O] (n : ℕ) :
    IsDomain (tensorPow (op O) n).unop := by
  induction n with
  | zero => exact inferInstanceAs (IsDomain k)
  | succ n ih => exact inferInstanceAs (IsDomain ((tensorPow (op O) n).unop ⊗[k] O))

/-- **The dimension of the `n`-th power of an affine variety is `n` times its dimension.** -/
theorem ringKrullDim_unop_tensorPow (O : CommAlgCat.{u} k) [Nontrivial O]
    [Algebra.FiniteType k O] (n : ℕ) :
    ringKrullDim (tensorPow (op O) n).unop = n • ringKrullDim O := by
  induction n with
  | zero => exact (ringKrullDim_eq_zero_of_field k).trans (zero_nsmul _).symm
  | succ n ih =>
    rw [succ_nsmul, ← ih]
    exact ringKrullDim_tensorProduct k _ O

end CommAlgCat

namespace CommAlgCat

universe u

variable {k : Type u} [Field k] (O : CommAlgCat.{u} k)

/-- **The algebra map out of a tensor power with prescribed restrictions to the factors**: the
`n`-tuple of maps `fᵢ : O → T` is one map `O^{⊗n} → T`, the lift into the tensor power in
`(CommAlgCat k)ᵒᵖ`. -/
def tensorPowAlgHom (n : ℕ) {T : CommAlgCat.{u} k} (f : Fin n → (O →ₐ[k] T)) :
    (tensorPow (op O) n).unop →ₐ[k] T :=
  (tensorPowLift (X := op O) (Z := op T) fun i ↦ (CommAlgCat.ofHom (f i)).op).unop.hom

theorem tensorPowAlgHom_comp_tensorPowIncl (n : ℕ) {T : CommAlgCat.{u} k}
    (f : Fin n → (O →ₐ[k] T)) (i : Fin n) :
    (tensorPowAlgHom O n f).comp (tensorPowIncl O n i) = f i :=
  congrArg (fun g : op T ⟶ op O ↦ (Quiver.Hom.unop g).hom)
    (tensorPowLift_tensorPowProj (X := op O) (Z := op T)
      (fun i ↦ (CommAlgCat.ofHom (f i)).op) i)

/-- Two algebra maps out of a tensor power agreeing on every factor are equal. -/
theorem tensorPow_algHom_ext (n : ℕ) {T : CommAlgCat.{u} k}
    {f g : (tensorPow (op O) n).unop →ₐ[k] T}
    (h : ∀ i, f.comp (tensorPowIncl O n i) = g.comp (tensorPowIncl O n i)) : f = g := by
  have := tensorPow_hom_ext (X := op O) (Z := op T) (g := (CommAlgCat.ofHom f).op)
    (h := (CommAlgCat.ofHom g).op) fun i ↦ by
      have := congrArg (fun φ ↦ (CommAlgCat.ofHom φ).op) (h i)
      simpa [tensorPowIncl] using this
  exact CommAlgCat.hom_ext_iff.1 (congrArg Quiver.Hom.unop this)

/-- **The algebra map `O^{⊗m} → O^{⊗n}` along an index map `ι : Fin m → Fin n`**: the `l`-th
factor goes to the `ι l`-th factor. It is the projection `tensorPowProjMap` of the tensor power
in `(CommAlgCat k)ᵒᵖ`, read as an algebra map. -/
def tensorPowProjAlgHom {m n : ℕ} (ι : Fin m → Fin n) :
    (tensorPow (op O) m).unop →ₐ[k] (tensorPow (op O) n).unop :=
  (tensorPowProjMap (op O) ι).unop.hom

theorem tensorPowProjAlgHom_comp_tensorPowIncl {m n : ℕ} (ι : Fin m → Fin n) (l : Fin m) :
    (tensorPowProjAlgHom O ι).comp (tensorPowIncl O m l) = tensorPowIncl O n (ι l) :=
  congrArg (fun g : tensorPow (op O) n ⟶ op O ↦ (Quiver.Hom.unop g).hom)
    (tensorPowProjMap_tensorPowProj (op O) ι l)

end CommAlgCat
