module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Nontrivial
public import ToMathlib.RingTheory.Nullstellensatz

@[expose] public section

/-!
# Tensor products of domains over an algebraically closed field

Destined for a new file `Mathlib/RingTheory/TensorProduct/IsDomain.lean`, beside
`Mathlib/RingTheory/TensorProduct/Nontrivial.lean` (which proves that such a tensor product is
nontrivial) and above `Mathlib/RingTheory/Nullstellensatz.lean`. Being a new file it costs no
import of an existing one.

* `Algebra.TensorProduct.isDomain_of_isAlgClosed`, also an instance: **over an algebraically
  closed field the tensor product of two domains is a domain.** Geometrically, a product of two
  integral schemes over an algebraically closed field is integral — the ring form of the
  statement that an integral scheme of finite type over such a field is geometrically integral,
  which Mathlib does not have (its `AlgebraicGeometry/Group/Abelian.lean` takes
  `IsIntegral (G ⊗ G).left` as a hypothesis).

The proof is the classical one. For `A` of finite type, write `x, y : A ⊗ B` in an `A`-basis
`1 ⊗ bᵢ` of `A ⊗ B` coming from a `k`-basis of `B`. At a `k`-point `φ` of `A` the evaluation
`A ⊗ B → B`, `a ⊗ b ↦ φ(a) b`, sends `x` to `∑ φ(xᵢ) bᵢ`, which vanishes exactly when every
coordinate `xᵢ` does at `φ`; since `B` is a domain, `xy = 0` makes `φ` kill the ideal of the
coordinates of `x` or that of `y`, hence their product. By the Nullstellensatz
(`Ideal.eq_bot_of_forall_le_ker`) the product ideal is zero, and so is one of the two ideals. For
general `A`, `x` and `y` come from `A' ⊗ B` for a finitely generated subalgebra `A' ⊆ A`, and
`A' ⊗ B → A ⊗ B` is injective because everything is flat over a field.
-/

open TensorProduct

namespace Algebra.TensorProduct

variable (k A B : Type*) [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- The evaluation of `A ⊗ B` at a `k`-point `φ` of `A`, in coordinates: `x ↦ ∑ φ(xᵢ) bᵢ`. -/
private theorem lift_apply_eq_linearCombination {ι : Type*} (b : Module.Basis ι k B)
    (φ : A →ₐ[k] k) (x : A ⊗[k] B) :
    lift ((Algebra.ofId k B).comp φ) (AlgHom.id k B) (fun _ _ ↦ .all _ _) x =
      Finsupp.linearCombination k b
        (Finsupp.mapRange φ (map_zero φ) ((basis A b).repr x)) := by
  induction x with
  | tmul a m =>
    rw [basis_repr_tmul, lift_tmul]
    conv_lhs => rw [← b.linearCombination_repr m]
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.ofId_apply]
    rw [← Algebra.smul_def, ← map_smul]
    congr 1
    ext i
    simp [Finsupp.mapRange_apply]
  | add x y hx hy => simp only [map_add, hx, hy, Finsupp.mapRange_add (map_add φ)]

variable [IsAlgClosed k] [IsDomain A] [IsDomain B]

/-- The case of `A` of finite type, where the Nullstellensatz applies. -/
private theorem noZeroDivisors_of_finiteType [Algebra.FiniteType k A] :
    NoZeroDivisors (A ⊗[k] B) := by
  refine ⟨fun {x y} hxy ↦ ?_⟩
  let b := Module.Free.chooseBasis k B
  let c := basis A b
  -- the ideal of the coordinates of an element; it is zero only for zero
  let I : A ⊗[k] B → Ideal A := fun z ↦ Ideal.span (Set.range (c.repr z))
  have hI : ∀ z, I z = ⊥ → z = 0 := fun z hz ↦ c.repr.injective <| Finsupp.ext fun i ↦ by
    have h : c.repr z i ∈ I z := Ideal.subset_span (Set.mem_range_self i)
    rw [map_zero, Finsupp.zero_apply]
    exact Ideal.mem_bot.1 (hz ▸ h)
  -- at every `k`-point the product of the two coordinate ideals vanishes
  have hφ : ∀ φ : A →ₐ[k] k, I x * I y ≤ RingHom.ker φ := fun φ ↦ by
    let ev := lift ((Algebra.ofId k B).comp φ) (AlgHom.id k B) (fun _ _ ↦ .all _ _)
    have hker : ∀ z, ev z = 0 → I z ≤ RingHom.ker φ := fun z hz ↦ by
      rw [lift_apply_eq_linearCombination k A B b φ z] at hz
      have h0 := b.linearIndependent.finsuppLinearCombination_injective (hz.trans (map_zero _).symm)
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simpa using DFunLike.congr_fun h0 i
    have : ev x * ev y = 0 := by rw [← map_mul, hxy, map_zero]
    rcases mul_eq_zero.1 this with h | h
    · exact Ideal.mul_le_left.trans (hker x h)
    · exact Ideal.mul_le_right.trans (hker y h)
  rcases Ideal.mul_eq_bot.1 (Ideal.eq_bot_of_forall_le_ker k _ hφ) with h | h
  exacts [.inl (hI x h), .inr (hI y h)]

/-- **Over an algebraically closed field the tensor product of two domains is a domain.** -/
theorem isDomain_of_isAlgClosed : IsDomain (A ⊗[k] B) := by
  have := nontrivial_of_algebraMap_injective_of_isDomain k A B (algebraMap k A).injective
    (algebraMap k B).injective
  refine @NoZeroDivisors.to_isDomain _ _ this ⟨fun {x y} hxy ↦ ?_⟩
  -- `x` and `y` come from `A' ⊗ B` for a finitely generated subalgebra `A'` of `A`
  obtain ⟨J, hJ, hxyJ⟩ := Submodule.exists_fg_le_subset_range_rTensor_subtype (M := B)
    {x, y} (Set.toFinite _)
  obtain ⟨s, rfl⟩ := hJ
  let A' := Algebra.adjoin k (s : Set A)
  have : Algebra.FiniteType k A' := .adjoin_of_finite s.finite_toSet
  have := noZeroDivisors_of_finiteType k A' B
  have hle : Submodule.span k (s : Set A) ≤ Subalgebra.toSubmodule A' :=
    Submodule.span_le.2 Algebra.subset_adjoin
  let ι : A' ⊗[k] B →ₐ[k] A ⊗[k] B := map A'.val (AlgHom.id k B)
  have hι : Function.Injective ι :=
    TensorProduct.map_injective_of_flat_flat A'.val.toLinearMap (AlgHom.id k B).toLinearMap
      Subtype.val_injective Function.injective_id
  have hrange : ∀ z ∈ ({x, y} : Set (A ⊗[k] B)), ∃ w, ι w = z := by
    intro z hz
    obtain ⟨w, rfl⟩ := hxyJ hz
    refine ⟨LinearMap.rTensor B (Submodule.inclusion hle) w, ?_⟩
    clear hz
    induction w with
    | tmul a m => rfl
    | add u v hu hv => simp only [map_add, hu, hv]
  obtain ⟨u, rfl⟩ := hrange x (by simp)
  obtain ⟨v, rfl⟩ := hrange y (by simp)
  rw [← map_mul, ← map_zero ι] at hxy
  rcases mul_eq_zero.1 (hι hxy) with h | h
  exacts [.inl (by rw [h, map_zero]), .inr (by rw [h, map_zero])]

instance : IsDomain (A ⊗[k] B) := isDomain_of_isAlgClosed k A B

end Algebra.TensorProduct
