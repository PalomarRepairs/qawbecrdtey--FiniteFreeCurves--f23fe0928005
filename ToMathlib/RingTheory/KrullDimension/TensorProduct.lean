module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import ToMathlib.RingTheory.KrullDimension.TranscendenceDegree

@[expose] public section

/-!
# The Krull dimension of a tensor product of finitely generated algebras

Destined for a new file `Mathlib/RingTheory/KrullDimension/TensorProduct.lean`, above
`Mathlib/RingTheory/NoetherNormalization.lean`, `Mathlib/RingTheory/TensorProduct/Finite.lean` and
`Mathlib/RingTheory/TensorProduct/MvPolynomial.lean`. Being a new file it costs no import of an
existing one.

* `ringKrullDim_tensorProduct`: for nontrivial algebras `A`, `B` of finite type over a field `k`,
  **`dim (A ⊗[k] B) = dim A + dim B`** — the dimension of a product of affine varieties is the sum
  of the dimensions. Neither factor needs to be a domain and `k` need not be algebraically
  closed. Noether normalizations `k[x₁..x_a] ⊆ A` and `k[y₁..y_b] ⊆ B` tensor to a Noether
  normalization `k[x, y] ⊆ A ⊗ B`: the tensor product of the two inclusions is injective because
  everything is flat over a field (`TensorProduct.map_injective_of_flat_flat`) and finite by
  `RingHom.Finite.tensorProductMap`, and `k[x] ⊗ k[y] = k[x, y]` is
  `MvPolynomial.tensorEquivSum`. Then `ringKrullDim_eq_of_finite_of_injective` counts variables.
-/

open TensorProduct

variable (k A B : Type*) [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Nontrivial A] [Nontrivial B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]

/-- **The dimension of a product of affine varieties is the sum of the dimensions**: for
nontrivial algebras of finite type over a field, `dim (A ⊗[k] B) = dim A + dim B`. -/
theorem ringKrullDim_tensorProduct :
    ringKrullDim (A ⊗[k] B) = ringKrullDim A + ringKrullDim B := by
  obtain ⟨a, g, hg, hgf⟩ := exists_finite_inj_algHom_of_fg k A
  obtain ⟨b, h, hh, hhf⟩ := exists_finite_inj_algHom_of_fg k B
  let e := MvPolynomial.tensorEquivSum k (Fin a) (Fin b) k
  -- a Noether normalization of `A ⊗[k] B` in `a + b` variables
  let Φ : MvPolynomial (Fin a ⊕ Fin b) k →ₐ[k] A ⊗[k] B :=
    (Algebra.TensorProduct.map g h).comp e.symm.toAlgHom
  have hΦ : Function.Injective Φ :=
    (TensorProduct.map_injective_of_flat_flat g.toLinearMap h.toLinearMap hg hh).comp
      e.symm.injective
  have hΦf : Φ.Finite :=
    (RingHom.Finite.tensorProductMap hgf hhf).comp
      (RingHom.Finite.of_surjective _ e.symm.surjective)
  rw [ringKrullDim_eq_of_finite_of_injective k _ Φ hΦ hΦf,
    ringKrullDim_eq_of_finite_of_injective k A g hg hgf,
    ringKrullDim_eq_of_finite_of_injective k B h hh hhf]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  norm_cast
