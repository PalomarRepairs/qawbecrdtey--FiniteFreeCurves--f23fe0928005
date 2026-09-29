module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

/-!
# The first-order flow of a derivation

Destined for a new file `Mathlib/RingTheory/Derivation/Flow.lean`, above
`Mathlib/RingTheory/Derivation/Basic.lean`, `Mathlib/RingTheory/Ideal/Maps.lean` and
`Mathlib/RingTheory/TensorProduct/Basic.lean`. Being a new file it costs no import of an existing
one.

For a derivation `δ` of a `k`-algebra `O` and a square-zero element `ε` of a `k`-algebra `R`
(the dual numbers `k[ε]` in the application), `a ↦ 1 ⊗ a + ε ⊗ δ a` is a `k`-algebra map
`O → R ⊗[k] O` (`Derivation.flowAlgHom`), because `ε ^ 2 = 0` and `δ` satisfies the Leibniz rule.
It extends to an `R`-algebra endomorphism `Derivation.flow` of `R ⊗[k] O`, and the flows compose
additively (`Derivation.flow_comp_flow`), so the flow of `δ` is an **automorphism**
(`Derivation.flowEquiv`), with inverse the flow of `-δ`. Its use: an `R`-point of `Spec O` that
moves a `k`-point `x` to first order in the tangent direction `x ∘ δ` is `x` composed with the
flow, so its ideal is the flow's preimage of the ideal of `x`.
-/

open TensorProduct

namespace Derivation

variable {k O R : Type*} [CommRing k] [CommRing O] [Algebra k O] [CommRing R] [Algebra k R]
  (δ : Derivation k O O) {ε : R} (hε : ε * ε = 0)

/-- **The first-order flow of a derivation** along a square-zero element `ε`:
`a ↦ 1 ⊗ a + ε ⊗ δ a`, a `k`-algebra map `O → R ⊗[k] O`. -/
noncomputable def flowAlgHom : O →ₐ[k] R ⊗[k] O :=
  AlgHom.ofLinearMap
    ((Algebra.TensorProduct.includeRight : O →ₐ[k] R ⊗[k] O).toLinearMap +
      TensorProduct.mk k R O ε ∘ₗ δ.toLinearMap)
    (by simp [Algebra.TensorProduct.one_def])
    (fun a b ↦ by
      simp only [LinearMap.add_apply, AlgHom.toLinearMap_apply, LinearMap.coe_comp,
        Function.comp_apply, Derivation.coeFn_coe, TensorProduct.mk_apply,
        Algebra.TensorProduct.includeRight_apply, Derivation.leibniz, TensorProduct.tmul_add,
        add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hε,
        TensorProduct.zero_tmul, add_zero, smul_eq_mul, mul_comm]
      abel)

@[simp]
theorem flowAlgHom_apply (a : O) : flowAlgHom δ hε a = (1 : R) ⊗ₜ[k] a + ε ⊗ₜ[k] δ a :=
  rfl

/-- The first-order flow of a derivation, as an `R`-algebra endomorphism of `R ⊗[k] O`. -/
noncomputable def flow : R ⊗[k] O →ₐ[R] R ⊗[k] O :=
  AlgHom.liftEquiv k R O (R ⊗[k] O) (flowAlgHom δ hε)

@[simp]
theorem flow_one_tmul (a : O) : flow δ hε ((1 : R) ⊗ₜ[k] a) = (1 : R) ⊗ₜ[k] a + ε ⊗ₜ[k] δ a := by
  have h := congrArg (fun g ↦ g a)
    ((AlgHom.liftEquiv k R O (R ⊗[k] O)).symm_apply_apply (flowAlgHom δ hε))
  simp only [AlgHom.liftEquiv_symm_apply, flowAlgHom_apply] at h
  exact h

theorem flow_tmul_one (c : R) : flow δ hε (c ⊗ₜ[k] (1 : O)) = c ⊗ₜ[k] (1 : O) := by
  rw [show c ⊗ₜ[k] (1 : O) = algebraMap R (R ⊗[k] O) c by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply],
    AlgHom.commutes]

theorem flow_tmul (c : R) (a : O) :
    flow δ hε (c ⊗ₜ[k] a) = c ⊗ₜ[k] a + (c * ε) ⊗ₜ[k] δ a := by
  rw [show c ⊗ₜ[k] a = (c ⊗ₜ[k] (1 : O)) * ((1 : R) ⊗ₜ[k] a) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
    map_mul, flow_tmul_one, flow_one_tmul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, one_mul]

@[simp]
theorem flow_eps_tmul (a : O) : flow δ hε (ε ⊗ₜ[k] a) = ε ⊗ₜ[k] a := by
  rw [flow_tmul, hε, TensorProduct.zero_tmul, add_zero]

/-- The flows compose additively: the flow of `δ` followed by the flow of `δ'` is the flow of
`δ + δ'`. Two `R`-algebra maps out of `R ⊗[k] O` agreeing on the `1 ⊗ a` are equal: that is
Mathlib's `Algebra.TensorProduct.ext_ring`, which `ext` applies. -/
theorem flow_comp_flow (δ' : Derivation k O O) :
    (flow δ' hε).comp (flow δ hε) = flow (δ + δ') hε := by
  ext a
  simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
    Algebra.TensorProduct.includeRight_apply, flow_one_tmul, map_add, flow_eps_tmul,
    Derivation.add_apply, TensorProduct.tmul_add]
  abel

@[simp]
theorem flow_zero : flow (0 : Derivation k O O) hε = AlgHom.id R (R ⊗[k] O) := by
  ext a
  simp

/-- **The first-order flow of a derivation is an automorphism** of `R ⊗[k] O`, with inverse
the flow of `-δ`. -/
noncomputable def flowEquiv : R ⊗[k] O ≃ₐ[R] R ⊗[k] O :=
  AlgEquiv.ofAlgHom (flow δ hε) (flow (-δ) hε)
    (by rw [flow_comp_flow, neg_add_cancel, flow_zero])
    (by rw [flow_comp_flow, add_neg_cancel, flow_zero])

@[simp]
theorem flowEquiv_apply (z : R ⊗[k] O) : flowEquiv δ hε z = flow δ hε z :=
  rfl

theorem flowEquiv_symm : (flowEquiv δ hε).symm = flowEquiv (-δ) hε :=
  AlgEquiv.ext fun _ ↦ rfl

/-- The preimage of an ideal under the flow of `δ` is its image under the flow of `-δ`. -/
theorem comap_flow (I : Ideal (R ⊗[k] O)) :
    Ideal.comap (flow δ hε) I = Ideal.map (flow (-δ) hε) I := by
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.map_le_iff_le_comap.2 fun z hz ↦ ?_)
  · rw [Ideal.mem_comap] at hz
    have hz' : z = flow (-δ) hε (flow δ hε z) := by
      rw [← AlgHom.comp_apply, flow_comp_flow, add_neg_cancel, flow_zero, AlgHom.id_apply]
    rw [hz']
    exact Ideal.mem_map_of_mem _ hz
  · rw [Ideal.mem_comap, Ideal.mem_comap, ← AlgHom.comp_apply, flow_comp_flow, neg_add_cancel,
      flow_zero, AlgHom.id_apply]
    exact hz

end Derivation
