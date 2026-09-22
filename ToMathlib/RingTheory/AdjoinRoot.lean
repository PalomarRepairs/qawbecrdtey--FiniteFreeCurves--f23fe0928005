module

public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-!
# The Chinese remainder theorem for `AdjoinRoot`, and quadratic adjunction

Destined for `Mathlib/RingTheory/AdjoinRoot.lean`, next to `AdjoinRoot.quotEquivQuotMap` and
`AdjoinRoot.powerBasis'`. The merge costs nothing: the file already imports
`Ideal.quotientInfEquivQuotientProd` and the division lemmas.

* `AdjoinRoot.equivProdOfIsCoprime`: for coprime `p q : R[X]`, the `R`-algebra isomorphism
  `R[X]/(pq) ≃ R[X]/(p) × R[X]/(q)`, sending `mk (p * q) g` to `(mk p g, mk q g)`. It is
  `Ideal.quotientInfEquivQuotientProd` transported along `span {p * q} = span {p} ⊓ span {q}`,
  made `R`-linear.
* `AdjoinRoot.exists_eq_add_root_mul`: adjoining a root of a monic quadratic gives
  `R[t̄] = R ⊕ R t̄`. This is the statement `AdjoinRoot.powerBasis'` carries for a general monic
  polynomial, written out in the one case where the sum is short enough to be usable as an
  existential, and proved directly by division with remainder.
-/

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R]

/-- The Chinese remainder theorem for `R[X]`: for coprime `p` and `q`,
`R[X]/(pq) ≃ₐ[R] R[X]/(p) × R[X]/(q)`. -/
noncomputable def equivProdOfIsCoprime {p q : R[X]} (h : IsCoprime p q) :
    AdjoinRoot (p * q) ≃ₐ[R] AdjoinRoot p × AdjoinRoot q :=
  have hspan : Ideal.span {p * q} = Ideal.span {p} ⊓ Ideal.span {q} := by
    rw [← Ideal.mul_eq_inf_of_isCoprime ((Ideal.isCoprime_span_singleton_iff p q).2 h),
      Ideal.span_singleton_mul_span_singleton]
  AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq hspan).trans
    (Ideal.quotientInfEquivQuotientProd _ _ ((Ideal.isCoprime_span_singleton_iff p q).2 h)))
    fun _ ↦ rfl

@[simp]
theorem equivProdOfIsCoprime_mk {p q : R[X]} (h : IsCoprime p q) (g : R[X]) :
    equivProdOfIsCoprime h (mk (p * q) g) = (mk p g, mk q g) :=
  rfl

/-- Adjoining a root of a monic quadratic: every element of `R[t]/(g)` is `u + t̄ v` with
`u` and `v` in `R`. -/
theorem exists_eq_add_root_mul [Nontrivial R] {g : R[X]} (hg : g.Monic) (hdeg : g.natDegree = 2)
    (z : AdjoinRoot g) :
    ∃ u v : R, z = algebraMap R (AdjoinRoot g) u + root g * algebraMap R (AdjoinRoot g) v := by
  obtain ⟨p, rfl⟩ := mk_surjective z
  have hg1 : g ≠ 1 := fun h ↦ by rw [h, natDegree_one] at hdeg; lia
  have hle : (p %ₘ g).natDegree ≤ 1 := by
    have h := p.natDegree_modByMonic_lt hg hg1
    rw [hdeg] at h
    lia
  have hmod : mk g p = mk g (p %ₘ g) :=
    mk_eq_mk.2 ⟨p /ₘ g, sub_eq_of_eq_add' (p.modByMonic_add_div g).symm⟩
  obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hle
  refine ⟨b, a, ?_⟩
  rw [hmod, hab, map_add, map_mul, mk_C, mk_C, mk_X]
  simp only [algebraMap_eq]
  ring

end AdjoinRoot
