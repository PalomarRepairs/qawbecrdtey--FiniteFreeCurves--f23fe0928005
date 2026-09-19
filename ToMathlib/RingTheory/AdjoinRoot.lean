module

public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-!
# The Chinese remainder theorem for `AdjoinRoot`

Destined for `Mathlib/RingTheory/AdjoinRoot.lean`, next to `AdjoinRoot.quotEquivQuotMap`. The
merge costs nothing: the file already imports `Ideal.quotientInfEquivQuotientProd`.

* `AdjoinRoot.equivProdOfIsCoprime`: for coprime `p q : R[X]`, the `R`-algebra isomorphism
  `R[X]/(pq) ≃ R[X]/(p) × R[X]/(q)`, sending `mk (p * q) g` to `(mk p g, mk q g)`. It is
  `Ideal.quotientInfEquivQuotientProd` transported along `span {p * q} = span {p} ⊓ span {q}`,
  made `R`-linear.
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

end AdjoinRoot
