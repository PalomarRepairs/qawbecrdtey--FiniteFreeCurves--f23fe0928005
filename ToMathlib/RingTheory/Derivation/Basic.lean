module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

/-!
# A derivation lowers the power of an ideal by one

Destined for `Mathlib/RingTheory/Derivation/Basic.lean`; the merge would cost it the import of
`Mathlib/RingTheory/Ideal/Operations.lean` for the products of ideals.

* `Derivation.mem_pow_of_mem_pow_succ`: a derivation of a commutative ring maps `I ^ (e + 1)` into
  `I ^ e`, by the Leibniz rule on a product of `e + 1` elements of `I`.
-/

/-- **A derivation lowers the power of an ideal by one**: `D (I ^ (e + 1)) ⊆ I ^ e`. -/
theorem Derivation.mem_pow_of_mem_pow_succ {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) {I : Ideal A} :
    ∀ {e : ℕ} {a : A}, a ∈ I ^ (e + 1) → D a ∈ I ^ e := by
  intro e
  induction e with
  | zero => intro a _; simp
  | succ e ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ hx) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hy (ih hx)
    · rw [Derivation.map_add]
      exact add_mem hx hy
