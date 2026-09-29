module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section

/-!
# The Nullstellensatz for a finitely generated algebra

Destined for `Mathlib/RingTheory/Nullstellensatz.lean`, which states Hilbert's Nullstellensatz
only for `MvPolynomial`; that file already imports `Mathlib/RingTheory/Jacobson/Ring.lean` and
`Mathlib/FieldTheory/IsAlgClosed/Basic.lean`, so the merge costs no import for the first two
statements, and one import of `Mathlib/RingTheory/Spectrum/Prime/Topology.lean` (the Zariski
topology) for the third.

* `Ideal.exists_algHom_ker_eq_of_isMaximal`: over an algebraically closed field `k`, **every
  maximal ideal of a finitely generated `k`-algebra is the kernel of a `k`-point**. The residue
  field is a field of finite type over `k`, hence finite over it by Zariski's lemma
  (`finite_of_finite_type_of_isJacobsonRing`), hence `k` itself
  (`IsAlgClosed.algebraMap_bijective_of_isIntegral`).
* `Ideal.eq_bot_of_forall_le_ker`: in a *reduced* such algebra, an ideal killed by every
  `k`-point is zero, because the intersection of the maximal ideals is the nilradical (the ring is
  Jacobson, `isJacobsonRing_of_finiteType`). This is the form in which the Nullstellensatz is
  used: an element of a reduced affine `k`-algebra is determined by its values at the `k`-points.
* `PrimeSpectrum.exists_algHom_ker_eq_of_isClosed_singleton`: the closed points of the prime
  spectrum are the kernels of the `k`-points.
-/

namespace Ideal

variable (k : Type*) {A : Type*} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A]

attribute [local instance] Ideal.Quotient.field in
/-- **The weak Nullstellensatz**: over an algebraically closed field, every maximal ideal of a
finitely generated algebra is the kernel of a `k`-point. -/
theorem exists_algHom_ker_eq_of_isMaximal (m : Ideal A) [m.IsMaximal] :
    ∃ φ : A →ₐ[k] k, RingHom.ker φ = m := by
  have : Algebra.FiniteType k (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have : Algebra.IsIntegral k (A ⧸ m) := Algebra.IsIntegral.of_finite k _
  let e : k ≃ₐ[k] A ⧸ m :=
    AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  ext a
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

/-- **The Nullstellensatz**, in the form "a function is determined by its values": in a reduced
finitely generated algebra over an algebraically closed field, an ideal contained in the kernel of
every `k`-point is zero. -/
theorem eq_bot_of_forall_le_ker [IsReduced A] (I : Ideal A)
    (h : ∀ φ : A →ₐ[k] k, I ≤ RingHom.ker φ) : I = ⊥ := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  rw [eq_bot_iff, ← IsJacobsonRing.out ‹_› isRadical_bot, jacobson]
  refine le_sInf fun m ⟨_, hm⟩ ↦ ?_
  obtain ⟨φ, rfl⟩ := exists_algHom_ker_eq_of_isMaximal k m
  exact h φ

end Ideal

/-- **The closed points of the spectrum of a finitely generated algebra over an algebraically
closed field are its `k`-points.** -/
theorem PrimeSpectrum.exists_algHom_ker_eq_of_isClosed_singleton (k : Type*) {A : Type*} [Field k]
    [IsAlgClosed k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (p : PrimeSpectrum A)
    (hp : IsClosed ({p} : Set (PrimeSpectrum A))) : ∃ φ : A →ₐ[k] k, RingHom.ker φ = p.asIdeal :=
  have := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).1 hp
  Ideal.exists_algHom_ker_eq_of_isMaximal k p.asIdeal
