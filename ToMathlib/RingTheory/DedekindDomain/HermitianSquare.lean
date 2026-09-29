module

public import ToMathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

/-!
# Hermitian squares of fractional ideals

Let `A` be a Dedekind domain with fraction field `F`, and let `σ` be a ring involution of `A`. A
nonzero fractional ideal `Δ` is a *Hermitian square* when `Δ = σ(I) * I` for some fractional
ideal `I`. Two conditions are plainly necessary: `Δ` is `σ`-invariant, and its order at a prime
`v` fixed by `σ` is even, since there `σ(I) * I` contributes `v` twice.

* `FractionalIdeal.exists_ringEquivOfRingEquiv_mul_eq`: the two conditions are also sufficient.
* `FractionalIdeal.exists_ringEquivOfRingEquiv_mul_eq_iff`: the resulting characterization.
* `FractionalIdeal.count_ringEquivOfRingEquiv_of_involutive`: for an involution, transport moves
  the order at `v` to the order at `σ(v)`, with no `σ⁻¹` to keep track of.

The proof is unique factorization and nothing else. `σ` acts on the height-one spectrum with
orbits of size one or two; invariance makes the order constant on an orbit, so on a two-element
orbit `{v, σ(v)}` the whole order can be put on `v` and none on `σ(v)`, while at a fixed prime it
is halved. That is `exists_add_comp_eq` below: an invariant integer-valued function that is even
at the fixed points is `f ∘ σ + f`. Choosing the distinguished element of each two-element orbit
is the only non-constructive step, and `exists_transversal` does it once and for all, through the
quotient by the orbit relation.

This is the ideal-theoretic half of Hanselka's Hermitian determinantal representations
(arXiv:1610.06634, §7; PhD thesis, Konstanz 2015, Theorem 2.4). There `A` is the complexification
of the coordinate ring of a real curve and `σ` is complex conjugation: the codifferent is
`σ`-invariant and unramified over the real points, which are exactly the fixed primes, so it is a
Hermitian square with no input from the class group. The real symmetric case is the degenerate
one where `σ` is the identity, every prime is fixed, and 2-divisibility of the class group is
genuinely needed.

Destined for a new file of Mathlib, say
`Mathlib/RingTheory/DedekindDomain/HermitianSquare.lean`. It is a leaf above
`Mathlib/RingTheory/DedekindDomain/Factorization.lean`, whose import closure already contains
`Mathlib/Data/Quot.lean` and `Mathlib/Algebra/Group/Even.lean`, the only other files used, so the
merge costs no import.
-/

open scoped nonZeroDivisors
open IsDedekindDomain

/-- A transversal for an involution `σ` of `α`: a predicate that holds at at least one of `v`
and `σ v`, and at both only when `σ v = v`. It is `Quotient.out` for the orbit relation. -/
private theorem exists_transversal {α : Type*} {σ : α → α} (hσ : Function.Involutive σ) :
    ∃ c : α → Prop, (∀ v, c v ∨ c (σ v)) ∧ ∀ v, c v → c (σ v) → σ v = v := by
  let s : Setoid α :=
    { r v w := v = w ∨ v = σ w
      iseqv :=
        { refl _ := Or.inl rfl
          symm := by
            rintro v w (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (hσ w).symm
          trans := by
            rintro u v w (rfl | rfl) h
            · exact h
            · rcases h with rfl | rfl
              · exact Or.inr rfl
              · exact Or.inl (hσ w) } }
  have hout : ∀ v : α, (Quotient.mk s v).out = v ∨ (Quotient.mk s v).out = σ v :=
    fun v ↦ Quotient.mk_out (s := s) v
  have hmk : ∀ v : α, Quotient.mk s (σ v) = Quotient.mk s v :=
    fun v ↦ Quotient.sound (s := s) (Or.inr rfl)
  refine ⟨fun v ↦ (Quotient.mk s v).out = v, fun v ↦ ?_, fun v h₁ h₂ ↦ ?_⟩
  · rcases hout v with h | h
    · exact Or.inl h
    · exact Or.inr ((congrArg Quotient.out (hmk v)).trans h)
  · exact (h₁.symm.trans ((congrArg Quotient.out (hmk v)).symm.trans h₂)).symm

/-- Halving an invariant exponent function. If `σ` is an involution of `α` and `e : α → ℤ` is
`σ`-invariant and even at the fixed points of `σ`, then `e = f ∘ σ + f` for some `f` supported
where `e` is. -/
private theorem exists_add_comp_eq {α : Type*} {σ : α → α} (hσ : Function.Involutive σ)
    (e : α → ℤ) (hinv : ∀ v, e (σ v) = e v) (heven : ∀ v, σ v = v → Even (e v)) :
    ∃ f : α → ℤ, (∀ v, f (σ v) + f v = e v) ∧ ∀ v, e v = 0 → f v = 0 := by
  classical
  obtain ⟨c, hc₁, hc₂⟩ := exists_transversal hσ
  obtain ⟨f, hf⟩ : ∃ f : α → ℤ,
      ∀ v, f v = if σ v = v then e v / 2 else if c v then e v else 0 := ⟨_, fun _ ↦ rfl⟩
  refine ⟨f, fun v ↦ ?_, fun v hv ↦ ?_⟩
  · by_cases hfix : σ v = v
    · obtain ⟨k, hk⟩ := heven v hfix
      have h₂ : f v = e v / 2 := by rw [hf v, ite_eq_left hfix]
      rw [congrArg f hfix, h₂, hk]
      lia
    · have hfix' : ¬ σ (σ v) = σ v := fun h ↦ hfix ((hσ v).symm.trans h).symm
      rw [hf (σ v), hf v, ite_eq_right hfix', ite_eq_right hfix, hinv v]
      rcases hc₁ v with h | h
      · rw [ite_eq_right fun h' ↦ hfix (hc₂ v h h'), ite_eq_left h, zero_add]
      · by_cases h' : c v
        · exact absurd (hc₂ v h' h) hfix
        · rw [ite_eq_left h, ite_eq_right h', add_zero]
  · rw [hf v, hv]
    simp

namespace FractionalIdeal

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
variable {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
variable {σ : A ≃+* A} {Δ : FractionalIdeal A⁰ F}

/-- For an involution there is no need to distinguish `σ` from `σ⁻¹`: transport moves the order
of a fractional ideal at `v` to its order at `σ(v)`. -/
theorem count_ringEquivOfRingEquiv_of_involutive (hσ : Function.Involutive σ)
    (v : HeightOneSpectrum A) (I : FractionalIdeal A⁰ F) :
    count F v (ringEquivOfRingEquiv F F σ I) = count F (v.map σ) I := by
  rw [count_ringEquivOfRingEquiv,
    show σ.symm = σ from RingEquiv.ext fun x ↦ σ.symm_apply_eq.2 (hσ x).symm]

/-- **A `σ`-invariant fractional ideal that is even at the `σ`-fixed primes is a Hermitian
square.** For a ring involution `σ` of a Dedekind domain `A` and a nonzero fractional ideal `Δ`
with `σ(Δ) = Δ` whose order at every prime fixed by `σ` is even, there is a nonzero fractional
ideal `I` with `σ(I) * I = Δ`.

The hypotheses are also necessary: see `exists_ringEquivOfRingEquiv_mul_eq_iff`. -/
theorem exists_ringEquivOfRingEquiv_mul_eq (hσ : Function.Involutive σ) (hΔ : Δ ≠ 0)
    (hinv : ringEquivOfRingEquiv F F σ Δ = Δ)
    (heven : ∀ v : HeightOneSpectrum A, v.map σ = v → Even (count F v Δ)) :
    ∃ I : FractionalIdeal A⁰ F, I ≠ 0 ∧ ringEquivOfRingEquiv F F σ I * I = Δ := by
  -- the orders of `Δ` are constant on the orbits of `σ`, so they can be halved
  have hcount : ∀ v : HeightOneSpectrum A, count F (v.map σ) Δ = count F v Δ := by
    intro v
    conv_rhs => rw [← hinv]
    rw [count_ringEquivOfRingEquiv_of_involutive hσ]
  obtain ⟨f, hf, hf0⟩ :=
    exists_add_comp_eq (HeightOneSpectrum.map_involutive hσ) (fun v ↦ count F v Δ) hcount heven
  -- the fractional ideal with those halved orders
  have hfin : ∀ᶠ v : HeightOneSpectrum A in Filter.cofinite, f v = 0 := by
    filter_upwards [finite_factors (K := F) Δ] with v hv using hf0 v hv
  obtain ⟨S, hS⟩ : ∃ S : Finset (HeightOneSpectrum A), ∀ v, f v ≠ 0 → v ∈ S :=
    ⟨(Filter.eventually_cofinite.1 hfin).toFinset, fun _ hv ↦ (Set.Finite.mem_toFinset _).2 hv⟩
  have hI0 : (∏ᶠ v : HeightOneSpectrum A, (v.asIdeal : FractionalIdeal A⁰ F) ^ f v) ≠ 0 := by
    have hsub : (Function.mulSupport fun v : HeightOneSpectrum A ↦
        (v.asIdeal : FractionalIdeal A⁰ F) ^ f v) ⊆ S :=
      fun v hv ↦ hS v fun h0 ↦ hv (by simp only [h0, zpow_zero])
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    exact Finset.prod_ne_zero_iff.2 fun v _ ↦ zpow_ne_zero _ (coeIdeal_ne_zero.2 v.ne_bot)
  have hcountI : ∀ v : HeightOneSpectrum A,
      count F v (∏ᶠ w : HeightOneSpectrum A, (w.asIdeal : FractionalIdeal A⁰ F) ^ f w) = f v :=
    fun v ↦ count_finprod F v f hfin
  refine ⟨_, hI0, eq_of_forall_count_eq F
    (mul_ne_zero (EmbeddingLike.map_ne_zero_iff.2 hI0) hI0) hΔ fun v ↦ ?_⟩
  rw [count_mul F v (EmbeddingLike.map_ne_zero_iff.2 hI0) hI0,
    count_ringEquivOfRingEquiv_of_involutive hσ, hcountI, hcountI, hf v]

/-- **Hermitian squares of fractional ideals.** For a ring involution `σ` of a Dedekind domain
`A`, a nonzero fractional ideal `Δ` is of the form `σ(I) * I` exactly when it is `σ`-invariant
and its order at every `σ`-fixed prime is even. -/
theorem exists_ringEquivOfRingEquiv_mul_eq_iff (hσ : Function.Involutive σ) (hΔ : Δ ≠ 0) :
    (∃ I : FractionalIdeal A⁰ F, I ≠ 0 ∧ ringEquivOfRingEquiv F F σ I * I = Δ) ↔
      ringEquivOfRingEquiv F F σ Δ = Δ ∧
        ∀ v : HeightOneSpectrum A, v.map σ = v → Even (count F v Δ) := by
  refine ⟨?_, fun h ↦ exists_ringEquivOfRingEquiv_mul_eq hσ hΔ h.1 h.2⟩
  rintro ⟨I, hI, rfl⟩
  refine ⟨by rw [map_mul, ringEquivOfRingEquiv_involutive F hσ I, mul_comm], fun v hv ↦ ?_⟩
  rw [count_mul F v (EmbeddingLike.map_ne_zero_iff.2 hI) hI,
    count_ringEquivOfRingEquiv_of_involutive hσ, hv]
  exact ⟨count F v I, rfl⟩

end FractionalIdeal
