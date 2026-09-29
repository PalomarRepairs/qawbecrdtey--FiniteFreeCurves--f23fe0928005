module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

@[expose] public section

/-!
# A finite projective module is free on a basic open set

Destined for `Mathlib/RingTheory/Spectrum/Prime/FreeLocus.lean`, which defines
`Module.rankAtStalk` and already reaches everything the proof uses:
`Mathlib/RingTheory/Localization/Free.lean` (for
`Module.FinitePresentation.exists_free_localizedModule_powers`, a finitely presented module free
at a localization is free at a basic open set),
`Mathlib/RingTheory/LocalProperties/Projective.lean`, `Mathlib/RingTheory/LocalRing/Module.lean`
and `Mathlib/RingTheory/Localization/BaseChange.lean`. The merge therefore costs no import. It
cannot go in `Localization/Free.lean` beside the lemma it extends: `FreeLocus.lean` imports that
file, so the `rankAtStalk` in the statement would close a cycle.

* `Module.exists_notMem_and_free_localizationAway_tensorProduct`: a finite projective module `M`
  over `R` is free of rank `rankAtStalk M p` after base change to `R[1/f]` for some `f ∉ p`, the
  base change written as the tensor product `R[1/f] ⊗[R] M`. This is the statement a local
  computation at the point `p` wants: it replaces `Spec R` by the neighbourhood `D(f)` of `p` on
  which `M` has a basis.
-/

open TensorProduct

/-- **A finite projective module is free on a neighbourhood of every point**: for a prime `p`
there is `f ∉ p` with `R[1/f] ⊗[R] M` free of rank `rankAtStalk M p` over `R[1/f]`. -/
theorem Module.exists_notMem_and_free_localizationAway_tensorProduct {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (p : PrimeSpectrum R) :
    ∃ f ∉ p.asIdeal, Module.Free (Localization.Away f) (Localization.Away f ⊗[R] M) ∧
      Module.finrank (Localization.Away f) (Localization.Away f ⊗[R] M) =
        Module.rankAtStalk M p := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  set Rₚ := Localization.AtPrime p.asIdeal
  set Mₚ := LocalizedModule p.asIdeal.primeCompl M
  set g := LocalizedModule.mkLinearMap p.asIdeal.primeCompl M
  have : Module.Finite Rₚ Mₚ := Module.Finite.of_isLocalizedModule p.asIdeal.primeCompl g
  have : Module.Projective Rₚ Mₚ :=
    Module.projective_of_isLocalizedModule p.asIdeal.primeCompl g
  have : Module.Free Rₚ Mₚ := Module.free_of_flat_of_isLocalRing
  obtain ⟨f, hf, hfree, hrank⟩ :=
    Module.FinitePresentation.exists_free_localizedModule_powers p.asIdeal.primeCompl g Rₚ
  let e : Localization.Away f ⊗[R] M ≃ₗ[Localization.Away f] LocalizedModule.Away f M :=
    (IsLocalizedModule.isBaseChange (Submonoid.powers f) (Localization.Away f)
      (LocalizedModule.mkLinearMap (Submonoid.powers f) M)).equiv
  exact ⟨f, hf, Module.Free.of_equiv e.symm, by rw [e.finrank_eq, hrank]; rfl⟩
