module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

@[expose] public section

/-!
# Transport of height-one primes along a ring isomorphism

`IsDedekindDomain.HeightOneSpectrum A` is the type of nonzero prime ideals of `A`. A ring
isomorphism carries one to another, and the resulting map is an equivalence of spectra.

* `IsDedekindDomain.HeightOneSpectrum.map`: the image `σ(v)` of a height-one prime under a ring
  isomorphism `σ`, and `mapEquiv`, the induced equivalence of the two spectra.
* `IsDedekindDomain.HeightOneSpectrum.map_involutive`: a ring involution of `A` induces an
  involution of its height-one spectrum. Its fixed points are the `σ`-stable primes — for
  complex conjugation on the complexification of a real curve, the primes over the real points.

Nothing here asks for a Dedekind domain: the structure `HeightOneSpectrum A` itself needs only
`[CommRing A]`, and `Ideal.map_isPrime_of_equiv` and `Ideal.map_eq_bot_iff_of_injective`, the two
facts the construction uses, hold over a semiring.

Destined for `Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean`, where `HeightOneSpectrum` is
defined. Those two facts live in `Mathlib/RingTheory/Ideal/Maps.lean`, which that file already
reaches transitively, so the merge costs no import.
-/

namespace IsDedekindDomain.HeightOneSpectrum

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- The image of a height-one prime under a ring isomorphism. -/
@[simps asIdeal]
def map (σ : A ≃+* B) (v : HeightOneSpectrum A) : HeightOneSpectrum B where
  asIdeal := v.asIdeal.map (σ : A →+* B)
  isPrime := Ideal.map_isPrime_of_equiv σ
  ne_bot h := v.ne_bot ((Ideal.map_eq_bot_iff_of_injective σ.injective).1 h)

@[simp]
theorem map_refl (v : HeightOneSpectrum A) : v.map (RingEquiv.refl A) = v := by
  ext1
  rw [map_asIdeal, RingEquiv.coe_ringHom_refl, Ideal.map_id]

@[simp]
theorem map_map (σ : A ≃+* B) (τ : B ≃+* C) (v : HeightOneSpectrum A) :
    (v.map σ).map τ = v.map (σ.trans τ) := by
  ext1
  rw [map_asIdeal, map_asIdeal, map_asIdeal, Ideal.map_map, RingEquiv.coe_ringHom_trans]

@[simp]
theorem map_symm_map (σ : A ≃+* B) (v : HeightOneSpectrum A) : (v.map σ).map σ.symm = v := by
  rw [map_map, RingEquiv.self_trans_symm, map_refl]

@[simp]
theorem map_map_symm (σ : A ≃+* B) (w : HeightOneSpectrum B) : (w.map σ.symm).map σ = w := by
  rw [map_map, RingEquiv.symm_trans_self, map_refl]

/-- A ring isomorphism induces an equivalence between the height-one spectra. -/
@[simps]
def mapEquiv (σ : A ≃+* B) : HeightOneSpectrum A ≃ HeightOneSpectrum B where
  toFun := map σ
  invFun := map σ.symm
  left_inv := map_symm_map σ
  right_inv := map_map_symm σ

/-- Distinct height-one primes have distinct images. -/
theorem map_injective (σ : A ≃+* B) : Function.Injective (map σ) := (mapEquiv σ).injective

/-- A ring involution induces an involution of the height-one spectrum. -/
theorem map_involutive {σ : A ≃+* A} (hσ : Function.Involutive σ) :
    Function.Involutive (map σ) := fun v ↦ by
  rw [map_map, show σ.trans σ = RingEquiv.refl A from RingEquiv.ext hσ, map_refl]

end IsDedekindDomain.HeightOneSpectrum
