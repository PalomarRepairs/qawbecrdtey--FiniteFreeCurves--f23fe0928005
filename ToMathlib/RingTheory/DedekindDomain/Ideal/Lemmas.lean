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

Also here, from the same Mathlib file's `Ideal.eq_prime_pow_of_succ_lt_of_le`:
`Ideal.span_singleton_sup_sq_eq_of_notMem` (with its existence form
`Ideal.exists_span_singleton_sup_sq_eq`), **the cotangent space of a Dedekind domain at a nonzero
prime is a line**: `P = (π) + P ^ 2` for any `π ∈ P ∖ P ^ 2`, whence
`Ideal.pow_le_span_singleton_pow_sup_pow_succ`, `P ^ e ⊆ (π ^ e) + P ^ (e + 1)`; and, from the
same file's
`HeightOneSpectrum.inf_pow_eq_prod`, `IsDedekindDomain.HeightOneSpectrum.mem_prod_pow_iff`:
membership in a product of powers of height-one primes, the primes possibly repeated, is tested
one prime at a time, the exponents of a repeated prime adding up.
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

/-- **The cotangent space of a Dedekind domain at a nonzero prime is a line**: for
`π ∈ P ∖ P ^ 2` the ideal `(π) + P ^ 2` lies strictly between `P ^ 2` and `P`, hence equals `P`. -/
theorem Ideal.span_singleton_sup_sq_eq_of_notMem {A : Type*} [CommRing A] [IsDedekindDomain A]
    {P : Ideal A} [hP : P.IsPrime] (hP0 : P ≠ ⊥) {π : A} (hπ : π ∈ P) (hπ2 : π ∉ P ^ 2) :
    Ideal.span {π} ⊔ P ^ 2 = P := by
  have hlt : P ^ (1 + 1) < Ideal.span {π} ⊔ P ^ 2 :=
    lt_of_le_of_ne le_sup_right fun h ↦
      hπ2 (h ▸ Submodule.mem_sup_left (Ideal.mem_span_singleton_self π))
  have hle : Ideal.span {π} ⊔ P ^ 2 ≤ P ^ 1 := by
    rw [pow_one]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).2 hπ) (Ideal.pow_le_self two_ne_zero)
  simpa using Ideal.eq_prime_pow_of_succ_lt_of_le hP0 hlt hle

theorem Ideal.exists_span_singleton_sup_sq_eq {A : Type*} [CommRing A] [IsDedekindDomain A]
    {P : Ideal A} [hP : P.IsPrime] (hP0 : P ≠ ⊥) : ∃ π ∈ P, Ideal.span {π} ⊔ P ^ 2 = P := by
  obtain ⟨π, hπ, hπ2⟩ := P.exists_mem_pow_notMem_pow_succ hP0 hP.ne_top 1
  rw [pow_one] at hπ
  exact ⟨π, hπ, Ideal.span_singleton_sup_sq_eq_of_notMem hP0 hπ hπ2⟩

/-- **The powers of a prime whose cotangent space is spanned by `π`** are spanned by `π ^ e`
modulo the next power: `P ^ e ⊆ (π ^ e) + P ^ (e + 1)` when `P = (π) + P ^ 2`. -/
theorem Ideal.pow_le_span_singleton_pow_sup_pow_succ {A : Type*} [CommRing A] {P : Ideal A}
    {π : A} (h : Ideal.span {π} ⊔ P ^ 2 = P) (e : ℕ) :
    P ^ e ≤ Ideal.span {π ^ e} ⊔ P ^ (e + 1) := by
  have hπ : π ∈ P := h ▸ Submodule.mem_sup_left (Ideal.mem_span_singleton_self π)
  have hP2 : P ≤ Ideal.span {π} ⊔ P ^ 2 := h.ge
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Ideal.mul_le]
    intro r hr t ht
    obtain ⟨u, hu, m, hm, rfl⟩ := Submodule.mem_sup.1 (ih hr)
    obtain ⟨v, hv, n, hn, htv⟩ := Submodule.mem_sup.1 (hP2 ht)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hu
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hv
    have hsplit : (a * π ^ e + m) * t =
        (a * b) * π ^ (e + 1) + (a * π ^ e * n + m * t) := by
      rw [← htv]; ring
    rw [hsplit]
    refine Submodule.add_mem_sup (Ideal.mem_span_singleton'.2 ⟨a * b, rfl⟩) (add_mem ?_ ?_)
    · rw [show e + 1 + 1 = e + 2 by rfl, pow_add]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hπ e)) hn
    · rw [pow_succ]
      exact Ideal.mul_mem_mul hm ht

/-- **Membership in a product of powers of height-one primes**, the primes possibly repeated, is
tested one prime at a time, with the exponents of the repeated primes added up: the product is the
intersection of the powers of the distinct primes. -/
theorem IsDedekindDomain.HeightOneSpectrum.mem_prod_pow_iff {A : Type*} [CommRing A]
    [IsDedekindDomain A] [DecidableEq (IsDedekindDomain.HeightOneSpectrum A)] {ι : Type*}
    (s : Finset ι) (v : ι → IsDedekindDomain.HeightOneSpectrum A) (e : ι → ℕ) (x : A) :
    x ∈ ∏ i ∈ s, (v i).asIdeal ^ e i ↔
      ∀ w : IsDedekindDomain.HeightOneSpectrum A, x ∈ w.asIdeal ^ ∑ i ∈ s with v i = w, e i := by
  -- regroup the product over the distinct primes
  have h : ∏ i ∈ s, (v i).asIdeal ^ e i =
      ∏ w ∈ s.image v, w.asIdeal ^ ∑ i ∈ s with v i = w, e i := by
    rw [← Finset.prod_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem v hi)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
  have hinf := IsDedekindDomain.HeightOneSpectrum.inf_pow_eq_prod (s.image v)
    (fun w ↦ ∑ i ∈ s with v i = w, e i) id fun _ _ _ _ hne ↦ hne
  simp only [id] at hinf
  rw [h, ← hinf, Finset.inf_eq_iInf]
  simp only [Submodule.mem_iInf]
  refine ⟨fun h w ↦ ?_, fun h w _ ↦ h w⟩
  by_cases hw : w ∈ s.image v
  · exact h w hw
  · have : (s.filter fun i ↦ v i = w) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i hi hiw ↦ hw (hiw ▸ Finset.mem_image_of_mem v hi)
    rw [this, Finset.sum_empty, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
