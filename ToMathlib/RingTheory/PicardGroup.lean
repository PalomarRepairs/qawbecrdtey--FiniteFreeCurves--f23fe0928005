module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

/-!
# Two criteria for invertibility

Destined for `Mathlib/RingTheory/PicardGroup.lean`, which already reaches
`Mathlib/RingTheory/Nakayama.lean`, `Mathlib/RingTheory/Localization/FractionRing.lean` and
`Mathlib/RingTheory/Ideal/Maximal.lean`; the merge costs one import of
`Mathlib/RingTheory/Artinian/Module.lean` (for `IsArtinianRing.of_finite` and the finiteness of the
maximal spectrum of an Artinian ring), which does not import it back.

* `Module.Invertible.finrank_eq_finrank`: **an invertible module over a finite-dimensional algebra
  has the dimension of the algebra**. The algebra is Artinian, hence semilocal, hence has trivial
  Picard group (Mathlib), so the module is free of rank one over it.
* `Ideal.invertible_of_forall_exists_le_span_singleton_sup_mul`: **a finitely generated nonzero
  ideal of a domain whose fibre at every maximal ideal is cyclic is invertible** — the elementary
  form of "an ideal that is locally principal is invertible". Nakayama's lemma at a maximal ideal
  `𝔫` gives `r ≡ 1 mod 𝔫` with `r I ⊆ (f)`, so `r = f · (r / f)` lies in `I · I⁻¹`; as this holds
  at every maximal ideal, `I · I⁻¹` is the unit ideal, and Mathlib's `Submodule.tensorInvEquiv`
  makes `I` invertible as a module.
-/

open TensorProduct

namespace Module.Invertible

/-- **An invertible module over a finite-dimensional algebra has the dimension of the algebra.** -/
theorem finrank_eq_finrank (κ T L : Type*) [Field κ] [CommRing T] [Algebra κ T]
    [FiniteDimensional κ T] [AddCommGroup L] [Module κ L] [Module T L] [IsScalarTower κ T L]
    [Module.Invertible T L] : Module.finrank κ L = Module.finrank κ T := by
  have := IsArtinianRing.of_finite κ T
  obtain ⟨e⟩ := (free_iff_linearEquiv (R := T) (M := L)).1 inferInstance
  exact (e.restrictScalars κ).finrank_eq

end Module.Invertible

open scoped Pointwise in
/-- **A finitely generated nonzero ideal of a domain whose fibre `I ⧸ 𝔫 I` at every maximal ideal
`𝔫 ⊇ I` is cyclic is invertible.** (At a maximal ideal not containing `I` the fibre is cyclic
automatically.) -/
theorem Ideal.invertible_of_forall_exists_le_span_singleton_sup_mul {S : Type*} [CommRing S]
    [IsDomain S] {I : Ideal S} (hI : I.FG) (hI0 : I ≠ ⊥)
    (H : ∀ 𝔫 : Ideal S, 𝔫.IsMaximal → I ≤ 𝔫 → ∃ f ∈ I, I ≤ Ideal.span {f} ⊔ 𝔫 * I) :
    Module.Invertible S I := by
  classical
  set K := FractionRing S
  have hinj : Function.Injective (Algebra.linearMap S K) := IsFractionRing.injective S K
  set I' : Submodule S K := Submodule.map (Algebra.linearMap S K) I with hI'
  -- it suffices that `I'` is a unit in the monoid of `S`-submodules of `K`
  suffices hunit : IsUnit I' by
    have : Module.Invertible S hunit.unit := inferInstance
    exact this.congr (Submodule.equivMapOfInjective _ hinj I).symm
  rw [isUnit_iff_exists_inv]
  refine ⟨1 / I', le_antisymm Submodule.mul_one_div_le_one ?_⟩
  rw [Submodule.one_le]
  -- the elements of `S` landing in `I' * (1 / I')` form an ideal, which is the unit ideal
  set 𝔞 : Ideal S := (I' * (1 / I')).comap (Algebra.linearMap S K) with h𝔞
  suffices h : 𝔞 = ⊤ by
    have h1 : (1 : S) ∈ 𝔞 := h ▸ Submodule.mem_top
    simpa [h𝔞] using h1
  by_contra h𝔞top
  obtain ⟨𝔫, h𝔫, h𝔞𝔫⟩ := Ideal.exists_le_maximal 𝔞 h𝔞top
  -- a generator of `I` modulo `𝔫 I`
  obtain ⟨f, hfI, hf⟩ : ∃ f ∈ I, I ≤ Ideal.span {f} ⊔ 𝔫 * I := by
    by_cases hI𝔫 : I ≤ 𝔫
    · exact H 𝔫 h𝔫 hI𝔫
    · obtain ⟨f, hfI, hf𝔫⟩ := IsConcreteLE.not_le_iff_exists.1 hI𝔫
      obtain ⟨y, i, hi, hyi⟩ := h𝔫.exists_inv hf𝔫
      refine ⟨f, hfI, fun g hg ↦ ?_⟩
      have : g = y * g * f + i * g := by
        calc g = (y * f + i) * g := by rw [hyi, one_mul]
          _ = y * g * f + i * g := by ring
      rw [this]
      exact Submodule.add_mem_sup (Ideal.mem_span_singleton'.2 ⟨y * g, rfl⟩)
        (Ideal.mul_mem_mul hi hg)
  -- Nakayama: some `r ≡ 1 mod 𝔫` has `r I ⊆ (f)`
  obtain ⟨r, hr1, hrI⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := 𝔫)
    (N := Ideal.span {f}) (N' := I) (P := I) hI le_rfl hf
  have hr𝔫 : r ∉ 𝔫 := fun hr ↦
    h𝔫.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using 𝔫.sub_mem hr hr1))
  have hrg : ∀ g ∈ I, ∃ b, b * f = r * g := fun g hg ↦
    Ideal.mem_span_singleton'.1 (hrI (Submodule.smul_mem_pointwise_smul g r I hg))
  have hf0 : f ≠ 0 := by
    rintro rfl
    refine hI0 ((Submodule.eq_bot_iff _).2 fun g hg ↦ ?_)
    obtain ⟨b, hb⟩ := hrg g hg
    rw [mul_zero] at hb
    exact (mul_eq_zero.1 hb.symm).resolve_left fun h ↦ hr𝔫 (h ▸ 𝔫.zero_mem)
  -- so `r = f · (r / f)` lies in `I' * (1 / I')`, i.e. `r ∈ 𝔞 ≤ 𝔫`
  refine hr𝔫 (h𝔞𝔫 ?_)
  have hf0' : algebraMap S K f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S K)).2 hf0
  rw [h𝔞, Submodule.mem_comap, Algebra.linearMap_apply,
    ← mul_div_cancel₀ (algebraMap S K r) hf0']
  refine Submodule.mul_mem_mul (Submodule.mem_map_of_mem hfI) ?_
  rw [Submodule.mem_div_iff_forall_mul_mem]
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨b, hb⟩ := hrg g hg
  refine Submodule.mem_one.2 ⟨b, ?_⟩
  rw [Algebra.linearMap_apply, div_mul_eq_mul_div, eq_div_iff hf0', ← map_mul, ← map_mul, hb,
    mul_comm]
