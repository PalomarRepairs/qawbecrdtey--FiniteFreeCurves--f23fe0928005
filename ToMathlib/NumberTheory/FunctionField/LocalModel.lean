module

public import ToMathlib.NumberTheory.FunctionField.Rigidity
public import ToMathlib.RingTheory.TensorProduct.UniversalSection
public import ToMathlib.RingTheory.Kaehler.DualNumber

@[expose] public section

/-!
# The local model of the incidence at the good point, and its rigidity

Destined for a new file `Mathlib/NumberTheory/FunctionField/LocalModel.lean`, above
`Mathlib/NumberTheory/FunctionField/Rigidity.lean`,
`Mathlib/RingTheory/TensorProduct/UniversalSection.lean` and
`Mathlib/RingTheory/Kaehler/DualNumber.lean`. Being a new file it costs no import of an existing
one.

The incidence `nB + R ∼ A ∼ R + D` of the count, near its good point `(b₀, r₀, d₀)`, is the
zero locus in the local model `S'[Xⱼ, X'ⱼ]` of the incidence ideal of two universal sections
`∑ Xⱼ βⱼ`, `∑ X'ⱼ βⱼ` of `L(A)`, normalised by two functionals
(`Algebra.TensorProduct.incidenceIdeal`), where `S'` is a neighbourhood of the good point in the
chart `D₊(t)^{g+g+ng}` on which the two universal divisors are free. This file proves that the
incidence is **rigid** at the good point: every first-order point of it over the good point that
is constant on the `d₀`-coordinates is the constant point
(`FunctionField.local_model_rigidity`). That is the cotangent-space input of the dominance
criterion, `injective_algebraMap_of_subsingleton_residueField_tensorProduct_kaehler`, through
`subsingleton_residueField_tensorProduct_kaehler_of_forall_algHom_eq`.
-/

open TensorProduct FunctionField Algebra.TensorProduct
open scoped DualNumber

namespace FunctionField

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]
  [CharZero k] [IsAlgClosed k] {A : Divisor k F} (hA : 0 < Divisor.deg A)

include hA in
/-- **The rigidity of the local model at the good point.** In the local model over any `k`-algebra
`S'` carrying the coordinate points `x'ᵢ : O → S'` of the chart ring `O` of `D₊(t)`, a `k`-point
`w'` of `S'` at the good point `(b₀, r₀, d₀)`, and bases of the two universal divisors, consider
the polynomial ring `S'[Xⱼ, X'ⱼ]` with its incidence ideal, at the `k`-point `z₀` of coordinates
the sections `1` and `f₀`. A first-order point `ζ` of the incidence over `z₀` that is constant on
the `d₀`-coordinates is constant: on every coordinate point of `O`, and on every variable. The
σ-lemma turns `ζ` into a derivation `δ` of `O` with the two vanishing conditions of
`FunctionField.rigidity`, which makes the tangent vectors vanish and the first-order variations
`η`, `η'` of the two sections constant multiples of them; the two normalisations `λ₁(η) = 0`,
`λ₂(η') = 0` then make them zero. -/
theorem local_model_rigidity {n g : ℕ} (hn : n ≠ 0)
    {b₀ r₀ : Fin g → Place k F} (hb₀ : Function.Injective b₀) (hr₀ : Function.Injective r₀)
    (hbr : ∀ i j, b₀ i ≠ r₀ j) (hℓB : riemannRochDim k (sumPlaces b₀) = 1)
    (hℓR : riemannRochDim k (sumPlaces r₀) = 1)
    (hAeq : A = n • sumPlaces b₀ + sumPlaces r₀)
    {f₀ : F} (hf₀ : f₀ ≠ 0) (hf₀b : ∀ i, (b₀ i).ord f₀ = -n) (hf₀r : ∀ j, (r₀ j).ord f₀ = 0)
    (hf₀A : f₀ ∈ riemannRochSpace k A)
    {d₀ : Fin (n * g) → Place k F} (hd₀ : sumPlaces d₀ = n • sumPlaces b₀ + divisor k f₀)
    {t : F} (ht : t ∈ riemannRochSpace k A) (ht0 : t ≠ 0)
    (hw₀ : ∀ i, (Fin.append (Fin.append b₀ r₀) d₀ i).ord t +
      A (Fin.append (Fin.append b₀ r₀) d₀ i) = 0)
    {S' : Type u} [CommRing S'] [Algebra k S']
    (x' : Fin (g + g + n * g) → (regularAway k A t →ₐ[k] S')) (w' : S' →ₐ[k] k)
    (hw' : ∀ i, w'.comp (x' i) = pointAt t (hw₀ i))
    {τ : Type} [Fintype τ] (β : Module.Basis τ k (riemannRochSpace k A))
    (lam₁ lam₂ : Module.Dual k (riemannRochSpace k A)) (h1A : (1 : F) ∈ riemannRochSpace k A)
    (hlam₁ : lam₁ ⟨1, h1A⟩ = 1) (hlam₂ : lam₂ ⟨f₀, hf₀A⟩ = 1) {m₁ m₂ : ℕ}
    (b₁ : Module.Basis (Fin m₁) S' ((S' ⊗[k] regularAway k A t) ⧸
      ∏ i, pointIdeal (x' i) ^ incidenceMult₁ n g i))
    (b₂ : Module.Basis (Fin m₂) S' ((S' ⊗[k] regularAway k A t) ⧸
      ∏ i, pointIdeal (x' i) ^ incidenceMult₂ n g i))
    (c₀ : τ ⊕ τ → k) (hc₁ : ∀ j, c₀ (Sum.inl j) = β.repr ⟨1, h1A⟩ j)
    (hc₂ : ∀ j, c₀ (Sum.inr j) = β.repr ⟨f₀, hf₀A⟩ j)
    (ζ : MvPolynomial (τ ⊕ τ) S' →ₐ[k] k[ε])
    (hζI : incidenceIdeal x' (sectionToRegularAway t ht ht0) β (incidenceMult₁ n g)
      (incidenceMult₂ n g) Sum.inl Sum.inr b₁ b₂ lam₁ lam₂ ≤ RingHom.ker ζ)
    (hζfst : (TrivSqZeroExt.fstHom k k k).comp ζ = MvPolynomial.aevalTower w' c₀)
    (hζd : ∀ l, ζ.comp (polyPoint x' (Fin.natAdd (g + g) l)) =
      (Algebra.ofId k k[ε]).comp (w'.comp (x' (Fin.natAdd (g + g) l)))) :
    (∀ i, ζ.comp (polyPoint x' i) = (Algebra.ofId k k[ε]).comp (w'.comp (x' i))) ∧
      ∀ v, ζ (MvPolynomial.X v) = algebraMap k k[ε] (c₀ v) := by
  classical
  set φ := sectionToRegularAway t ht ht0 with hφ
  set z₀ := MvPolynomial.aevalTower w' c₀ with hz₀
  set pt : Fin (g + g + n * g) → (regularAway k A t →ₐ[k] k) := fun i ↦ w'.comp (x' i) with hpt
  set xε : Fin (g + g + n * g) → (regularAway k A t →ₐ[k] k[ε]) := fun i ↦ ζ.comp (polyPoint x' i)
    with hxε
  have hz₀S : ∀ (i : Fin (g + g + n * g)) (a : regularAway k A t),
      z₀ (polyPoint x' i a) = pt i a := fun i a ↦ by
    simp only [hz₀, hpt, polyPoint, AlgHom.comp_apply, MvPolynomial.aevalTower_toAlgHom]
  have hxεfst : ∀ i, (TrivSqZeroExt.fstHom k k k).comp (xε i) = pt i := fun i ↦ by
    refine AlgHom.ext fun a ↦ ?_
    rw [← hz₀S, hxε]
    exact AlgHom.congr_fun hζfst (polyPoint x' i a)
  have hproj : Module.Projective (regularAway k A t) Ω[regularAway k A t⁄k] :=
    projective_kaehler_regularAway hA t
  -- the places of the points
  have hpt_place : ∀ i, pointPlace hA t (pt i) = Fin.append (Fin.append b₀ r₀) d₀ i := fun i ↦ by
    rw [hpt]; simp only; rw [hw' i]; exact pointPlace_pointAt hA t _
  have hdb := notMem_range_of_ord_eq_neg hb₀ hf₀b hd₀
  have hdr := notMem_range_of_ord_eq_zero hbr hf₀r hd₀
  -- coinciding points carry the same first-order point
  have hcons : ∀ i i', pt i = pt i' → xε i = xε i' := fun i i' h ↦ by
    have hw : Fin.append (Fin.append b₀ r₀) d₀ i = Fin.append (Fin.append b₀ r₀) d₀ i' := by
      rw [← hpt_place, ← hpt_place, h]
    rcases append_eq_append_cases hb₀ hr₀ hbr hdb hdr hw with rfl | ⟨l, l', rfl, rfl⟩
    · rfl
    · simp only [hxε]
      rw [hζd l, hζd l']
      change (Algebra.ofId k k[ε]).comp (pt _) = (Algebra.ofId k k[ε]).comp (pt _)
      rw [h]
  obtain ⟨δ, hδ⟩ := DualNumber.exists_derivation_forall_eq_inl_add_inr_of_forall_eq pt xε hxεfst
    hcons
  -- the memberships and normalisations from the incidence ideal
  obtain ⟨⟨M₁, L₁⟩, ⟨M₂, L₂⟩⟩ := (incidenceIdeal_le_ker_iff _ _ _ _ _ _ _ _ _ _ _ ζ).1 hζI
  rw [sum_apply_X_tmul_eq_of_fstHom_comp_eq φ β Sum.inl hζfst] at M₁
  rw [sum_apply_X_tmul_eq_of_fstHom_comp_eq φ β Sum.inr hζfst] at M₂
  have hv₁ : (∑ j, z₀ (MvPolynomial.X (Sum.inl j)) • β j) = ⟨1, h1A⟩ := by
    simp only [hz₀, MvPolynomial.aevalTower_X, hc₁]; exact β.sum_repr _
  have hv₂ : (∑ j, z₀ (MvPolynomial.X (Sum.inr j)) • β j) = ⟨f₀, hf₀A⟩ := by
    simp only [hz₀, MvPolynomial.aevalTower_X, hc₂]; exact β.sum_repr _
  rw [hv₁] at M₁
  rw [hv₂] at M₂
  set η₁ : riemannRochSpace k A := ∑ j, (ζ (MvPolynomial.X (Sum.inl j))).snd • β j with hη₁
  set η₂ : riemannRochSpace k A := ∑ j, (ζ (MvPolynomial.X (Sum.inr j))).snd • β j with hη₂
  -- the σ-lemma
  have hσ₁ := ((one_tmul_add_eps_tmul_mem_prod_pow_pointIdeal_iff Finset.univ pt δ xε hδ
    (incidenceMult₁ n g) (φ ⟨1, h1A⟩) (φ η₁)).1 M₁).2
  have hσ₂ := ((one_tmul_add_eps_tmul_mem_prod_pow_pointIdeal_iff Finset.univ pt δ xε hδ
    (incidenceMult₂ n g) (φ ⟨f₀, hf₀A⟩) (φ η₂)).1 M₂).2
  -- read as vanishing orders at the places of the good point
  have hsum₁ : ∑ i, Finsupp.single (pointPlace hA t (pt i)) (incidenceMult₁ n g i : ℤ) =
      n • sumPlaces b₀ + sumPlaces r₀ := by
    simp only [hpt_place]; exact sum_single_append_incidenceMult₁ b₀ r₀ d₀
  have hsum₂ : ∑ i, Finsupp.single (pointPlace hA t (pt i)) (incidenceMult₂ n g i : ℤ) =
      sumPlaces r₀ + sumPlaces d₀ := by
    simp only [hpt_place]; exact sum_single_append_incidenceMult₂ b₀ r₀ d₀
  have hord₁ : ∀ p : Place k F, p.ord t + A p = 0 →
      ((φ η₁ + δ (φ ⟨1, h1A⟩) : regularAway k A t) : F) ∈
        p.poleSpace (-((n • sumPlaces b₀ + sumPlaces r₀) p)) :=
    fun p hp ↦ by rw [← hsum₁]; exact mem_poleSpace_of_mem_prod_pow_ker hA t pt _ hσ₁ hp
  have hord₂ : ∀ p : Place k F, p.ord t + A p = 0 →
      ((φ η₂ + δ (φ ⟨f₀, hf₀A⟩) : regularAway k A t) : F) ∈
        p.poleSpace (-((sumPlaces r₀ + sumPlaces d₀) p)) :=
    fun p hp ↦ by rw [← hsum₂]; exact mem_poleSpace_of_mem_prod_pow_ker hA t pt _ hσ₂ hp
  -- the places of the good point, one block at a time
  have htb : ∀ i, (b₀ i).ord t + A (b₀ i) = 0 := fun i ↦ by
    have := hw₀ (Fin.castAdd (n * g) (Fin.castAdd g i))
    simp only [Fin.append_left] at this; exact this
  have htr : ∀ j, (r₀ j).ord t + A (r₀ j) = 0 := fun j ↦ by
    have := hw₀ (Fin.castAdd (n * g) (Fin.natAdd g j))
    simp only [Fin.append_left, Fin.append_right] at this; exact this
  have htd : ∀ l, (d₀ l).ord t + A (d₀ l) = 0 := fun l ↦ by
    have := hw₀ (Fin.natAdd (g + g) l)
    simp only [Fin.append_right] at this; exact this
  have hcoe₁ : ((φ η₁ + δ (φ ⟨1, h1A⟩) : regularAway k A t) : F) =
      (η₁ : F) / t + δ (φ ⟨1, h1A⟩) := by
    rw [Subalgebra.coe_add, hφ, coe_sectionToRegularAway]
  have hcoe₂ : ((φ η₂ + δ (φ ⟨f₀, hf₀A⟩) : regularAway k A t) : F) =
      (η₂ : F) / t + δ (φ ⟨f₀, hf₀A⟩) := by
    rw [Subalgebra.coe_add, hφ, coe_sectionToRegularAway]
  have hAb : ∀ i, (n • sumPlaces b₀ + sumPlaces r₀) (b₀ i) = n := fun i ↦ by
    rw [Finsupp.add_apply, Finsupp.smul_apply, sumPlaces_apply_of_injective hb₀,
      sumPlaces_apply_of_notMem (by rintro ⟨j, hj⟩; exact hbr i j hj.symm)]
    simp
  have hAr : ∀ j, (n • sumPlaces b₀ + sumPlaces r₀) (r₀ j) = 1 := fun j ↦ by
    rw [Finsupp.add_apply, Finsupp.smul_apply, sumPlaces_apply_of_injective hr₀,
      sumPlaces_apply_of_notMem (by rintro ⟨i, hi⟩; exact hbr i j hi)]
    simp
  have hRr : ∀ j, (sumPlaces r₀ + sumPlaces d₀) (r₀ j) = 1 := fun j ↦ by
    rw [Finsupp.add_apply, sumPlaces_apply_of_injective hr₀,
      sumPlaces_apply_of_notMem (by rintro ⟨l, hl⟩; exact hdr l ⟨j, hl.symm⟩)]
    simp
  have hRd : ∀ l, (sumPlaces r₀ + sumPlaces d₀) (d₀ l) =
      (n • sumPlaces b₀ + divisor k f₀) (d₀ l) := fun l ↦ by
    rw [Finsupp.add_apply, sumPlaces_apply_of_notMem (hdr l), hd₀, zero_add]
  -- the rigidity
  have hd₀' : ∀ l a, pointAt t (htd l) (δ a) = 0 := fun l a ↦ by
    have h1 := hδ (Fin.natAdd (g + g) l) a
    have h2 := AlgHom.congr_fun (hζd l) a
    rw [hxε] at h1
    simp only at h1 h2
    rw [h1] at h2
    simp only [AlgHom.comp_apply, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl] at h2
    have := congrArg TrivSqZeroExt.snd h2
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      at this
    rw [← this, hpt]
    simp only
    rw [hw' (Fin.natAdd (g + g) l), pointAt_congr t
      (show Fin.append (Fin.append b₀ r₀) d₀ (Fin.natAdd (g + g) l) = d₀ l by
      simp only [Fin.append_right])]
  obtain ⟨hτb, hτr, ⟨c, hc⟩, ⟨c', hc'⟩⟩ := rigidity hA hn hb₀ hr₀ hbr hℓB hℓR hAeq hf₀ hf₀b hf₀r
    hd₀ ht0 htb htr htd δ η₁.2 η₂.2 (s₁ := φ ⟨1, h1A⟩) (u := φ ⟨f₀, hf₀A⟩)
    (by rw [hφ, coe_sectionToRegularAway]) (by rw [hφ, coe_sectionToRegularAway])
    (fun i ↦ by have := hord₁ _ (htb i); rwa [hcoe₁, hAb] at this)
    (fun j ↦ by have := hord₁ _ (htr j); rwa [hcoe₁, hAr] at this)
    (fun j ↦ by have := hord₂ _ (htr j); rwa [hcoe₂, hRr] at this)
    (fun l ↦ by have := hord₂ _ (htd l); rwa [hcoe₂, hRd] at this) hd₀'
  -- the first-order variations of the sections vanish, by the normalisations
  have hη₁0 : η₁ = 0 := by
    have hL : lam₁ η₁ = 0 := by
      have := congrArg TrivSqZeroExt.snd L₁
      simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one,
        TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl] at this
      rw [hη₁, map_sum]
      simpa [map_smul, smul_eq_mul, mul_comm] using this
    have hη₁c : η₁ = c • ⟨1, h1A⟩ := Subtype.ext (by
      rw [hc, Submodule.coe_smul_of_tower, Algebra.smul_def, mul_one])
    rw [hη₁c, map_smul, hlam₁, smul_eq_mul, mul_one] at hL
    rw [hη₁c, hL, zero_smul]
  have hη₂0 : η₂ = 0 := by
    have hL : lam₂ η₂ = 0 := by
      have := congrArg TrivSqZeroExt.snd L₂
      simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one,
        TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl] at this
      rw [hη₂, map_sum]
      simpa [map_smul, smul_eq_mul, mul_comm] using this
    have hη₂c : η₂ = c' • ⟨f₀, hf₀A⟩ := Subtype.ext (by
      rw [hc', Submodule.coe_smul_of_tower, Algebra.smul_def])
    rw [hη₂c, map_smul, hlam₂, smul_eq_mul, mul_one] at hL
    rw [hη₂c, hL, zero_smul]
  have hsnd : ∀ v, (ζ (MvPolynomial.X v)).snd = 0 := by
    intro v
    rcases v with j | j
    · have := (Fintype.linearIndependent_iff.1 β.linearIndependent) _ hη₁0 j
      exact this
    · have := (Fintype.linearIndependent_iff.1 β.linearIndependent) _ hη₂0 j
      exact this
  refine ⟨fun i ↦ ?_, fun v ↦ ?_⟩
  · -- the tangent vectors at every point vanish
    refine AlgHom.ext fun a ↦ ?_
    have h1 := hδ i a
    rw [hxε] at h1
    simp only at h1
    rw [h1]
    simp only [AlgHom.comp_apply, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]
    have hδa : pointAt t (hw₀ i) (δ a) = 0 := by
      induction i using Fin.addCases with
      | left i₁ =>
        induction i₁ using Fin.addCases with
        | left ib =>
          rw [pointAt_congr t
            (show Fin.append (Fin.append b₀ r₀) d₀ (Fin.castAdd _ (Fin.castAdd _ ib)) = b₀ ib by
              simp only [Fin.append_left])]
          exact hτb ib a
        | right jr =>
          rw [pointAt_congr t
            (show Fin.append (Fin.append b₀ r₀) d₀ (Fin.castAdd _ (Fin.natAdd _ jr)) = r₀ jr by
              simp only [Fin.append_left, Fin.append_right])]
          exact hτr jr a
      | right l =>
        rw [pointAt_congr t
          (show Fin.append (Fin.append b₀ r₀) d₀ (Fin.natAdd _ l) = d₀ l by
            simp only [Fin.append_right])]
        exact hd₀' l a
    have hδa' : pt i (δ a) = 0 := by
      rw [hpt]; simp only; rw [hw' i]; exact hδa
    rw [hδa', TrivSqZeroExt.inr_zero, add_zero]
    rfl
  · -- the variables are constant
    have hfst : (ζ (MvPolynomial.X v)).fst = c₀ v := by
      have h := AlgHom.congr_fun hζfst (MvPolynomial.X v)
      rw [AlgHom.comp_apply] at h
      exact h.trans (MvPolynomial.aevalTower_X _ _ _)
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (ζ (MvPolynomial.X v)), hfst, hsnd,
      TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.algebraMap_eq_inl]

end FunctionField
