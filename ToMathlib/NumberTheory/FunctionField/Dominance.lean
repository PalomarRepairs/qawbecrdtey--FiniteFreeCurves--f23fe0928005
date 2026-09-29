module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ToMathlib.NumberTheory.FunctionField.GeneralDivisor
public import ToMathlib.NumberTheory.FunctionField.LocalModel
public import ToMathlib.RingTheory.KrullDimension.Unramified

@[expose] public section

/-!
# The incidence of the count is dominant: every class of degree `ng` is `n` times a class

Destined for a new file `Mathlib/NumberTheory/FunctionField/Dominance.lean`, above
`Mathlib/NumberTheory/FunctionField/{GeneralDivisor,LocalModel}.lean`,
`Mathlib/RingTheory/KrullDimension/Unramified.lean` and `Mathlib/LinearAlgebra/Dual/Lemmas.lean`.
Being a new file it costs no import of an existing one.

Let `X = Proj R(A)` for `A = nB₀ + R₀`, where `B₀`, `R₀` are the divisors of two families `b₀`,
`r₀` of `g` distinct places with no place in common and `ℓ(B₀) = ℓ(R₀) = 1`, and `n ≥ 2`. The
incidence `nB + R ∼ A ∼ R + D` is a chart-wise closed set of tuples `(b, r, d)` in `X^{g+g+ng}`
(`FunctionField.incidenceLocus`), and the projection `pr : X^{g+g+ng} → X^{ng}` is a closed map.
**This file proves that `pr` reaches every closed point of `X^{ng}`**
(`FunctionField.exists_isIncidence`): for every `ng`-tuple `d` of places there are `b`, `r` with
`nB + R ∼ A ∼ R + D`, whence `D ∼ nB`.

**The argument.** The good point is `(b₀, r₀, d₀)` with `D₀ = nB₀ + div f₀` for the section `f₀`
of `FunctionField.exists_good_section`; the two sections realising the incidence there are `1`
and `f₀`. On a chart `D₊(t)^{g+g+ng} = Spec (O^{⊗(g+g+ng)})` containing the good point, the
incidence is the `k`-points of the ideal of the local model of
`ToMathlib/RingTheory/TensorProduct/UniversalSection.lean`: `2 ℓ(A)` polynomial variables for the
two universal sections, the coordinates of their evaluations on the two universal divisors — made
free by localizing at two elements not vanishing at the good point — and the two affine-chart
normalisations. Three facts about that model at the good point combine:

* **Krull's bound** (`ToMathlib/RingTheory/KrullDimension/Maximal.lean`): the ideal has at most
  `2(ng + g) + 2` generators in a ring of dimension `2g + ng + 2(ng + 1)`, so some component `p`
  of the incidence through the good point has dimension at least `ng`
  (`Algebra.TensorProduct.exists_mem_minimalPrimes_le_and_le_ringKrullDim_quotient_incidenceIdeal`).
* **Rigidity** (`FunctionField.local_model_rigidity`): every `k[ε]`-point of the incidence over the
  good point whose `d`-coordinates are constant is constant — so the relative cotangent space of
  `p` over the ring `O^{⊗ng}` of the `d`-coordinates vanishes at the good point
  (`subsingleton_residueField_tensorProduct_kaehler_of_forall_algHom_eq`).
* **Dominance from one point** (`ToMathlib/RingTheory/KrullDimension/Unramified.lean`): a
  vanishing cotangent space at one point of a component of dimension at least that of the target
  makes `O^{⊗ng} → R'/p` injective, i.e. the component dominates `D₊(t)^{ng}`
  (`FunctionField.exists_mem_minimalPrimes_incidenceIdeal_and_comap_eq_bot`).

The rest is transport: the zero locus of `p` in the chart lies in the closure of the incidence
(`FunctionField.image_zeroLocus_subset_closure_tuplePoints`, the zero locus being the closure of
its `k`-points in a Jacobson space), its image under `pr` contains the generic point of the chart
`D₊(t)^{ng}` (`FunctionField.chartPowLeft_bot_mem_image_closure_tuplePoints`), the image of the
closure is closed, and every point of the chart lies in the closure of its generic point
(`FunctionField.mem_closure_chartPowLeft_bot`). For a given `d`, the chart is chosen so that its
closed point lies in it, by a section `t` of `A` vanishing at none of the places in play, and
`FunctionField.exists_mem_tuplePoints_of_mem_image_closure` produces the point of the incidence
above it. **No irreducibility of `X^{ng}` is needed**: the chart is chosen after `d`.
-/

open TensorProduct Algebra.TensorProduct CategoryTheory MonoidalCategory
  CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped DualNumber

namespace FunctionField

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]
  [CharZero k] [IsAlgClosed k] {A : Divisor k F} (hA : 2 * genus k F + 1 ≤ Divisor.deg A)

/-- The polynomial ring of the local model over `S'`: one variable for each coordinate of each
of the two universal sections in a basis of `L(A)`. -/
local notation "ModelRing[" S' "]" =>
  MvPolynomial (Fin (Module.finrank k (riemannRochSpace k A)) ⊕
    Fin (Module.finrank k (riemannRochSpace k A))) S'

/-! ### The `k`-points of the local model are on the incidence -/

/-- The `k`-points of the local model over the good point lie on the incidence: a `k`-point of
the incidence ideal gives the two vanishing conditions. -/
theorem pointPlaces_mem_incidenceLocus_of_incidenceIdeal_le_ker {t : F}
    (ht : t ∈ riemannRochSpace k A) (ht0 : t ≠ 0) {n g : ℕ}
    {S' : Type u} [CommRing S'] [Algebra k S']
    (x' : Fin (g + g + n * g) → (regularAway k A t →ₐ[k] S'))
    {τ : Type} [Fintype τ] (β : Module.Basis τ k (riemannRochSpace k A))
    (lam₁ lam₂ : Module.Dual k (riemannRochSpace k A)) {m₁ m₂ : ℕ}
    (b₁ : Module.Basis (Fin m₁) S' ((S' ⊗[k] regularAway k A t) ⧸
      ∏ i, pointIdeal (x' i) ^ incidenceMult₁ n g i))
    (b₂ : Module.Basis (Fin m₂) S' ((S' ⊗[k] regularAway k A t) ⧸
      ∏ i, pointIdeal (x' i) ^ incidenceMult₂ n g i))
    (z : MvPolynomial (τ ⊕ τ) S' →ₐ[k] k)
    (hz : incidenceIdeal x' (sectionToRegularAway t ht ht0) β (incidenceMult₁ n g)
      (incidenceMult₂ n g) Sum.inl Sum.inr b₁ b₂ lam₁ lam₂ ≤ RingHom.ker z) :
    (fun i ↦ pointPlace (deg_pos_of_le_deg hA) t (z.comp (polyPoint x' i))) ∈
      incidenceLocus A n g := by
  have hA0 := deg_pos_of_le_deg hA
  obtain ⟨⟨M₁, L₁⟩, ⟨M₂, L₂⟩⟩ := (incidenceIdeal_le_ker_iff _ _ _ _ _ _ _ _ _ _ _ z).1 hz
  rw [sum_apply_X_tmul_eq_of_field, one_tmul_mem_prod_pow_pointIdeal_iff] at M₁ M₂
  -- the two sections at `z` are nonzero, by the normalisations
  have hne : ∀ (σ : τ → τ ⊕ τ) (lam : Module.Dual k (riemannRochSpace k A)),
      ∑ j, algebraMap k k (lam (β j)) * z (MvPolynomial.X (σ j)) = 1 →
      ((∑ j, z (MvPolynomial.X (σ j)) • β j : riemannRochSpace k A) : F) ≠ 0 := by
    intro σ lam hL h0
    have : lam (∑ j, z (MvPolynomial.X (σ j)) • β j) = 1 := by
      rw [map_sum]
      simpa [map_smul, smul_eq_mul, mul_comm] using hL
    have h0' : (∑ j, z (MvPolynomial.X (σ j)) • β j : riemannRochSpace k A) = 0 := Subtype.ext h0
    rw [h0', map_zero] at this
    exact zero_ne_one this
  refine ⟨?_, ?_⟩
  · change riemannRochSpace k (A - _) ≠ ⊥
    rw [Submodule.ne_bot_iff]
    exact ⟨_, (sectionToRegularAway_mem_prod_pow_ker_iff hA0 t ht ht0 _ _ (hne _ _ L₁)).1 M₁,
      hne _ _ L₁⟩
  · change riemannRochSpace k (A - _) ≠ ⊥
    rw [Submodule.ne_bot_iff]
    exact ⟨_, (sectionToRegularAway_mem_prod_pow_ker_iff hA0 t ht ht0 _ _ (hne _ _ L₂)).1 M₂,
      hne _ _ L₂⟩

/-! ### Transport: the chart, its generic point and the closure of the incidence -/

variable {s : F} (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) {N : ℕ}

/-- **The zero locus of an ideal of a finitely generated algebra over the chart goes into the
closure of the incidence**, as soon as its `k`-points go into the chart-wise closed set: the zero
locus is the closure of its closed points, which are `k`-points. -/
theorem image_zeroLocus_subset_closure_tuplePoints {R' : Type u} [CommRing R'] [Algebra k R']
    [Algebra.FiniteType k R'] (ρ : chartPowRing (A := A) s N →ₐ[k] R') (I : Ideal R')
    {P : Set (Fin N → Place k F)}
    (hI : ∀ z : R' →ₐ[k] k, I ≤ RingHom.ker z →
      pointPlaces A s (deg_pos_of_le_deg hA) (z.comp ρ) ∈ P) :
    (fun pt ↦ chartPowLeft hs hs0 N (PrimeSpectrum.comap
      (ρ : chartPowRing (A := A) s N →+* R') pt)) '' PrimeSpectrum.zeroLocus (I : Set R') ⊆
      closure (tuplePoints A hA P) := by
  have : IsJacobsonRing R' := isJacobsonRing_of_finiteType (A := k)
  have hcont : Continuous (fun pt ↦ chartPowLeft hs hs0 N (PrimeSpectrum.comap
      (ρ : chartPowRing (A := A) s N →+* R') pt)) :=
    (chartPowLeft hs hs0 N).continuous.comp (PrimeSpectrum.continuous_comap _)
  have hZ : PrimeSpectrum.zeroLocus (I : Set R') =
      closure (PrimeSpectrum.zeroLocus (I : Set R') ∩ closedPoints (PrimeSpectrum R')) := by
    rw [JacobsonSpace.closure_inter_closedPoints_eq_closure
      (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed,
      (PrimeSpectrum.isClosed_zeroLocus _).closure_eq]
  rw [hZ]
  refine (image_closure_subset_closure_image hcont).trans (closure_mono ?_)
  rintro _ ⟨pt, ⟨hptI, hptc⟩, rfl⟩
  obtain ⟨z, hz⟩ := PrimeSpectrum.exists_algHom_ker_eq_of_isClosed_singleton k pt hptc
  have hpz : pt = ⟨RingHom.ker z, RingHom.ker_isPrime z⟩ := PrimeSpectrum.ext hz.symm
  subst hpz
  have hcomap : PrimeSpectrum.comap (ρ : chartPowRing (A := A) s N →+* R')
      ⟨RingHom.ker z, RingHom.ker_isPrime z⟩ =
      ⟨RingHom.ker (z.comp ρ), RingHom.ker_isPrime _⟩ :=
    PrimeSpectrum.ext (RingHom.comap_ker _ _)
  change chartPowLeft hs hs0 N (PrimeSpectrum.comap _ _) ∈ _
  rw [hcomap]
  refine (mem_tuplePoints_iff hA).2 ⟨chartPowLeft_ker_mem_closedPoints hA hs hs0 _, ?_⟩
  rw [closedPointsCurvePowEquiv_chartPowLeft_ker hA hs hs0]
  exact hI z hptI

omit [CharZero k] [IsAlgClosed k] in
/-- The image in `Xᴺ` of a point of the chart, projected along an index map, is the image of the
point contracted along the algebra map of the index map. -/
theorem tensorPowProjMap_left_chartPowLeft {M : ℕ} (ι : Fin M → Fin N)
    (pt : PrimeSpectrum (chartPowRing (A := A) s N)) :
    (tensorPowProjMap (curveOver k A) ι).left (chartPowLeft hs hs0 N pt) =
      chartPowLeft hs hs0 M (PrimeSpectrum.comap
        (CommAlgCat.tensorPowProjAlgHom (CommAlgCat.of k (regularAway k A s)) ι :
          chartPowRing (A := A) s M →+* chartPowRing (A := A) s N) pt) := by
  have h := congrArg (fun f ↦ f.left pt) (chartPow_tensorPowProjMap hs hs0 ι)
  simp only [Over.comp_left] at h
  exact h

include hA in
/-- Every point of the chart `D₊(s)ᴹ` lies in the closure of its generic point. -/
theorem mem_closure_chartPowLeft_bot {M : ℕ} (pt : PrimeSpectrum (chartPowRing (A := A) s M)) :
    chartPowLeft hs hs0 M pt ∈ closure {chartPowLeft hs hs0 M ⟨⊥, Ideal.isPrime_bot⟩} := by
  have hA0 := deg_pos_of_le_deg hA
  have := isDedekindDomain_regularAway hA0 s
  have hpt : pt ∈ closure ({⟨⊥, Ideal.isPrime_bot⟩} :
      Set (PrimeSpectrum (chartPowRing (A := A) s M))) := by
    rw [PrimeSpectrum.closure_singleton]
    exact (PrimeSpectrum.mem_zeroLocus _ _).2 (SetLike.coe_subset_coe.2 bot_le)
  have := image_closure_subset_closure_image (chartPowLeft hs hs0 M).continuous ⟨pt, hpt, rfl⟩
  refine closure_mono ?_ this
  rintro _ ⟨q, hq, rfl⟩
  exact Set.mem_singleton_iff.2 (congrArg _ (Set.mem_singleton_iff.1 hq))

/-! ### The dominance at the good point -/

include hA in
/-- **The incidence is dominant at the good point.** Over a neighbourhood `S'` of the good point
in `D₊(t)^{g+g+ng}` — a finitely generated domain of dimension `2g + ng` carrying the coordinate
points, the `k`-point `w'` of the good point, bases of the two universal divisors, and generated
by its coordinate points as far as maps to `k[ε]` are concerned — some irreducible component `p`
of the incidence of the local model through the good point maps dominantly onto `D₊(t)^{ng}`:
the contraction of `p` to the ring of the `d`-coordinates is zero. Krull's bound gives the
component dimension at least `ng`, the rigidity of the local model makes the relative cotangent
space at the good point vanish, and the dominance criterion finishes. -/
theorem exists_mem_minimalPrimes_incidenceIdeal_and_comap_eq_bot {n g : ℕ} (hn : 2 ≤ n)
    (hg : (g : ℤ) = genus k F)
    {b₀ r₀ : Fin g → Place k F} (hb₀ : Function.Injective b₀) (hr₀ : Function.Injective r₀)
    (hbr : ∀ i j, b₀ i ≠ r₀ j) (hℓB : riemannRochDim k (sumPlaces b₀) = 1)
    (hℓR : riemannRochDim k (sumPlaces r₀) = 1) (hAeq : A = n • sumPlaces b₀ + sumPlaces r₀)
    {f₀ : F} (hf₀ : f₀ ≠ 0) (hf₀A : f₀ ∈ riemannRochSpace k A) (hf₀b : ∀ i, (b₀ i).ord f₀ = -n)
    (hf₀r : ∀ j, (r₀ j).ord f₀ = 0)
    {d₀ : Fin (n * g) → Place k F} (hd₀ : sumPlaces d₀ = n • sumPlaces b₀ + divisor k f₀)
    {t : F} (ht : t ∈ riemannRochSpace k A) (ht0 : t ≠ 0)
    (hw₀ : ∀ i, (Fin.append (Fin.append b₀ r₀) d₀ i).ord t +
      A (Fin.append (Fin.append b₀ r₀) d₀ i) = 0)
    {S' : Type u} [CommRing S'] [Algebra k S'] [IsDomain S'] [Algebra.FiniteType k S']
    (hS'dim : ringKrullDim S' = g + g + n * g)
    (x' : Fin (g + g + n * g) → (regularAway k A t →ₐ[k] S')) (w' : S' →ₐ[k] k)
    (hw' : ∀ i, w'.comp (x' i) = pointAt t (hw₀ i))
    (hext : ∀ ζ ζ' : S' →ₐ[k] k[ε], (∀ i, ζ.comp (x' i) = ζ'.comp (x' i)) → ζ = ζ')
    (ρ' : chartPowRing (A := A) t (n * g) →ₐ[k] S')
    (hρ' : ∀ l, ρ'.comp (CommAlgCat.tensorPowIncl (CommAlgCat.of k (regularAway k A t))
      (n * g) l) = x' (Fin.natAdd (g + g) l))
    (lam₁ lam₂ : Module.Dual k (riemannRochSpace k A)) (h1A : (1 : F) ∈ riemannRochSpace k A)
    (hlam₁ : lam₁ ⟨1, h1A⟩ = 1) (hlam₂ : lam₂ ⟨f₀, hf₀A⟩ = 1)
    {m₁ m₂ : ℕ} (hm₁ : m₁ = n * g + g) (hm₂ : m₂ = g + n * g)
    (b₁ : Module.Basis (Fin m₁) S' ((S' ⊗[k] regularAway k A t) ⧸
      ∏ i, pointIdeal (x' i) ^ incidenceMult₁ n g i))
    (b₂ : Module.Basis (Fin m₂) S' ((S' ⊗[k] regularAway k A t) ⧸
      ∏ i, pointIdeal (x' i) ^ incidenceMult₂ n g i)) :
    ∃ p ∈ (incidenceIdeal x' (sectionToRegularAway t ht ht0)
      (Module.finBasis k (riemannRochSpace k A)) (incidenceMult₁ n g) (incidenceMult₂ n g)
      Sum.inl Sum.inr b₁ b₂ lam₁ lam₂).minimalPrimes,
      Ideal.comap ((IsScalarTower.toAlgHom k S' ModelRing[S']).comp ρ' :
        chartPowRing (A := A) t (n * g) →+* _) p = ⊥ := by
  classical
  have hA0 := deg_pos_of_le_deg hA
  have hn0 : n ≠ 0 := by lia
  have hOD := isDedekindDomain_regularAway hA0 t
  have hOft := finiteType_regularAway hA0 t
  set φ := sectionToRegularAway t ht ht0 with hφ
  set β := Module.finBasis k (riemannRochSpace k A) with hβ
  set c₀ : Fin (Module.finrank k (riemannRochSpace k A)) ⊕
      Fin (Module.finrank k (riemannRochSpace k A)) → k :=
    Sum.elim (fun j ↦ β.repr ⟨1, h1A⟩ j) (fun j ↦ β.repr ⟨f₀, hf₀A⟩ j) with hc₀
  set z₀ := MvPolynomial.aevalTower w' c₀ with hz₀
  set I := incidenceIdeal x' φ β (incidenceMult₁ n g) (incidenceMult₂ n g) Sum.inl Sum.inr b₁ b₂
    lam₁ lam₂ with hI
  -- the good point lies on the incidence
  have hpt : ∀ i, z₀.comp (polyPoint x' i) = pointAt t (hw₀ i) := fun i ↦ by
    rw [← hw' i]
    refine AlgHom.ext fun a ↦ ?_
    rw [hz₀, AlgHom.comp_apply, polyPoint, AlgHom.comp_apply, MvPolynomial.aevalTower_toAlgHom]
    rfl
  have hsum₁ : ∑ i, Finsupp.single (pointPlace hA0 t (z₀.comp (polyPoint x' i)))
      (incidenceMult₁ n g i : ℤ) = n • sumPlaces b₀ + sumPlaces r₀ :=
    (Finset.sum_congr rfl fun i _ ↦ by rw [hpt, pointPlace_pointAt]).trans
      (sum_single_append_incidenceMult₁ b₀ r₀ d₀)
  have hsum₂ : ∑ i, Finsupp.single (pointPlace hA0 t (z₀.comp (polyPoint x' i)))
      (incidenceMult₂ n g i : ℤ) = sumPlaces r₀ + sumPlaces d₀ :=
    (Finset.sum_congr rfl fun i _ ↦ by rw [hpt, pointPlace_pointAt]).trans
      (sum_single_append_incidenceMult₂ b₀ r₀ d₀)
  have hnorm : ∀ (v : riemannRochSpace k A) (lam : Module.Dual k (riemannRochSpace k A)),
      lam v = 1 → ∑ j, algebraMap k k (lam (β j)) * β.repr v j = 1 := fun v lam hv ↦ by
    have := congrArg lam (β.sum_repr v)
    rw [map_sum, hv] at this
    simpa [map_smul, smul_eq_mul, mul_comm] using this
  have hIz₀ : I ≤ RingHom.ker z₀ := by
    rw [hI, incidenceIdeal_le_ker_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [sum_apply_X_tmul_eq_of_field, one_tmul_mem_prod_pow_pointIdeal_iff]
      have hv : (∑ j, z₀ (MvPolynomial.X (Sum.inl j)) • β j) = ⟨1, h1A⟩ := by
        simp only [hz₀, MvPolynomial.aevalTower_X, hc₀, Sum.elim_inl]; exact β.sum_repr _
      rw [hv, sectionToRegularAway_mem_prod_pow_ker_iff hA0 t ht ht0 _ _ one_ne_zero, hsum₁,
        ← hAeq, sub_self]
      exact one_mem_riemannRochSpace le_rfl
    · simp only [hz₀, MvPolynomial.aevalTower_X, hc₀, Sum.elim_inl]
      exact hnorm _ _ hlam₁
    · rw [sum_apply_X_tmul_eq_of_field, one_tmul_mem_prod_pow_pointIdeal_iff]
      have hv : (∑ j, z₀ (MvPolynomial.X (Sum.inr j)) • β j) = ⟨f₀, hf₀A⟩ := by
        simp only [hz₀, MvPolynomial.aevalTower_X, hc₀, Sum.elim_inr]; exact β.sum_repr _
      rw [hv, sectionToRegularAway_mem_prod_pow_ker_iff hA0 t ht ht0 _ _ hf₀, hsum₂, hd₀]
      have : A - (sumPlaces r₀ + (n • sumPlaces b₀ + divisor k f₀)) = -divisor k f₀ := by
        rw [hAeq]; abel
      rw [this, mem_riemannRochSpace_iff_of_ne_zero hf₀]
      intro p
      simp [divisor_apply]
    · simp only [hz₀, MvPolynomial.aevalTower_X, hc₀, Sum.elim_inr]
      exact hnorm _ _ hlam₂
  -- the dimension count
  have hdeg : Divisor.deg A = n * g + g := by
    rw [hAeq, map_add, map_nsmul, deg_sumPlaces, deg_sumPlaces, Fintype.card_fin, nsmul_eq_mul]
  have hℓA : Module.finrank k (riemannRochSpace k A) = n * g + 1 := by
    have := riemannRochDim_eq_of_le_deg (D := A) (by rw [hdeg]; lia)
    rw [riemannRochDim_def, hdeg, ← hg] at this
    lia
  obtain ⟨p, hp, hpz, hdim⟩ :=
    exists_mem_minimalPrimes_le_and_le_ringKrullDim_quotient_incidenceIdeal x' φ β
      (incidenceMult₁ n g) (incidenceMult₂ n g) Sum.inl Sum.inr b₁ b₂ lam₁ lam₂ z₀ hIz₀
  refine ⟨p, hp, ?_⟩
  have hpprime : p.IsPrime := hp.1.1
  have hA₀D : IsDomain (chartPowRing (A := A) t (n * g)) := CommAlgCat.isDomain_unop_tensorPow _ _
  have hA₀ft : Algebra.FiniteType k (chartPowRing (A := A) t (n * g)) :=
    CommAlgCat.finiteType_unop_tensorPow _ _
  have hA₀dim : ringKrullDim (chartPowRing (A := A) t (n * g)) = n * g :=
    ringKrullDim_unop_tensorPow_regularAway hA0 t (n * g)
  obtain ⟨ι₀, hι₀⟩ : ∃ ι₀ : (chartPowRing (A := A) t (n * g)) →ₐ[k] ModelRing[S'],
      ι₀ = (IsScalarTower.toAlgHom k S' ModelRing[S']).comp ρ' := ⟨_, rfl⟩
  let _ : Algebra (chartPowRing (A := A) t (n * g)) (ModelRing[S'] ⧸ p) :=
    ((Ideal.Quotient.mkₐ k p).comp ι₀).toAlgebra
  have : IsScalarTower k (chartPowRing (A := A) t (n * g)) (ModelRing[S'] ⧸ p) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (((Ideal.Quotient.mkₐ k p).comp ι₀).commutes c).symm
  have hBD : IsDomain (ModelRing[S'] ⧸ p) := Ideal.Quotient.isDomain p
  have hBft : Algebra.FiniteType k (ModelRing[S'] ⧸ p) := inferInstance
  have htoAlg : IsScalarTower.toAlgHom k (chartPowRing (A := A) t (n * g)) (ModelRing[S'] ⧸ p) =
      (Ideal.Quotient.mkₐ k p).comp ι₀ :=
    AlgHom.ext fun _ ↦ rfl
  set zbar₀ : ModelRing[S'] ⧸ p →ₐ[k] k :=
    Ideal.Quotient.liftₐ p z₀ fun a ha ↦ RingHom.mem_ker.1 (hpz ha) with hzbar₀
  have hzbar₀mk : ∀ r, zbar₀ (Ideal.Quotient.mk p r) = z₀ r := fun r ↦ rfl
  -- the dimension of the component is at least `ng`
  have hdimle : ringKrullDim (chartPowRing (A := A) t (n * g)) ≤
      ringKrullDim (ModelRing[S'] ⧸ p) := by
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (ModelRing[S'] ⧸ p) = d := by
      have := finiteRingKrullDim k (ModelRing[S'] ⧸ p)
      have h2 : ringKrullDim (ModelRing[S'] ⧸ p) ≠ ⊥ := by
        rw [Ne, ringKrullDim_eq_bot_iff_subsingleton]; exact not_subsingleton _
      obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.1 h2
      have h3 : e ≠ ⊤ := fun h ↦ by
        have := ringKrullDim_lt_top (R := ModelRing[S'] ⧸ p)
        rw [← he, h] at this
        exact lt_irrefl _ this
      obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.1 h3
      exact ⟨d, he.symm⟩
    rw [hS'dim, hd, Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fin, hℓA, hm₁, hm₂]
      at hdim
    rw [hA₀dim, hd]
    norm_cast at hdim ⊢
    lia
  -- the relative cotangent space at the good point vanishes, by the rigidity of the local model
  have hprime : (RingHom.ker zbar₀).IsPrime := RingHom.ker_isPrime _
  have hΩ : Subsingleton ((RingHom.ker zbar₀).ResidueField ⊗[ModelRing[S'] ⧸ p]
      Ω[ModelRing[S'] ⧸ p⁄(chartPowRing (A := A) t (n * g))]) := by
    refine subsingleton_residueField_tensorProduct_kaehler_of_forall_algHom_eq zbar₀
      fun ζ hζfst hζA ↦ ?_
    set ζ' := ζ.comp (Ideal.Quotient.mkₐ k p) with hζ'
    have hζ'I : I ≤ RingHom.ker ζ' := fun r hr ↦ by
      rw [RingHom.mem_ker, hζ', AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.2 (hp.1.2 hr), map_zero]
    have hζ'fst : (TrivSqZeroExt.fstHom k k k).comp ζ' = z₀ := by
      refine AlgHom.ext fun r ↦ ?_
      have := AlgHom.congr_fun hζfst (Ideal.Quotient.mk p r)
      rw [hzbar₀mk] at this
      exact this
    have hζ'd : ∀ l, ζ'.comp (polyPoint x' (Fin.natAdd (g + g) l)) =
        (Algebra.ofId k k[ε]).comp (w'.comp (x' (Fin.natAdd (g + g) l))) := fun l ↦ by
      have hpp : polyPoint x' (Fin.natAdd (g + g) l) = ι₀.comp
          (CommAlgCat.tensorPowIncl (CommAlgCat.of k (regularAway k A t)) (n * g) l) := by
        rw [polyPoint, ← hρ' l, hι₀, AlgHom.comp_assoc]
      rw [hpp]
      refine AlgHom.ext fun a ↦ ?_
      have e0 := AlgHom.congr_fun hζA
        (CommAlgCat.tensorPowIncl (CommAlgCat.of k (regularAway k A t)) (n * g) l a)
      have e1 := AlgHom.congr_fun (hpt (Fin.natAdd (g + g) l)) a
      have e2 := AlgHom.congr_fun (hw' (Fin.natAdd (g + g) l)) a
      have e3 := AlgHom.congr_fun hpp a
      simp only [AlgHom.comp_apply, htoAlg, Ideal.Quotient.mkₐ_eq_mk, hzbar₀mk] at e0
      simp only [AlgHom.comp_apply] at e1 e2 e3 ⊢
      rw [hζ', AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, e0, ← e3, e1, e2]
    obtain ⟨h1, h2⟩ := local_model_rigidity hA0 hn0 hb₀ hr₀ hbr hℓB hℓR hAeq hf₀ hf₀b hf₀r hf₀A hd₀
      ht ht0 hw₀ x' w' hw' β lam₁ lam₂ h1A hlam₁ hlam₂ b₁ b₂ c₀ (fun j ↦ rfl) (fun j ↦ rfl) ζ'
      hζ'I hζ'fst hζ'd
    have hζ'eq : ζ' = (Algebra.ofId k k[ε]).comp z₀ := by
      refine MvPolynomial.algHom_ext' (hext _ _ fun i ↦ ?_) fun v ↦ ?_
      · rw [AlgHom.comp_assoc, AlgHom.comp_assoc]
        change ζ'.comp (polyPoint x' i) = (Algebra.ofId k k[ε]).comp (z₀.comp (polyPoint x' i))
        rw [h1 i, hpt, hw']
      · rw [h2, AlgHom.comp_apply, Algebra.ofId_apply, hz₀, MvPolynomial.aevalTower_X]
    refine AlgHom.ext fun b ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact AlgHom.congr_fun hζ'eq r
  have hinj := injective_algebraMap_of_subsingleton_residueField_tensorProduct_kaehler k
    (RingHom.ker zbar₀) hΩ hdimle
  -- so the contraction of `p` to the `d`-coordinates is zero
  refine (Submodule.eq_bot_iff _).2 fun a ha ↦ ?_
  rw [Ideal.mem_comap, ← hι₀] at ha
  refine hinj ?_
  change (Ideal.Quotient.mkₐ k p).comp ι₀ a = (Ideal.Quotient.mkₐ k p).comp ι₀ 0
  rw [map_zero, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact ha

/-! ### The assembly -/

set_option maxHeartbeats 800000 in
-- the chart data (two localizations, two bases, the local model) are heavy to elaborate
include hA in
/-- **The projection of the incidence reaches the generic point of a chart `D₊(t)^{ng}`**, for
`t` a section of `A` vanishing at none of the places of the good point. The two universal
divisors of the chart `D₊(t)^{g+g+ng}` are made free by inverting two elements not vanishing at
the good point, which is a `k`-point of the resulting ring `S'`, and the abstract dominance
theorem applies to the local model over `S'`. -/
theorem chartPowLeft_bot_mem_image_closure_tuplePoints {n g : ℕ} (hn : 2 ≤ n)
    (hg : (g : ℤ) = genus k F)
    {b₀ r₀ : Fin g → Place k F} (hb₀ : Function.Injective b₀) (hr₀ : Function.Injective r₀)
    (hbr : ∀ i j, b₀ i ≠ r₀ j) (hℓB : riemannRochDim k (sumPlaces b₀) = 1)
    (hℓR : riemannRochDim k (sumPlaces r₀) = 1) (hAeq : A = n • sumPlaces b₀ + sumPlaces r₀)
    {f₀ : F} (hf₀ : f₀ ≠ 0) (hf₀A : f₀ ∈ riemannRochSpace k A) (hf₀b : ∀ i, (b₀ i).ord f₀ = -n)
    (hf₀r : ∀ j, (r₀ j).ord f₀ = 0)
    {d₀ : Fin (n * g) → Place k F} (hd₀ : sumPlaces d₀ = n • sumPlaces b₀ + divisor k f₀)
    {t : F} (ht : t ∈ riemannRochSpace k A) (ht0 : t ≠ 0)
    (hw₀ : ∀ i, (Fin.append (Fin.append b₀ r₀) d₀ i).ord t +
      A (Fin.append (Fin.append b₀ r₀) d₀ i) = 0) :
    chartPowLeft ht ht0 (n * g) ⟨⊥, Ideal.isPrime_bot⟩ ∈
      (tensorPowProjMap (curveOver k A) (Fin.natAdd (g + g))).left ''
        closure (tuplePoints A hA (incidenceLocus A n g)) := by
  classical
  have hA0 := deg_pos_of_le_deg hA
  -- the chart ring and its powers
  have hOD := isDedekindDomain_regularAway hA0 t
  have hOft := finiteType_regularAway hA0 t
  have hOnf := not_isField_regularAway hA0 t
  have hSD : IsDomain (chartPowRing (A := A) t (g + g + n * g)) :=
    CommAlgCat.isDomain_unop_tensorPow _ _
  have hSft : Algebra.FiniteType k (chartPowRing (A := A) t (g + g + n * g)) :=
    CommAlgCat.finiteType_unop_tensorPow _ _
  have hSdim : ringKrullDim (chartPowRing (A := A) t (g + g + n * g)) = g + g + n * g :=
    ringKrullDim_unop_tensorPow_regularAway hA0 t _
  obtain ⟨w, hwx⟩ : ∃ w : chartPowRing (A := A) t (g + g + n * g) →ₐ[k] k, ∀ i,
      w.comp (CommAlgCat.tensorPowIncl (CommAlgCat.of k (regularAway k A t)) _ i) =
        pointAt t (hw₀ i) :=
    ⟨CommAlgCat.tensorPowAlgHom (CommAlgCat.of k (regularAway k A t)) _ (T := CommAlgCat.of k k)
      (fun i ↦ pointAt t (hw₀ i)), fun i ↦ CommAlgCat.tensorPowAlgHom_comp_tensorPowIncl _ _ _ i⟩
  -- the first localization, making the first universal divisor free
  obtain ⟨f₁, hf₁, ⟨b₁'⟩⟩ := exists_notMem_and_nonempty_basis_localizationAway hOnf
    (CommAlgCat.tensorPowIncl (CommAlgCat.of k (regularAway k A t)) _) (incidenceMult₁ n g)
    ⟨RingHom.ker w, RingHom.ker_isPrime w⟩
  have hf₁0 : f₁ ≠ 0 := fun h ↦ hf₁ (h ▸ (RingHom.ker w).zero_mem)
  have hwf₁ : w f₁ ≠ 0 := fun h ↦ hf₁ h
  have hS₁D : IsDomain (Localization.Away f₁) := Localization.Away.isDomain_of_ne_zero hf₁0
  have hS₁dim : ringKrullDim (Localization.Away f₁) = ringKrullDim _ :=
    ringKrullDim_localizationAway k hf₁0
  let x₁ : Fin (g + g + n * g) → (regularAway k A t →ₐ[k] Localization.Away f₁) :=
    fun i ↦ (IsScalarTower.toAlgHom k _ (Localization.Away f₁)).comp
      (CommAlgCat.tensorPowIncl (CommAlgCat.of k (regularAway k A t)) _ i)
  have hw₁x : ∀ i, (Localization.Away.algHomOfNeZero w hwf₁).comp (x₁ i) = pointAt t (hw₀ i) :=
    fun i ↦ (AlgHom.comp_assoc _ _ _).symm.trans
      (by rw [Localization.Away.algHomOfNeZero_comp w hwf₁, hwx i])
  -- the second localization, making the second universal divisor free
  obtain ⟨f₂, hf₂, ⟨b₂⟩⟩ := exists_notMem_and_nonempty_basis_localizationAway hOnf x₁
    (incidenceMult₂ n g)
    ⟨RingHom.ker (Localization.Away.algHomOfNeZero w hwf₁), RingHom.ker_isPrime _⟩
  have hf₂0 : f₂ ≠ 0 := fun h ↦ hf₂ (h ▸ (RingHom.ker _).zero_mem)
  have hwf₂ : Localization.Away.algHomOfNeZero w hwf₁ f₂ ≠ 0 := fun h ↦ hf₂ h
  have hS₂D : IsDomain (Localization.Away f₂) := Localization.Away.isDomain_of_ne_zero hf₂0
  have hS₂dim : ringKrullDim (Localization.Away f₂) = ringKrullDim _ :=
    ringKrullDim_localizationAway k hf₂0
  let x₂ : Fin (g + g + n * g) → (regularAway k A t →ₐ[k] Localization.Away f₂) :=
    fun i ↦ (IsScalarTower.toAlgHom k _ (Localization.Away f₂)).comp (x₁ i)
  have hw₂x : ∀ i, (Localization.Away.algHomOfNeZero _ hwf₂).comp (x₂ i) = pointAt t (hw₀ i) :=
    fun i ↦ (AlgHom.comp_assoc _ _ _).symm.trans
      (by rw [Localization.Away.algHomOfNeZero_comp _ hwf₂, hw₁x i])
  let b₁ : Module.Basis (Fin (∑ i, incidenceMult₁ n g i)) (Localization.Away f₂)
      ((Localization.Away f₂ ⊗[k] regularAway k A t) ⧸
        ∏ i, pointIdeal (x₂ i) ^ incidenceMult₁ n g i) :=
    (b₁'.baseChange (Localization.Away f₂)).map
      (quotientProdPowPointIdealBaseChangeEquiv Finset.univ x₁ (incidenceMult₁ n g)
        (T := Localization.Away f₂)).toLinearEquiv
  -- the two affine charts of the two universal sections
  have hA_nonneg : 0 ≤ A := by
    rw [hAeq]; exact add_nonneg (nsmul_nonneg (sumPlaces_nonneg b₀) n) (sumPlaces_nonneg r₀)
  have h1A : (1 : F) ∈ riemannRochSpace k A := one_mem_riemannRochSpace hA_nonneg
  obtain ⟨lam₁, hlam₁⟩ := Module.Projective.exists_dual_eq_one k
    (x := (⟨1, h1A⟩ : riemannRochSpace k A)) (fun h ↦ one_ne_zero (congrArg Subtype.val h))
  obtain ⟨lam₂, hlam₂⟩ := Module.Projective.exists_dual_eq_one k
    (x := (⟨f₀, hf₀A⟩ : riemannRochSpace k A)) (fun h ↦ hf₀ (congrArg Subtype.val h))
  -- the generation of `S'` by its coordinate points, for maps into `k[ε]`
  have hext : ∀ ζ ζ' : Localization.Away f₂ →ₐ[k] k[ε],
      (∀ i, ζ.comp (x₂ i) = ζ'.comp (x₂ i)) → ζ = ζ' := fun ζ ζ' h ↦ by
    refine Localization.Away.algHom_ext (Localization.Away.algHom_ext
      (CommAlgCat.tensorPow_algHom_ext (O := CommAlgCat.of k (regularAway k A t)) _
        (T := CommAlgCat.of k k[ε]) fun i ↦ ?_))
    exact h i
  -- the `d`-coordinates
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : chartPowRing (A := A) t (n * g) →ₐ[k] Localization.Away f₂, ρ' =
      (IsScalarTower.toAlgHom k _ (Localization.Away f₂)).comp
        ((IsScalarTower.toAlgHom k _ (Localization.Away f₁)).comp
          (CommAlgCat.tensorPowProjAlgHom (CommAlgCat.of k (regularAway k A t))
            (Fin.natAdd (g + g)))) := ⟨_, rfl⟩
  have hρ'x : ∀ l, ρ'.comp (CommAlgCat.tensorPowIncl (CommAlgCat.of k (regularAway k A t))
      (n * g) l) = x₂ (Fin.natAdd (g + g) l) := fun l ↦ by
    rw [hρ', AlgHom.comp_assoc, AlgHom.comp_assoc,
      CommAlgCat.tensorPowProjAlgHom_comp_tensorPowIncl]
  -- the dominance theorem over `S' = Localization.Away f₂`
  obtain ⟨p, hp, hcomap⟩ := exists_mem_minimalPrimes_incidenceIdeal_and_comap_eq_bot hA hn hg hb₀
    hr₀ hbr hℓB hℓR hAeq hf₀ hf₀A hf₀b hf₀r hd₀ ht ht0 hw₀ (hS₂dim.trans (hS₁dim.trans hSdim))
    x₂ (Localization.Away.algHomOfNeZero _ hwf₂) hw₂x hext ρ' hρ'x lam₁ lam₂ h1A hlam₁ hlam₂
    (sum_incidenceMult₁ n g) (sum_incidenceMult₂ n g) b₁ b₂
  -- the transport to the curve
  have hpprime : p.IsPrime := hp.1.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : chartPowRing (A := A) t (g + g + n * g) →ₐ[k]
      ModelRing[Localization.Away f₂], ρ =
      (IsScalarTower.toAlgHom k (Localization.Away f₂) _).comp
        ((IsScalarTower.toAlgHom k _ (Localization.Away f₂)).comp
          (IsScalarTower.toAlgHom k _ (Localization.Away f₁))) := ⟨_, rfl⟩
  refine ⟨chartPowLeft ht ht0 (g + g + n * g) (PrimeSpectrum.comap (ρ : _ →+* _) ⟨p, hpprime⟩),
    ?_, ?_⟩
  · refine image_zeroLocus_subset_closure_tuplePoints hA ht ht0 _ _ (P := incidenceLocus A n g)
      (fun z hz ↦ ?_) ⟨⟨p, hpprime⟩, hp.1.2, rfl⟩
    have := pointPlaces_mem_incidenceLocus_of_incidenceIdeal_le_ker hA ht ht0 x₂
      (Module.finBasis k (riemannRochSpace k A)) lam₁ lam₂ b₁ b₂ z hz
    subst hρ
    exact this
  · rw [tensorPowProjMap_left_chartPowLeft]
    congr 1
    refine PrimeSpectrum.ext ?_
    rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, Ideal.comap_comap]
    subst hρ hρ'
    exact hcomap

include hA in
/-- **Every closed point of `X^{ng}` is in the image of the incidence**: for every `ng`-tuple of
places `d` there are `b, r` with `nB + R ∼ A ∼ R + D`. -/
theorem exists_isIncidence {n g : ℕ} (hn : 2 ≤ n) (hg : (g : ℤ) = genus k F)
    {b₀ r₀ : Fin g → Place k F} (hb₀ : Function.Injective b₀) (hr₀ : Function.Injective r₀)
    (hbr : ∀ i j, b₀ i ≠ r₀ j) (hℓB : riemannRochDim k (sumPlaces b₀) = 1)
    (hℓR : riemannRochDim k (sumPlaces r₀) = 1) (hAeq : A = n • sumPlaces b₀ + sumPlaces r₀)
    (d : Fin (n * g) → Place k F) : ∃ b r : Fin g → Place k F, IsIncidence A n b r d := by
  classical
  have hA0 := deg_pos_of_le_deg hA
  have hdeg : Divisor.deg A = n * g + g := by
    rw [hAeq, map_add, map_nsmul, deg_sumPlaces, deg_sumPlaces, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨f₀, hf₀, hf₀A, hf₀b, hf₀r, d₀, hd₀⟩ := exists_good_section hn hg.ge hb₀ hbr
  rw [← hAeq] at hf₀A
  -- a section of `A` vanishing at none of the places in play
  obtain ⟨t, ht, ht0, htord⟩ := exists_forall_ord_eq_neg (D := A) (by lia)
    (Finset.univ.image (Fin.append (Fin.append b₀ r₀) d₀) ∪ Finset.univ.image d)
  have hw₀ : ∀ i, (Fin.append (Fin.append b₀ r₀) d₀ i).ord t +
      A (Fin.append (Fin.append b₀ r₀) d₀ i) = 0 := fun i ↦ by
    rw [htord _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    ring
  -- the closed point of `d` lies in the chart `D₊(t)^{ng}`, hence in the closure of its generic
  -- point, hence in the closed image of the closure of the incidence
  set z : closedPoints (tensorPow (curveOver k A) (n * g)).left :=
    (closedPointsCurvePowEquiv hA (n * g)).symm d with hz
  have hzd : closedPointsCurvePowEquiv hA (n * g) z = d := by rw [hz, Equiv.apply_symm_apply]
  obtain ⟨pt, hpt⟩ := mem_range_chartPow_of_forall_ord hA ht ht0 z fun i ↦ by
    rw [hzd, htord _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
  have hclosed : IsClosed ((tensorPowProjMap (curveOver k A) (Fin.natAdd (g + g))).left ''
      closure (tuplePoints A hA (incidenceLocus A n g))) :=
    isClosedMap_tensorPowProjMap_left hA _ _ isClosed_closure
  have hmem : (z : (tensorPow (curveOver k A) (n * g)).left) ∈
      (tensorPowProjMap (curveOver k A) (Fin.natAdd (g + g))).left ''
        closure (tuplePoints A hA (incidenceLocus A n g)) := by
    rw [← hpt]
    refine (hclosed.closure_subset_iff.2 ?_) (mem_closure_chartPowLeft_bot hA ht ht0 pt)
    rw [Set.singleton_subset_iff]
    exact chartPowLeft_bot_mem_image_closure_tuplePoints hA hn hg hb₀ hr₀ hbr hℓB hℓR hAeq hf₀
      hf₀A hf₀b hf₀r hd₀ ht ht0 hw₀
  obtain ⟨y, hy, hyz⟩ := exists_mem_tuplePoints_of_mem_image_closure hA
    (isChartwiseClosed_incidenceLocus hA0 n g) _ z.2 hmem
  rw [mem_tuplePoints_iff] at hy
  obtain ⟨hy, hyP⟩ := hy
  set w := closedPointsCurvePowEquiv hA _ ⟨y, hy⟩ with hw
  have hwd : ∀ l, w (Fin.natAdd (g + g) l) = d l := fun l ↦ by
    rw [hw, ← closedPointsCurvePowEquiv_tensorPowProjMap_left hA (Fin.natAdd (g + g)) ⟨y, hy⟩ l,
      ← hzd]
    exact congrFun (congrArg (closedPointsCurvePowEquiv hA (n * g)) (Subtype.ext hyz)) l
  refine ⟨fun i ↦ w (Fin.castAdd (n * g) (Fin.castAdd g i)),
    fun j ↦ w (Fin.castAdd (n * g) (Fin.natAdd g j)), ?_⟩
  rw [← append_mem_incidenceLocus_iff hdeg]
  have hd : d = fun l ↦ w (Fin.natAdd (g + g) l) := funext fun l ↦ (hwd l).symm
  rw [hd, Fin.append_castAdd_natAdd (f := fun i ↦ w (Fin.castAdd (n * g) i)),
    Fin.append_castAdd_natAdd]
  exact hyP

end FunctionField
