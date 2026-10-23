module

public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

/-!
# Upper semicontinuity of the fibre dimension of a finitely generated module

Destined for a new file `Mathlib/RingTheory/Spectrum/Prime/Semicontinuity.lean`, above
`Mathlib/RingTheory/LocalRing/Module.lean` (for
`Module.mem_support_iff_nontrivial_residueField_tensorProduct`, the support of a finite module read
on its fibres), `Mathlib/RingTheory/Spectrum/Prime/Topology.lean` (the Zariski topology) and
`Mathlib/Topology/Semicontinuity/Basic.lean`. Being a new file it costs no import of an existing
one.

For a finitely generated module `M` over a commutative ring `R`, the dimension of the fibre
`κ(p) ⊗[R] M` over the residue field of a prime `p` is an upper semicontinuous function on
`Spec R`: it can only jump up under specialization. The proof is Nakayama's lemma in its geometric
form — `d` elements of `M` whose images span the fibre at `p` generate `M` near `p`, because the
support of the finite module they fail to generate is closed.

* `Module.upperSemicontinuous_finrank_residueField_tensorProduct`: the semicontinuity.
* `LinearMap.isClosed_setOf_not_injective_baseChange_residueField`: **the degeneracy locus of a
  map between modules of constant fibre dimension is closed** — the set of primes at which the map
  fails to be injective on the fibres. It is what makes "some nonzero section vanishes on the
  divisor" a closed condition on the divisor.
* `LinearMap.injective_baseChange_congr` and
  `LinearMap.injective_baseChange_residueField_iff_of_surjective`: injectivity on a fibre is
  invariant under an isomorphism of the coefficient field, so at a maximal ideal it may be tested
  over any field onto which the ring surjects with that kernel.
-/

open TensorProduct

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The fibre `κ ⊗[R] M` over an `R`-algebra `κ` is spanned over `κ` by the images `1 ⊗ m`. -/
theorem span_range_one_tmul_eq_top (κ : Type*) [CommRing κ] [Algebra R κ] :
    Submodule.span κ (Set.range fun m : M ↦ (1 : κ) ⊗ₜ[R] m) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  induction z with
  | tmul c m =>
    have : c ⊗ₜ[R] m = c • ((1 : κ) ⊗ₜ[R] m) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

variable [Module.Finite R M]

/-- **The dimension of the fibre of a finitely generated module is upper semicontinuous** on the
prime spectrum: if `d` elements of `M` span the fibre at `p`, they generate `M` on a neighbourhood
of `p` (the support of the finite module `M ⧸ ⟨those elements⟩` is closed and misses `p`), so the
fibre dimension is at most `d` there. -/
theorem upperSemicontinuous_finrank_residueField_tensorProduct :
    UpperSemicontinuous fun p : PrimeSpectrum R ↦
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro n
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  set κ := p.asIdeal.ResidueField
  -- finitely many pure tensors `1 ⊗ a i` spanning the fibre at `p`, at most `finrank` of them
  obtain ⟨ι, a, -, hspan, hli⟩ :=
    exists_linearIndependent' κ (fun m : M ↦ (1 : κ) ⊗ₜ[R] m)
  rw [span_range_one_tmul_eq_top] at hspan
  have : Finite ι := hli.finite
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι < n := lt_of_le_of_lt hli.fintype_card_le_finrank hp
  -- the module `M ⧸ ⟨a i⟩` has trivial fibre at `p`
  set N : Submodule R M := Submodule.span R (Set.range a)
  have hpN : p ∉ Module.support R (M ⧸ N) := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton]
    refine ⟨fun x y ↦ ?_⟩
    have hsurj : Function.Surjective (N.mkQ.baseChange κ) := by
      rw [LinearMap.baseChange_eq_lTensor]
      exact LinearMap.lTensor_surjective κ N.mkQ_surjective
    have hker : LinearMap.ker (N.mkQ.baseChange κ) = ⊤ := by
      rw [eq_top_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Function.comp_apply, LinearMap.baseChange_tmul,
        Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨i, rfl⟩),
        tmul_zero]
    obtain ⟨x, rfl⟩ := hsurj x
    obtain ⟨y, rfl⟩ := hsurj y
    have hx : x ∈ LinearMap.ker (N.mkQ.baseChange κ) := by rw [hker]; exact Submodule.mem_top
    have hy : y ∈ LinearMap.ker (N.mkQ.baseChange κ) := by rw [hker]; exact Submodule.mem_top
    rw [LinearMap.mem_ker.1 hx, LinearMap.mem_ker.1 hy]
  -- so its support misses a neighbourhood of `p`, on which the `a i` span every fibre
  have hopen : IsOpen (Module.support R (M ⧸ N))ᶜ := by
    rw [Module.support_eq_zeroLocus]
    exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  refine ⟨(Module.support R (M ⧸ N))ᶜ, fun q hq ↦ ?_, hopen, hpN⟩
  set κq := q.asIdeal.ResidueField
  have hsub : Subsingleton (κq ⊗[R] (M ⧸ N)) :=
    not_nontrivial_iff_subsingleton.1 fun h ↦
      hq ((Module.mem_support_iff_nontrivial_residueField_tensorProduct q).2 h)
  -- `κ(q) ⊗ N → κ(q) ⊗ M` is onto, and its image is spanned by the `1 ⊗ a i`
  have hex : Function.Exact (N.subtype.baseChange κq) (N.mkQ.baseChange κq) := by
    have := lTensor_exact κq (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective
    rwa [← LinearMap.baseChange_eq_lTensor, ← LinearMap.baseChange_eq_lTensor] at this
  let ψ : M →ₗ[R] κq ⊗[R] M := TensorProduct.mk R κq M 1
  have hN : N ≤ Submodule.comap ψ
      ((Submodule.span κq (Set.range fun i ↦ (1 : κq) ⊗ₜ[R] a i)).restrictScalars R) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  have htop : Submodule.span κq (Set.range fun i ↦ (1 : κq) ⊗ₜ[R] a i) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨w, rfl⟩ := (hex z).1 (Subsingleton.elim _ _)
    induction w with
    | tmul c y =>
      rw [LinearMap.baseChange_tmul, Submodule.subtype_apply]
      have : c ⊗ₜ[R] (y : M) = c • ψ y := by
        simp only [ψ, TensorProduct.mk_apply, smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (hN y.2)
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
  calc Module.finrank κq (κq ⊗[R] M)
      = Module.finrank κq (Submodule.span κq (Set.range fun i ↦ (1 : κq) ⊗ₜ[R] a i)) := by
        rw [htop, finrank_top]
    _ ≤ Fintype.card ι := finrank_range_le_card _
    _ < n := hcard

end Module

namespace LinearMap

variable {R P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  (f : P →ₗ[R] Q)

/-- **The degeneracy locus of a map between modules of constant fibre dimension is closed**: if
every fibre of `P` has dimension `l` and every fibre of `Q` has dimension `m`, the primes at which
`f` fails to be injective on the fibres form a closed set. At such a prime the fibre of the
cokernel has dimension at least `m + 1 - l`, and the fibre dimension of the cokernel is upper
semicontinuous. -/
theorem isClosed_setOf_not_injective_baseChange_residueField [Module.Finite R P]
    [Module.Finite R Q] {l m : ℕ}
    (hP : ∀ p : PrimeSpectrum R,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] P) = l)
    (hQ : ∀ p : PrimeSpectrum R,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] Q) = m) :
    IsClosed
      {p : PrimeSpectrum R | ¬ Function.Injective (f.baseChange p.asIdeal.ResidueField)} := by
  have key : ∀ p : PrimeSpectrum R, ¬ Function.Injective (f.baseChange p.asIdeal.ResidueField) ↔
      m + 1 - l ≤ Module.finrank p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[R] (Q ⧸ LinearMap.range f)) := by
    intro p
    set κ := p.asIdeal.ResidueField
    set g := (LinearMap.range f).mkQ.baseChange κ
    -- `κ ⊗ P → κ ⊗ Q → κ ⊗ coker f → 0` is exact
    have hex : Function.Exact (f.baseChange κ) g := by
      have := lTensor_exact κ (LinearMap.exact_map_mkQ_range f) (Submodule.mkQ_surjective _)
      rwa [← LinearMap.baseChange_eq_lTensor, ← LinearMap.baseChange_eq_lTensor] at this
    have hg : Function.Surjective g := by
      rw [LinearMap.baseChange_eq_lTensor]
      exact LinearMap.lTensor_surjective κ (Submodule.mkQ_surjective _)
    have h1 := LinearMap.finrank_range_add_finrank_ker (f.baseChange κ)
    have h2 := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.2 hg, finrank_top, LinearMap.exact_iff.1 hex, hQ] at h2
    rw [hP] at h1
    have hinj : Function.Injective (f.baseChange κ) ↔
        Module.finrank κ (LinearMap.ker (f.baseChange κ)) = 0 := by
      rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
    rw [hinj]
    -- `dim ker + dim range = l`, `dim coker + dim range = m`
    generalize Module.finrank κ (LinearMap.ker (f.baseChange κ)) = a at h1 ⊢
    generalize Module.finrank κ (LinearMap.range (f.baseChange κ)) = b at h1 h2
    generalize Module.finrank κ (κ ⊗[R] (Q ⧸ LinearMap.range f)) = c at h2 ⊢
    lia
  have : {p : PrimeSpectrum R | ¬ Function.Injective (f.baseChange p.asIdeal.ResidueField)} =
      (fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[R] (Q ⧸ LinearMap.range f))) ⁻¹' Set.Ici (m + 1 - l) :=
    Set.ext fun p ↦ key p
  rw [this]
  exact (Module.upperSemicontinuous_finrank_residueField_tensorProduct).isClosed_preimage _

/-- Injectivity of a base change is invariant under an isomorphism of the coefficient algebra. -/
theorem injective_baseChange_congr {K K' : Type*} [CommRing K] [Algebra R K] [CommRing K']
    [Algebra R K'] (e : K ≃ₐ[R] K') :
    Function.Injective (f.baseChange K) ↔ Function.Injective (f.baseChange K') := by
  let EP : K ⊗[R] P ≃ₗ[R] K' ⊗[R] P := TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl R P)
  let EQ : K ⊗[R] Q ≃ₗ[R] K' ⊗[R] Q := TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl R Q)
  have hcomm : ∀ x, EQ (f.baseChange K x) = f.baseChange K' (EP x) := fun x ↦ by
    induction x with
    | tmul c p => simp [EP, EQ]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have : ⇑(f.baseChange K') ∘ ⇑EP = ⇑EQ ∘ ⇑(f.baseChange K) := funext fun x ↦ (hcomm x).symm
  rw [← Function.Injective.of_comp_iff' (f.baseChange K') EP.bijective, this,
    Function.Injective.of_comp_iff EQ.injective]

/-- At a maximal ideal `𝔪`, injectivity on the fibre may be tested over any field onto which the
ring surjects with kernel `𝔪`, the residue field being that quotient. -/
theorem injective_baseChange_residueField_iff_of_surjective {K : Type*} [Field K] [Algebra R K]
    (hK : Function.Surjective (algebraMap R K)) (𝔪 : Ideal R) [𝔪.IsMaximal]
    (h𝔪 : RingHom.ker (algebraMap R K) = 𝔪) :
    Function.Injective (f.baseChange 𝔪.ResidueField) ↔ Function.Injective (f.baseChange K) := by
  let e₁ : (R ⧸ 𝔪) ≃ₐ[R] K :=
    (Ideal.quotientEquivAlgOfEq R h𝔪.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R K) hK)
  let e₂ : (R ⧸ 𝔪) ≃ₐ[R] 𝔪.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom R (R ⧸ 𝔪) 𝔪.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField 𝔪)
  exact f.injective_baseChange_congr (e₂.symm.trans e₁)

end LinearMap
