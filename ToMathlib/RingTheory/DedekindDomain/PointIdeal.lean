module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ToMathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import ToMathlib.RingTheory.Spectrum.Prime.FreeLocus
public import ToMathlib.RingTheory.Spectrum.Prime.Semicontinuity
public import ToMathlib.RingTheory.FiniteStability
public import ToMathlib.RingTheory.Localization.Away.Basic
public import ToMathlib.RingTheory.Nullstellensatz
public import ToMathlib.RingTheory.TensorProduct.IsDomain
public import ToMathlib.RingTheory.TensorProduct.PointIdeal

@[expose] public section

/-!
# Points of a smooth affine curve as Cartier divisors, and the universal divisor

Destined for a new file `Mathlib/RingTheory/DedekindDomain/PointIdeal.lean`, above
`Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean`, `Mathlib/LinearAlgebra/Dual/Lemmas.lean`,
`Mathlib/RingTheory/FiniteStability.lean`, `Mathlib/RingTheory/Localization/Away/Basic.lean`,
`Mathlib/RingTheory/Spectrum/Prime/FreeLocus.lean`,
`Mathlib/RingTheory/Nullstellensatz.lean`,
`Mathlib/RingTheory/TensorProduct/IsDomain.lean` and
`Mathlib/RingTheory/TensorProduct/PointIdeal.lean`. Being a new file it costs no import of an
existing one.

Let `O` be a Dedekind domain of finite type over an algebraically closed field `k`, not a field
(a smooth affine curve), and `R` a domain of finite type over `k`. An `R`-point `x : O →ₐ[k] R` of
the curve is a family of points parametrised by `Spec R`, and its ideal `pointIdeal x ⊆ R ⊗[k] O`
is the ideal of its graph.

* `Algebra.TensorProduct.invertible_pointIdeal`: **the ideal of a point is invertible** — the
  graph of a family of points of a smooth curve is a relative effective Cartier divisor. By
  `Ideal.invertible_of_forall_exists_le_span_singleton_sup_mul` it suffices that the ideal be
  nonzero and cyclic modulo `𝔫 · pointIdeal x` at every maximal ideal `𝔫` containing it. Such a
  maximal ideal is a `k`-point `(z, φ)` of `Spec R ×ₖ Spec O` with `φ = z ∘ x`
  (`Ideal.exists_algHom_ker_eq_of_isMaximal`), and the generator is `1 ⊗ π - x π ⊗ 1` for a
  uniformizer `π` at `φ`: the cotangent space of `O` at `φ` is the line spanned by `π`
  (`Ideal.exists_span_singleton_sup_sq_eq`), and the generators `1 ⊗ a - x a ⊗ 1` obey the Leibniz
  rule, which puts the contribution of `𝔪 ^ 2` into `𝔫 · pointIdeal x`. No Kähler differentials,
  no localization and no base change are needed.
* `Algebra.TensorProduct.finite_quotient_prod_pow_pointIdeal`,
  `projective_quotient_prod_pow_pointIdeal`, `rankAtStalk_quotient_prod_pow_pointIdeal` and
  `finrank_quotient_prod_pow_pointIdeal`: **the universal divisor**. For points `xᵢ` with
  multiplicities `eᵢ`, the quotient `(R ⊗[k] O) ⧸ ∏ (pointIdeal xᵢ) ^ eᵢ` — the functions on the
  divisor `∑ eᵢ [xᵢ]` of the family of curves `Spec R ×ₖ Spec O → Spec R` — is a finite projective
  `R`-module of rank `∑ eᵢ` (`AlgHom.finite_and_projective_quotient_prod_pow_ker`), of dimension
  `∑ eᵢ` over a field.
-/

open TensorProduct

namespace Algebra.TensorProduct

variable {k O R : Type*} [Field k] [CommRing O] [Algebra k O] [CommRing R] [Algebra k R]

/-! The generators `1 ⊗ a - x a ⊗ 1` of the ideal of a point are additive, vanish on the
constants, and satisfy the Leibniz rule modulo the ideal. -/

private theorem gen_add (x : O →ₐ[k] R) (a b : O) :
    (1 : R) ⊗ₜ[k] (a + b) - x (a + b) ⊗ₜ[k] (1 : O) =
      ((1 : R) ⊗ₜ[k] a - x a ⊗ₜ[k] (1 : O)) + ((1 : R) ⊗ₜ[k] b - x b ⊗ₜ[k] (1 : O)) := by
  rw [tmul_add, map_add, add_tmul]
  abel

private theorem gen_sub (x : O →ₐ[k] R) (a b : O) :
    (1 : R) ⊗ₜ[k] (a - b) - x (a - b) ⊗ₜ[k] (1 : O) =
      ((1 : R) ⊗ₜ[k] a - x a ⊗ₜ[k] (1 : O)) - ((1 : R) ⊗ₜ[k] b - x b ⊗ₜ[k] (1 : O)) := by
  rw [tmul_sub, map_sub, sub_tmul]
  abel

private theorem gen_algebraMap (x : O →ₐ[k] R) (c : k) :
    (1 : R) ⊗ₜ[k] algebraMap k O c - x (algebraMap k O c) ⊗ₜ[k] (1 : O) = 0 := by
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one (A := O),
    Algebra.algebraMap_eq_smul_one (A := R), tmul_smul, ← smul_tmul', sub_self]

private theorem gen_mul (x : O →ₐ[k] R) (a b : O) :
    (1 : R) ⊗ₜ[k] (a * b) - x (a * b) ⊗ₜ[k] (1 : O) =
      ((1 : R) ⊗ₜ[k] a) * ((1 : R) ⊗ₜ[k] b - x b ⊗ₜ[k] (1 : O)) +
        (x b ⊗ₜ[k] (1 : O)) * ((1 : R) ⊗ₜ[k] a - x a ⊗ₜ[k] (1 : O)) := by
  simp only [mul_sub, tmul_mul_tmul, mul_one, one_mul, map_mul]
  rw [mul_comm (x b) (x a)]
  ring

variable [IsAlgClosed k] [IsDedekindDomain O] [Algebra.FiniteType k O] [IsDomain R]
  [Algebra.FiniteType k R]

omit [IsDomain R] in
/-- **The fibre of the ideal of a point at a maximal ideal containing it is a line.** The maximal
ideal `𝔫 ⊇ pointIdeal x` is a `k`-point `w` of `R ⊗[k] O`, restricting to the `k`-point
`φ = w ∘ x` of `O`; for a uniformizer `π` at `φ`, every generator `1 ⊗ a - x a ⊗ 1` is congruent
to a multiple of `1 ⊗ π - x π ⊗ 1` modulo `𝔫 · pointIdeal x`. -/
theorem exists_pointIdeal_le_span_singleton_sup_mul (hO : ¬ IsField O) (x : O →ₐ[k] R)
    {𝔫 : Ideal (R ⊗[k] O)} [𝔫.IsMaximal] (h𝔫 : pointIdeal x ≤ 𝔫) :
    ∃ f ∈ pointIdeal x, pointIdeal x ≤ Ideal.span {f} ⊔ 𝔫 * pointIdeal x := by
  -- the maximal ideal is a `k`-point `w`, and `x` followed by `w` is a `k`-point `φ` of `O`
  obtain ⟨w, hw⟩ := Ideal.exists_algHom_ker_eq_of_isMaximal k 𝔫
  set φ : O →ₐ[k] k := w.comp Algebra.TensorProduct.includeRight with hφ
  have hmem : ∀ a : O, φ a = 0 → (1 : R) ⊗ₜ[k] a ∈ 𝔫 ∧ x a ⊗ₜ[k] (1 : O) ∈ 𝔫 := fun a ha ↦ by
    have h1 : (1 : R) ⊗ₜ[k] a ∈ 𝔫 := by
      rw [← hw, RingHom.mem_ker]
      exact ha
    refine ⟨h1, ?_⟩
    have := 𝔫.sub_mem h1 (h𝔫 (one_tmul_sub_tmul_one_mem_pointIdeal x a))
    rwa [sub_sub_cancel] at this
  -- the maximal ideal of `O` at the point, and a generator `π` of its cotangent line
  have hφ𝔪 : (RingHom.ker φ).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective φ fun c ↦
      ⟨algebraMap k O c, by rw [φ.commutes, Algebra.algebraMap_self, RingHom.id_apply]⟩
  obtain ⟨π, hπ, hπ2⟩ :=
    Ideal.exists_span_singleton_sup_sq_eq (Ideal.bot_lt_of_maximal (RingHom.ker φ) hO).ne'
  refine ⟨(1 : R) ⊗ₜ[k] π - x π ⊗ₜ[k] (1 : O), one_tmul_sub_tmul_one_mem_pointIdeal x π, ?_⟩
  -- the generators at elements of `𝔪 ^ 2` lie in `𝔫 · pointIdeal x`, by the Leibniz rule
  have hsq : ∀ m ∈ RingHom.ker φ ^ 2,
      (1 : R) ⊗ₜ[k] m - x m ⊗ₜ[k] (1 : O) ∈ 𝔫 * pointIdeal x := fun m hm ↦ by
    rw [pow_two] at hm
    refine Submodule.mul_induction_on hm (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
    · rw [gen_mul]
      exact add_mem (Ideal.mul_mem_mul (hmem a ha).1 (one_tmul_sub_tmul_one_mem_pointIdeal x b))
        (Ideal.mul_mem_mul (hmem b hb).2 (one_tmul_sub_tmul_one_mem_pointIdeal x a))
    · rw [gen_add]
      exact add_mem ha hb
  intro z hz
  rw [pointIdeal_eq_span] at hz
  refine Ideal.span_le.2 ?_ hz
  rintro _ ⟨a, rfl⟩
  change (1 : R) ⊗ₜ[k] a - x a ⊗ₜ[k] (1 : O) ∈ Ideal.span {_} ⊔ 𝔫 * pointIdeal x
  -- `a - φ a = b π + m` with `m ∈ 𝔪 ^ 2`
  have ha : a - algebraMap k O (φ a) ∈ Ideal.span {π} ⊔ RingHom.ker φ ^ 2 := by
    rw [hπ2, RingHom.mem_ker, map_sub, φ.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  obtain ⟨y, hy, m, hm, hsum⟩ := Submodule.mem_sup.1 ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  -- so `d a = d (b π) + d m`, and `d (b π) = (1 ⊗ b) d π + (x π ⊗ 1) d b`
  have hda : (1 : R) ⊗ₜ[k] a - x a ⊗ₜ[k] (1 : O) =
      ((1 : R) ⊗ₜ[k] b) * ((1 : R) ⊗ₜ[k] π - x π ⊗ₜ[k] (1 : O)) +
        (x π ⊗ₜ[k] (1 : O)) * ((1 : R) ⊗ₜ[k] b - x b ⊗ₜ[k] (1 : O)) +
        ((1 : R) ⊗ₜ[k] m - x m ⊗ₜ[k] (1 : O)) := by
    rw [← gen_mul, ← gen_add, hsum, gen_sub, gen_algebraMap, sub_zero]
  rw [hda]
  refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
    (Submodule.mem_sup_right (hsq m hm))
  · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · exact Ideal.mul_mem_mul (hmem π (RingHom.mem_ker.1 hπ)).2
      (one_tmul_sub_tmul_one_mem_pointIdeal x b)

omit [IsAlgClosed k] [Algebra.FiniteType k O] [Algebra.FiniteType k R] in
/-- The ideal of a point of a curve that is not a field is nonzero: a nonzero element `a` of a
maximal ideal of `O` is not a constant, so a linear functional `ℓ` vanishing on the constants
with `ℓ a ≠ 0` sends `1 ⊗ a - x a ⊗ 1` to `ℓ a ≠ 0`. -/
theorem pointIdeal_ne_bot (hO : ¬ IsField O) (x : O →ₐ[k] R) : pointIdeal x ≠ ⊥ := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal O
  obtain ⟨a, ha𝔪, ha0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.bot_lt_of_maximal 𝔪 hO).ne'
  have ha : a ∉ (1 : Submodule k O) := by
    rw [Submodule.mem_one]
    rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := by
      rintro rfl
      exact ha0 (map_zero _)
    exact h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem _ ha𝔪
      ((algebraMap k O).isUnit_map (isUnit_iff_ne_zero.2 hc)))
  obtain ⟨ℓ, hℓa, hℓ1⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  have hℓ1' : ℓ 1 = 0 := by
    have h := Submodule.mem_map_of_mem (f := ℓ) (Submodule.one_le.1 le_rfl)
    rwa [hℓ1, Submodule.mem_bot] at h
  intro hI
  have h := hI ▸ one_tmul_sub_tmul_one_mem_pointIdeal x a
  rw [Ideal.mem_bot] at h
  have h' := congrArg (_root_.TensorProduct.rid k R ∘ LinearMap.lTensor R ℓ) h
  simp only [Function.comp_apply, map_sub, LinearMap.lTensor_tmul, _root_.TensorProduct.rid_tmul,
    hℓ1', zero_smul, sub_zero, map_zero] at h'
  exact hℓa ((algebraMap k R).injective (by rwa [Algebra.algebraMap_eq_smul_one, map_zero]))

omit [IsAlgClosed k] [IsDedekindDomain O] [IsDomain R] in
theorem pointIdeal_fg (x : O →ₐ[k] R) : (pointIdeal x).FG :=
  have := Algebra.FiniteType.isNoetherianRing k (R ⊗[k] O)
  IsNoetherian.noetherian _

/-- **The ideal of a point of a smooth affine curve is invertible**: the graph of a family of
points, parametrised by a domain of finite type, is a relative effective Cartier divisor. -/
theorem invertible_pointIdeal (hO : ¬ IsField O) (x : O →ₐ[k] R) :
    Module.Invertible (R ⊗[k] O) (pointIdeal x) :=
  Ideal.invertible_of_forall_exists_le_span_singleton_sup_mul (pointIdeal_fg x)
    (pointIdeal_ne_bot hO x) fun _ _ h ↦ exists_pointIdeal_le_span_singleton_sup_mul hO x h

/-- **The diagonal of a smooth affine curve is a Cartier divisor**: the kernel of the multiplication
`O ⊗[k] O → O` is an invertible ideal. -/
theorem invertible_kaehlerDifferential_ideal (hO : ¬ IsField O) :
    Module.Invertible (O ⊗[k] O) (KaehlerDifferential.ideal k O) := by
  rw [← pointIdeal_id]
  exact invertible_pointIdeal hO (AlgHom.id k O)

section UniversalDivisor

variable {ι : Type*} [Fintype ι]

/-- **The universal divisor is finite over the base**: the functions on the divisor `∑ eᵢ [xᵢ]` of
the family of curves `Spec R ×ₖ Spec O → Spec R` form a finite `R`-module. -/
theorem finite_quotient_prod_pow_pointIdeal (hO : ¬ IsField O) (x : ι → (O →ₐ[k] R)) (e : ι → ℕ) :
    Module.Finite R ((R ⊗[k] O) ⧸ ∏ i, pointIdeal (x i) ^ e i) :=
  have : ∀ i, Module.Invertible (R ⊗[k] O) (RingHom.ker (AlgHom.liftEquiv k R O R (x i))) :=
    fun i ↦ invertible_pointIdeal hO (x i)
  (AlgHom.finite_and_projective_quotient_prod_pow_ker Finset.univ
    (fun i ↦ AlgHom.liftEquiv k R O R (x i)) e).1

/-- **The universal divisor is projective over the base**: the functions on the divisor
`∑ eᵢ [xᵢ]` form a projective `R`-module. -/
theorem projective_quotient_prod_pow_pointIdeal (hO : ¬ IsField O) (x : ι → (O →ₐ[k] R))
    (e : ι → ℕ) : Module.Projective R ((R ⊗[k] O) ⧸ ∏ i, pointIdeal (x i) ^ e i) :=
  have : ∀ i, Module.Invertible (R ⊗[k] O) (RingHom.ker (AlgHom.liftEquiv k R O R (x i))) :=
    fun i ↦ invertible_pointIdeal hO (x i)
  (AlgHom.finite_and_projective_quotient_prod_pow_ker Finset.univ
    (fun i ↦ AlgHom.liftEquiv k R O R (x i)) e).2

/-- **The universal divisor has rank the total multiplicity** at every point of the base. -/
theorem rankAtStalk_quotient_prod_pow_pointIdeal (hO : ¬ IsField O) (x : ι → (O →ₐ[k] R))
    (e : ι → ℕ) (p : PrimeSpectrum R) :
    Module.rankAtStalk ((R ⊗[k] O) ⧸ ∏ i, pointIdeal (x i) ^ e i) p = ∑ i, e i :=
  have : ∀ i, Module.Invertible (R ⊗[k] O) (RingHom.ker (AlgHom.liftEquiv k R O R (x i))) :=
    fun i ↦ invertible_pointIdeal hO (x i)
  AlgHom.rankAtStalk_quotient_prod_pow_ker Finset.univ (fun i ↦ AlgHom.liftEquiv k R O R (x i)) e p

/-- **On a fibre**: for `k`-points `xᵢ` of the curve, the functions on the divisor `∑ eᵢ [xᵢ]` form
a `k`-vector space of dimension `∑ eᵢ`. -/
theorem finrank_quotient_prod_pow_pointIdeal (hO : ¬ IsField O) (x : ι → (O →ₐ[k] k))
    (e : ι → ℕ) :
    Module.finrank k ((k ⊗[k] O) ⧸ ∏ i, pointIdeal (x i) ^ e i) = ∑ i, e i :=
  have : ∀ i, Module.Invertible (k ⊗[k] O) (RingHom.ker (AlgHom.liftEquiv k k O k (x i))) :=
    fun i ↦ invertible_pointIdeal hO (x i)
  AlgHom.finrank_quotient_prod_pow_ker Finset.univ (fun i ↦ AlgHom.liftEquiv k k O k (x i)) e

/-- The same, with the functions on the divisor `∑ eᵢ [wᵢ]` written as `O ⧸ ∏ 𝔪ᵢ ^ eᵢ`, for `𝔪ᵢ`
the maximal ideal of the `k`-point `wᵢ`. -/
theorem finrank_quotient_prod_pow_ker (hO : ¬ IsField O) (w : ι → (O →ₐ[k] k)) (e : ι → ℕ) :
    Module.finrank k (O ⧸ ∏ i, RingHom.ker (w i) ^ e i) = ∑ i, e i := by
  rw [← (quotientProdPowPointIdealEquivQuotient Finset.univ w e).toLinearEquiv.finrank_eq]
  exact finrank_quotient_prod_pow_pointIdeal hO w e

/-- **The fibre of the universal divisor at every point of the base has dimension the total
multiplicity.** -/
theorem finrank_residueField_tensorProduct_quotient_prod_pow_pointIdeal (hO : ¬ IsField O)
    (x : ι → (O →ₐ[k] R)) (e : ι → ℕ) (p : PrimeSpectrum R) :
    Module.finrank p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[R] ((R ⊗[k] O) ⧸ ∏ i, pointIdeal (x i) ^ e i)) = ∑ i, e i :=
  have : ∀ i, Module.Invertible (R ⊗[k] O) (RingHom.ker (AlgHom.liftEquiv k R O R (x i))) :=
    fun i ↦ invertible_pointIdeal hO (x i)
  AlgHom.finrank_residueField_tensorProduct_quotient_prod_pow_ker Finset.univ
    (fun i ↦ AlgHom.liftEquiv k R O R (x i)) e p

/-- **The universal divisor is free on a neighbourhood of every point of the base**: for a prime
`p` of `R` there is `f ∉ p` such that the universal divisor of the `R[1/f]`-points `xᵢ` has a basis
of size `∑ eᵢ` over `R[1/f]` (`Module.exists_notMem_and_free_localizationAway_tensorProduct`,
read through the fibre identification `quotientProdPowPointIdealBaseChangeEquiv`). -/
theorem exists_notMem_and_nonempty_basis_localizationAway (hO : ¬ IsField O)
    (x : ι → (O →ₐ[k] R)) (e : ι → ℕ) (p : PrimeSpectrum R) :
    ∃ f ∉ p.asIdeal, Nonempty (Module.Basis (Fin (∑ i, e i)) (Localization.Away f)
      ((Localization.Away f ⊗[k] O) ⧸ ∏ i,
        pointIdeal ((IsScalarTower.toAlgHom k R (Localization.Away f)).comp (x i)) ^ e i)) := by
  have := finite_quotient_prod_pow_pointIdeal hO x e
  have := projective_quotient_prod_pow_pointIdeal hO x e
  obtain ⟨f, hf, hfree, hrank⟩ := Module.exists_notMem_and_free_localizationAway_tensorProduct
    (M := (R ⊗[k] O) ⧸ ∏ i, pointIdeal (x i) ^ e i) p
  refine ⟨f, hf, ?_⟩
  have : IsDomain (Localization.Away f) :=
    Localization.Away.isDomain_of_ne_zero fun h ↦ hf (h ▸ p.asIdeal.zero_mem)
  let E := (quotientProdPowPointIdealBaseChangeEquiv Finset.univ x e
    (T := Localization.Away f)).toLinearEquiv
  have : Module.Free (Localization.Away f) ((Localization.Away f ⊗[k] O) ⧸
      ∏ i, pointIdeal ((IsScalarTower.toAlgHom k R (Localization.Away f)).comp (x i)) ^ e i) :=
    Module.Free.of_equiv E
  have := finite_quotient_prod_pow_pointIdeal hO
    (fun i ↦ (IsScalarTower.toAlgHom k R (Localization.Away f)).comp (x i)) e
  refine ⟨Module.finBasisOfFinrankEq _ _ ?_⟩
  rw [← E.finrank_eq, hrank, rankAtStalk_quotient_prod_pow_pointIdeal hO x e]

end UniversalDivisor

/-! ### The locus where a section vanishes on the universal divisor -/

section Evaluation

variable {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] (φ : V →ₗ[k] O) (x : ι → (O →ₐ[k] R)) (e : ι → ℕ)

omit [IsAlgClosed k] [IsDedekindDomain O] [Algebra.FiniteType k O] [Algebra.FiniteType k R]
  [FiniteDimensional k V] in
/-- Every fibre of the free module `R ⊗[k] V` has dimension `dim V`. -/
theorem finrank_residueField_tensorProduct_baseChange (p : PrimeSpectrum R) :
    Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] (R ⊗[k] V)) =
      Module.finrank k V := by
  rw [Module.finrank_baseChange, Module.finrank_baseChange]

/-- **The locus where some nonzero section vanishes on the divisor is closed**: the primes of the
base at which the evaluation fails to be injective on the fibres form a closed set, because the
universal divisor has constant fibre dimension `∑ eᵢ`. -/
theorem isClosed_setOf_not_injective_evalDivisor_baseChange (hO : ¬ IsField O) :
    IsClosed {p : PrimeSpectrum R |
      ¬ Function.Injective ((evalDivisor φ x e).baseChange p.asIdeal.ResidueField)} :=
  have := finite_quotient_prod_pow_pointIdeal hO x e
  (evalDivisor φ x e).isClosed_setOf_not_injective_baseChange_residueField
    (finrank_residueField_tensorProduct_baseChange (V := V))
    (finrank_residueField_tensorProduct_quotient_prod_pow_pointIdeal hO x e)

omit [IsAlgClosed k] [IsDedekindDomain O] [Algebra.FiniteType k O] [IsDomain R]
  [Algebra.FiniteType k R] [FiniteDimensional k V] in
/-- **The fibre criterion.** At the `k`-point `z` of the base, the evaluation is injective on the
fibre exactly when no nonzero section vanishes on the divisor `∑ eᵢ [z ∘ xᵢ]` of `k`-points, that
is, lies in `∏ 𝔪ᵢ ^ eᵢ` for `𝔪ᵢ` the maximal ideal of `z ∘ xᵢ`. -/
theorem injective_evalDivisor_baseChange_iff (z : R →ₐ[k] k) (p : PrimeSpectrum R)
    (hp : p.asIdeal = RingHom.ker z) :
    Function.Injective ((evalDivisor φ x e).baseChange p.asIdeal.ResidueField) ↔
      ∀ v : V, φ v ∈ ∏ i, RingHom.ker (z.comp (x i)) ^ e i → v = 0 := by
  -- `k` as an `R`-algebra through `z`
  let _ : Algebra R k := z.toRingHom.toAlgebra
  have : IsScalarTower k R k := IsScalarTower.of_algebraMap_eq fun c ↦ (z.commutes c).symm
  have hsurj : Function.Surjective (algebraMap R k) := fun c ↦ ⟨algebraMap k R c, z.commutes c⟩
  have : p.asIdeal.IsMaximal := hp ▸ RingHom.ker_isMaximal_of_surjective z hsurj
  have hz : IsScalarTower.toAlgHom k R k = z := AlgHom.ext fun _ ↦ rfl
  rw [(evalDivisor φ x e).injective_baseChange_residueField_iff_of_surjective hsurj p.asIdeal
    hp.symm]
  -- through `k ⊗[R] (R ⊗[k] V) ≃ V` and the fibre of the universal divisor at `z`, the
  -- base-changed evaluation is `v ↦ φ v mod ∏ 𝔪ᵢ ^ eᵢ`
  let G : k ⊗[R] (R ⊗[k] V) ≃ₗ[k] V :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange k R k k V).trans
      (_root_.TensorProduct.lid k V)
  let Fq := (quotientProdPowPointIdealBaseChangeEquiv Finset.univ x e (T := k)).toLinearEquiv.trans
    (quotientProdPowPointIdealEquivQuotient Finset.univ
      (fun i ↦ (IsScalarTower.toAlgHom k R k).comp (x i)) e).toLinearEquiv
  have hcomp : ⇑Fq ∘ ⇑((evalDivisor φ x e).baseChange k) ∘ ⇑G.symm =
      fun v ↦ Ideal.Quotient.mk _ (φ v) := by
    funext v
    simp [G, Fq]
  rw [← Function.Injective.of_comp_iff' _ G.symm.bijective,
    ← Function.Injective.of_comp_iff Fq.injective, hcomp]
  rw [hz]
  constructor
  · intro h v hv
    refine h (show Ideal.Quotient.mk _ (φ v) = Ideal.Quotient.mk _ (φ 0) from ?_)
    rw [map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hv
  · intro h v w hvw
    have := Ideal.Quotient.eq.1 hvw
    rw [← map_sub] at this
    exact sub_eq_zero.1 (h _ this)

end Evaluation

end Algebra.TensorProduct
