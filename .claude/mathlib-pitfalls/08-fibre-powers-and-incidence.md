# Pitfalls 8: fibre powers, the ideal of a point, the incidence (G3, G4)

Source: `records/20260922_013530`, follow-ups 17–19.

**Tensor products and ideals**
- `TensorProduct.induction_on` is deprecated; the eliminator has only `tmul` and `add` (`| zero =>`
  is "Invalid alternative name"). `clear` hypotheses mentioning the variable first.
- `Algebra.TensorProduct.liftEquiv` (a pair of commuting maps, `TensorProduct/Maps.lean`) ≠
  `AlgHom.liftEquiv` (`(A →ₐ[R] B) ≃ (S ⊗[R] A →ₐ[S] B)`, `liftEquiv_tmul : s ⊗ₜ a ↦ s • f a`).
- `Algebra.TensorProduct.rightAlgebra` is not global: `attribute [local instance]` it; its
  `algebraMap` unfolds via `RingHom.algebraMap_toAlgebra` to `includeRight`.
- `Algebra.FiniteType B (B ⊗[R] A)` is in `RingTheory/FiniteStability.lean`; `Module.Finite.prod`
  in `RingTheory/Finiteness/Prod.lean`; the tensor/quotient files reach neither.
- `I.map f` (`I : Ideal S`, `f` linear) is `Ideal.map`: write `Submodule.map f I`.
- `RingHom.mem_ker.1` (the map is implicit); `RingHom.ker_isPrime z` is not an instance.
- No `Submodule.smul_eq_mul`: `𝔫 • I` and `𝔫 * I` are defeq (`exact`, `Iff.rfl`). `IsUnit.unit h`
  has `val` defeq `a`. `Ideal.eq_prime_pow_of_succ_lt_of_le` wants `P ^ (i + 1) < I`.
- `nontrivial_of_algebraMap_injective_of_flat_left` takes `R A B`, `Polynomial.not_isField` the
  ring, explicitly; `Module.finitePresentation_of_finite` is no instance.
- `N ≤ (…).restrictScalars R |>.comap ψ` parses as `(N ≤ …).comap`.
- With `Algebra R k := z.toAlgebra`, `IsScalarTower.toAlgHom k R k = z` is
  `AlgHom.ext fun _ ↦ rfl` (`rw` it). `AlgEquiv.coe_algHom` → `coe_toAlgHom`.
- `rw` of an `AlgEquiv`'s definition spelled with `pointIdeal` vs `RingHom.ker (liftEquiv …)`: "not
  type-correct under the `implicit` transparency", `erw` times out; `tensorQuotientEquiv_apply_tmul`,
  `quotientEquivAlgOfEq_mk`, `quotientEquivAlg_mk` are `rfl`, so the computation is `rfl`.

**Categories, schemes, `Over`**
- `braidedAlgSpec` is not found at `R = CommRingCat.of k` (restated in
  `ToMathlib/AlgebraicGeometry/Group/Affine.lean`); `MonoidalCategory (CommAlgCat R)ᵒᵖ` resolves
  to `monoidalCategoryOp`.
- Schemes defined by `def` stop `rw` across a composite ("not type-correct under the `implicit`
  transparency"): `curve` is an `abbrev`; for `(Over.mk f).left` use `change`/`congrArg`.
- Instance search does not see through `Over.Hom.left`: `IsIso e.inv.left` is
  `(Over.forget _).map_isIso _`; `inferInstanceAs` for `IsOpenImmersion (chartι …).left`.
- `(chartPow hs hs0 N).left`'s source is `((algSpec _).obj _).left` (a `PrimeSpectrum` only at
  default transparency): define `chartPowLeft` with the clean source and use it everywhere.
- `@[reducible]` recursive `tensorPow` lets `simp` split `X^{⊗(n+1)}`; `Fin.lastCases` needs
  `Fin.lastCases_last`/`_castSucc` in `simp only`.
- `[MonoidalCategory C]` and `[CartesianMonoidalCategory C]` as section variables are a diamond
  (`linter.overlappingInstances`): separate `variable` for the Cartesian section.
- No `Over.comp_left_apply` (`rfl`); no `Continuous.isClosed_preimage` (`IsClosed.preimage hf h`);
  `IsClosed.exists_closed_singleton` gives `∃ x, x ∈ S ∧ IsClosed {x}`.

**Supports, fibres, finsets**
- `set κ := p.asIdeal.ResidueField` (an `abbrev`) breaks `lia`; `clear_value κ` loses `Semiring κ`:
  `generalize Module.finrank κ ↥(ker f) = a at h1 ⊢`, then `lia`.
- `Module.mem_support_iff_nontrivial_residueField_tensorProduct` in `rw … at` and
  `Module.support_eq_zeroLocus ▸` are stuck at `Module.Finite ?m ?m`: use the term form
  `fun h ↦ hq ((… q).2 h)` and `have … := by rw [Module.support_eq_zeroLocus]; exact …`.
- `(riemannRochSpace_one_smul A).ge hs`, not `(one_smul ℕ A).symm ▸ hs`.
- `h ▸ ⟨_, _⟩` with a set equation: "neither side … mentioned": `(Set.ext_iff.1 h x).1 ⟨_, _⟩`.
- `Finset.prod_fiberwise` needs `Fintype` fibres: `prod_fiberwise_of_maps_to` with `s.image g`.
  `∑ i ∈ s with v i = w, …` in a statement needs `[DecidableEq (HeightOneSpectrum A)]`.
- `inf_prime_pow_eq_prod` → `inf_pow_eq_prod_of_prime`; `HeightOneSpectrum.inf_pow_eq_prod`; both
  want distinct primes.
- `Fin.append_castAdd_natAdd` through `show … from` needs `(f := …)`; `Subtype.ext hzd` against
  `⟨_, _⟩ = d` needs the subtype value explicit.

**Mathlib has**
- Algebra: `IsAlgClosed.algebraMap_bijective_of_isIntegral`, `isJacobsonRing_of_finiteType`,
  `TensorProduct.map_injective_of_flat_flat`, `KaehlerDifferential.isLocalizedModule_map`
  (instance, `Etale/Kaehler.lean`), `span_range_map_derivation_of_isLocalization`,
  `Module.projective_of_localization_maximal'`, `IsPrincipalIdealRing.ringKrullDim_eq_one`.
- `Module.Invertible` (`RingTheory/PicardGroup.lean`: base change, `free_iff_linearEquiv`,
  `finrank_eq_one`, units of `Submodule R A` via `Submodule.tensorInvEquiv`),
  `Subsingleton (CommRing.Pic R)` for finite `MaximalSpectrum` (invertible ⇒ free, semilocal);
  `Ideal.exists_mem_pow_notMem_pow_succ`, `Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup`
  (Nakayama), `Ideal.IsMaximal.exists_inv`, `Algebra.TensorProduct.tensorQuotientEquiv`,
  `Ideal.mapHom`, `Module.rankAtStalk_eq` (fibre dimension, finite flat).
- Semicontinuity and fibres: `UpperSemicontinuous` (`Topology/Semicontinuity/Basic.lean`),
  `Module.support_eq_zeroLocus`, `lTensor_exact` (root), `LinearMap.liftBaseChange`,
  `Algebra.TensorProduct.cancelBaseChange`, `Ideal.bijective_algebraMap_quotient_residueField`.
- Schemes: `Proj.awayι_preimage_basicOpen` (find a point of `awayι`), `Proj.opensRange_awayι`,
  `HomogeneousLocalization.Away.mk_surjective`/`isLocalizationElem`, `IsOpenImmersion.lift`,
  `algSpec` braided monoidal (`μ = pullbackSpecIso`), `CommAlgCat R` co-Cartesian,
  `Functor.Monoidal.μ_fst`, `IsProper.of_comp`, `preimage_closedPoints_subset`
  (`Topology/JacobsonSpace.lean`).

**Mathlib lacks** (now in `ToMathlib/`): Nullstellensatz beyond `MvPolynomial`; tensor product of
domains over an algebraically closed field is a domain; its dimension; rank of the differentials of
a Dedekind domain; dimension one beyond PIDs; tensor powers in a monoidal category; closed points
of a fibre product; holomorphy rings; `Module.Projective.trans`; `Algebra.FiniteType R (A ⊗[R] B)`;
"locally free of rank one ⇒ `Module.Invertible`"; the kernel of an algebra retraction; upper
semicontinuity of the fibre dimension; closed points of `Spec` as `k`-points; membership in a
product of prime powers with repetitions; projection of a fibre power; gluing of `closedPoints`.
