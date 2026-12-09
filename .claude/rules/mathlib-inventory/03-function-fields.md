---
paths:
  - "ToMathlib/**"
  - "ToMathlib.lean"
  - "HeltonVinnikov/**"
  - "HeltonVinnikov.lean"
---

# Mathlib inventory 3: function fields, dimension, the curve, the incidence, divisibility

What this pin of Mathlib has and lacks for the areas of pitfalls `05`, `07`, `08` and `09`
(`.claude/mathlib-pitfalls/`), moved here from those files; names already in `ToMathlib/` are
marked. Add a name confirmed present or missing to the section of its area.

## From pitfalls 5: function fields — places, divisors, Riemann–Roch, class group (M2–M4)

**Mathlib has**: order of vanishing — `Ring.ord`, `Ring.ordFrac` (`ordFrac_eq_valuation_inv`,
`ordFrac_add`, `ordFrac_irreducible`, `associated_of_ordFrac_eq`,
`isUnit_iff_ordFrac_one_of_isDiscreteValuationRing`), `AlgebraicGeometry.Scheme.ord` (do not build
one from `FractionalIdeal.count`); `valuationSubringAtPrime` (+ instances, `_eq_valuationSubring`),
`exists_primeCompl_mul_eq_of_integer`, `eq_of_valuation_isEquiv_valuation`,
`ValuationSubring.mem_or_inv_mem`/`mem_nonunits_iff_or`/`primeSpectrumEquiv`,
`LocalSubring.exists_le_valuationSubring`, `Valuation.transcendental_of_ne_one`,
`IsDiscreteValuationRing.exists_lift_of_le_one`/`maximalIdeal`/`map_algebraMap_eq_valuationSubring`,
`HeightOneSpectrum.valuation_eq_one_iff_notMem`; `Polynomial.algEquivOfTranscendental`,
`RatFunc.algEquivOfTranscendental`, `RatFunc.adjoin_X`, `IsAlgebraic.inv_iff`,
`IsAlgebraic.adjoin_singleton` with `isAlgebraic_adjoin_iff`,
`FunctionField.finiteDimensional_of_adjoin_transcendental`, `IntermediateField.adjoin_simple_comm`,
scoped `IntermediateField.algebraAdjoinAdjoin` (`IsFractionRing (Algebra.adjoin F S) (adjoin F S)`);
`integralClosure.isDedekindDomain`, `integralClosure.isFractionRing_of_finite_extension`,
`IsIntegralClosure.rank`/`module_free`/`finite`; `Ideal.sum_ramification_inertia_eq_finrank` (any
finite flat extension of a domain), `ramificationIdx_eq_multiplicity`, `inertiaDeg_eq_of_isMaximal`,
`Fintype (p.primesOver B)`, `IsFractionRing.div_surjective`, `PrincipalIdealRing.isMaximal_of_irreducible`;
**Zariski's lemma** `finite_of_finite_type_of_isJacobsonRing` / `finite_of_algHom_finiteType_of_isJacobsonRing`
(bounds residue fields and constants), `Algebra.FiniteType.adjoin_of_finite`,
`Algebra.FiniteType.trans` (`(S := …)`), `algebraicClosure F E`,
`IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic`; `Module.Finite.of_exact`,
`Submodule.dualQuotEquivDualAnnihilator`, `Subspace.dual_finrank_eq`,
`quotientQuotientEquivQuotient`, `Submodule.Quotient.subsingleton_iff`, `Submodule.comap_map_eq`,
`LinearMap.quotKerEquivOfSurjective`, `finrank_quotient_add_finrank`; Noether normalization
`exists_finite_inj_algHom_of_fg`/`exists_integral_inj_algHom_of_fg` and `card_classGroup_eq_one`
(root namespace), `AlgEquiv.ofInjective`, `Algebra.IsIntegral.adjoin`, `Algebra.map_top` +
`AlgHom.map_adjoin`, `IntermediateField.adjoin_toSubalgebra_of_isAlgebraic`,
`Algebra.IsIntegral.finite`, `isField_of_isIntegral_of_isField'`, `Ideal.prime_iff_isPrime`,
`ringKrullDim_eq_zero_of_field` (`KrullDimension/Field.lean`), `ClassGroup.mk_mk0`/`mk_eq_one_iff`,
`FractionalIdeal.count_finsuppProd`, `spanSingleton_inv`.

**Mathlib lacks**: Riemann–Roch, genus, Jacobian, Picard group of a scheme, adeles as repartitions
(all now in `ToMathlib/NumberTheory/FunctionField/`); Krull–Akizuki; invariance of a multiplicity
under localization and equality of equivalent discrete valuations (`Valuation/Discrete/`); a first
isomorphism theorem for two maps out of one module (`LinearAlgebra/Isomorphisms.lean`);
`Module.Finite` transfer to fraction fields (use Zariski); dimension along an integral extension
(`KrullDimension/Integral.lean`).

## From pitfalls 7: dimension theory, the section ring and the curve (G0b–S)

**Mathlib has**
- Dimension: `Algebra.HasGoingUp` (`RingTheory/Ideal/HasGoingUp.lean`, `of_isIntegral`,
  `Ideal.exists_ltSeries_of_hasGoingUp`), `HasGoingDown` (`of_flat`,
  `exists_ltSeries_of_hasGoingDown`), `Ideal.IsIntegral.under_lt_under`,
  `Algebra.IsIntegral.comap_surjective`/`RingHom.…` (lying over, in
  `Spectrum/Prime/Topology.lean`), `Order.krullDim_le_of_strictMono`,
  `krullDim_le_of_strictComono_and_surj` (integral extensions are *not* strictly comono),
  `Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top`,
  `MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite` (`Nat.card`),
  `Polynomial.ringKrullDim_of_isNoetherianRing`, `ringKrullDim_quotient_succ_le_of_nonZeroDivisor`,
  `Ideal.Quotient.factor` (no `factor_surjective`), `Cardinal.toENat_lift`/`toENat_eq_top`,
  `isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic`, `AlgebraicIndependent.map'`.
- Krull's height theorem (`Ideal/KrullsHeightTheorem.lean`); Chevalley
  (`PrimeSpectrum.isConstructible_comap_image`, `isConstructible_range_comap`,
  `isClosed_of_stableUnderSpecialization_of_isConstructible`), open maps
  (`isOpenMap_comap_of_hasGoingDown_of_finitePresentation`,
  `isOpenMap_comap_algebraMap_tensorProduct_of_field`).
- Linear algebra: `Submodule.exists_forall_notMem_of_forall_ne_top` (finitely many proper
  subspaces over an infinite field do not cover: the base-point-free pencil),
  `iUnion_ssubset_of_forall_ne_top_of_card_lt`, `eq_of_le_of_finrank_le`,
  `DirectSum.isInternal_biSup_submodule_of_iSupIndep`, `IsInternal.chooseDecomposition`,
  `exteriorPower.ιMultiDual_apply_ιMulti` (Plücker minors).
- Geometry: `IsProper (Proj.toSpecZero 𝒜)` for `Algebra.FiniteType (𝒜 0) A`, `Proj.map`,
  `Proj.fromOfGlobalSections`, `Proj.basicOpenIsoSpec`/`awayι`/`affineOpenCover` (any positive
  degree), `HomogeneousLocalization.Away.finiteType` (lemma), `HomogeneousIdeal.irrelevant_le`,
  `mem_irrelevant_of_mem`, `pointEquivClosedPoint` (`AlgClosed/Basic.lean`),
  `Ideal.image_subset_nonunits_valuationSubring` (`Valuation/LocalSubring.lean`: a closed point is
  a place), `LocalSubring.exists_le_valuationSubring`, `Surjective.of_universallyClosed_of_isDominant`,
  `UniversallyClosed.of_comp_of_isSeparated`, `IsProper.eq_valuativeCriterion`,
  `GeometricallyIntegral`, `Module.Grassmannian` (a functor, quotient convention; no scheme).
- Algebra: `Algebra.FormallySmooth` (`of_perfectField`, `iff_injective_lTensor_residueField`),
  `KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange` (conormal sequence), Artin–Tate
  `fg_of_fg_of_fg` (`Adjoin/Tower.lean`), `Algebra.IsInvariant.exists_smul_of_under_eq`,
  `IsGeometricallyReduced`.

**Mathlib lacks** (the first three now in `ToMathlib/RingTheory/KrullDimension/`)
- `ringKrullDim = trdeg`, dimension of a dominant map, catenarity; fibre dimension;
  `IsScalarTower S (𝒜 0) R` (now `Algebra/DirectSum/Internal.lean`); gradedness of a homogeneous
  subring, `GradedRing` on `Polynomial`, `ℙⁿ` as a scheme, `IsIntegral (Proj 𝒜)`, dimension of a
  scheme, Cartier divisors, smoothness of a Dedekind domain over a perfect field.

## From pitfalls 8: fibre powers, the ideal of a point, the incidence (G3, G4)

**Mathlib has**
- Algebra: `IsAlgClosed.algebraMap_bijective_of_isIntegral`, `isJacobsonRing_of_finiteType`,
  `TensorProduct.map_injective_of_flat_flat`, `KaehlerDifferential.isLocalizedModule_map`
  (instance, `Etale/Kaehler.lean`), `span_range_map_derivation_of_isLocalization`,
  `Module.projective_of_localization_maximal'`, `IsPrincipalIdealRing.ringKrullDim_eq_one`,
  `Module.Projective.trans` (since v4.36.0, over semirings along any scalar tower).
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
of a fibre product; holomorphy rings; `Algebra.FiniteType R (A ⊗[R] B)`;
"locally free of rank one ⇒ `Module.Invertible`"; the kernel of an algebra retraction; upper
semicontinuity of the fibre dimension; closed points of `Spec` as `k`-points; membership in a
product of prime powers with repetitions; projection of a fibre power; gluing of `closedPoints`.

## From pitfalls 9: dual numbers, dominance, divisibility, change of constants (G5, G6)

**Mathlib has**
- Dimension: `exists_finite_inj_algHom_of_fg`, going down for integral over integrally closed
  (instance, `IntegralClosure/GoingDown.lean`; `MvPolynomial` via
  `UniqueFactorizationMonoid.instIsIntegrallyClosed`), `Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown`,
  `Polynomial.height_eq_height_add_one`, `ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank`
  (ideal in the Jacobson radical), `height_le_ringKrullDim_quotient_add_spanFinrank`,
  `IsLocalization.AtPrime.ringKrullDim_eq_height`, `Ideal.exists_ltSeries_length_eq_height`.
- Algebra: `Algebra.FormallyUnramified` (one field; `of_restrictScalars`, `finite_of_free`),
  `Algebra.EssFiniteType.comp`/`of_comp`, `Ideal.kerLiftAlg`, `IsLocalization.Away.liftAlgHom` (a
  point not killing `f` extends to `S[1/f]`; `Localization.Away.algHomOfNeZero` needs a field),
  `Module.projective_lifting_property`, `KaehlerDifferential.linearMapEquivDerivation`,
  `Module.FinitePresentation.exists_free_localizedModule_powers`,
  `Submodule.spanRank_sup_le_sum_spanRank`, `Module.Projective.exists_dual_eq_one`,
  `JacobsonSpace.closure_inter_closedPoints_eq_closure`, `Finsupp.induction` (cases `zero`,
  `single_add`), `Finsupp.domCongr`.
- `Algebra.trdeg_eq_of_isLocalization` is this library's own (ToMathlib).

**Mathlib lacks** (now in `ToMathlib/`): full height of maximal ideals of a f.g. domain; Krull's
bound through a point; dominance from a vanishing cotangent space; the flow of a derivation;
`k[ε] ⊗ M`; infinitely many places; freeness on a basic open; `dim S[1/f] = dim S`; first-order
points as derivations; a derivation lowers ideal powers; `span {π} ⊔ P² = P`; ultrametric
equality; residue field of a place over `k = k̄`; `⊥` of `k = k̄` is algebraically closed.
