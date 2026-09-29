# Pitfalls 5: function fields — places, divisors, Riemann–Roch, class group (M2–M4)

Source: `records/20260922_013530` (first to eighth follow-ups).

**Valuations and places**
- `SetLike`'s injectivity field is `coe_injective` (`coe_injective'` deprecated); `Function.Injective`
  binds strict-implicitly, so use the term `fun p q h ↦ …`, not `rintro`.
- `ValuationSubring.eq_of_le_of_ne_top` needs `[Ring.KrullDimLE 1 A]` (an instance for
  `valuationSubringAtPrime`); it is all of "a valuation subring over a Dedekind domain is a
  localization". A `def` mentioning `valuationSubringAtPrime` is `noncomputable`.
- `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain` takes `A` explicitly, first.
- `inv_inv x ▸ h` inside `adjoin_simple_le_iff.2` also rewrote the goal's `F⟮x⁻¹⟯`: `simpa using h`.
- `Algebra ℚ (RatFunc ℚ)` is `DivisionRing.toRatAlgebra`: sanity-check over a generic `[Field K]`.
- Read valuations additively with `WithZero.log`/`exp` on `ℤᵐ⁰` (`log_exp`, `exp_log` (`x ≠ 0`),
  `log_mul`, `log_inv`, `log_pow`, `log_zpow`, `exp_le_exp`, `log_le_log`, `le_log_iff_exp_le`,
  `log_le_iff_le_exp`, `toAdd_unzero_eq_log`), never through `unzeroD`/`Multiplicative.toAdd`.
  `(Multiplicative.ofAdd n : ℤᵐ⁰)` elaborates `n` at `Option _`: write `… = Multiplicative.ofAdd n`.
- `one_le_inv₀` + `Valuation.pos_iff`: valuation `≤ 1` ⟺ order `≥ 0`.
- `Algebra.IsSeparable ↥k⟮t⟯ F` needs `FiniteDimensional`/`Algebra.IsAlgebraic` in context first;
  `Algebra.IsSeparable ↥(⊤ : IntermediateField F E) E` is no instance (ToMathlib `SeparableDegree`),
  so `rw [RatFunc.adjoin_X]` leaves a goal.
- `Algebra.finrank_eq_of_equiv_equiv` takes the target ring's spelling from the equivalence:
  `change`/`symm` to the goal's spelling. On the `def` `chart k t`, restate `Algebra ↥k[t] ↥(chart
  k t)`, `IsIntegralClosure`, `FaithfulSMul` with `inferInstanceAs`.
- `Ideal.Quotient.nontrivial_iff`; `Ideal.IsPrime.under A` is an instance;
  `equivQuotMaximalIdeal` is in `IsLocalization.AtPrime`. `Module.finrank_mul_finrank` over two
  quotients needs `attribute [local instance] Ideal.Quotient.field` and
  `synthInstance.maxHeartbeats 400000`. `Finset.sum_bij` goals: maps-to, injective, surjective,
  values.

**Divisors, Riemann–Roch, adeles**
- `Finsupp`: `ring` fails (`abel`); `zsmul_eq_mul`/`map_zsmul` leave `↑↑r * ↑m` (`Int.cast_id`);
  `(D + Finsupp.single p 1) p` needs a type ascription; `Finsupp.finsetSum_apply`; `Finsupp.le_def`;
  `Finsupp.single_apply` needs `Decidable` (use `single_apply_left`, `single_eq_of_ne`);
  `Finset.image` and `Pi.single` need `classical`.
- `Finsupp.lattice` exists: `D ⊔ E`, `D⁺`, `D⁻` on divisors (`sup_apply`, `D⁺ p = max (D p) 0` by
  `rfl`); `zeroDivisor`/`poleDivisor` are `(divisor k x)⁺`/`⁻`, with `posPart_nonneg`,
  `le_posPart`, `neg_le_negPart`, `posPart_sub_negPart`, `posPart_neg` (`AddLeftMono` from
  `Finsupp.isOrderedAddMonoid`); ascribe `(le_sup_left : D ≤ D ⊔ E)`.
- `push Not` turns `¬ 0 < x` into `x ≤ 0`; `simp` turns `0 ≤ max (D q) 0` into `0 ≤ D q`
  (`le_max_right`); `simp` may turn a `ℤ`-smul `(↑r : ℤ) • B` into an `ℕ`-smul
  (`rw [Fintype.card_prod, Fintype.card_fin] at h; exact h`).
- `sSup` on `Set ℤ` needs `Mathlib/Data/Int/ConditionallyCompleteOrder.lean` (with `Int.csSup_mem`,
  pass `(s := …)`); without it `failed to synthesize SupSet ℤ`, then "Function expected at `genus`".
- `linearIndependent_smul` is root-namespace (`RingTheory/AlgebraTower.lean`; basis form
  `Module.Basis.smulTower`); Mathlib's `linearIndependent_pow` is empty for a transcendental
  element (ToMathlib `Transcendental.linearIndependent_pow`); `transcendental_algebraMap_iff` wants
  `(algebraMap (↥k⟮x⟯) F).injective` with both rings named.
- `Submodule.finrank_mono` wants `[Module.Finite R t]` on the larger submodule;
  `Submodule.finrank_eq_zero` carries `[Module.Finite R S]`; `Module.Finite` of a `Subsingleton`
  module is found by instance search.
- `RingHom.codRestrict … |>.toAlgebra` has `smul := algebraMap · * ·`, not the ambient action, so
  `LinearMap.restrict` does not compose: use `inferInstanceAs (Algebra k ↥p.toSubalgebra)`.
- `finite_of_finite_type_of_isJacobsonRing k _`: name the ring, and install the field with
  `attribute [local instance] Ideal.Quotient.field in` (a `have` forgets the body).
- A carrier `{α | ∀ᶠ p in cofinite, …}` hands its fields `x ∈ {α | P α}`, not an `Eventually`:
  `have ha' : ∀ᶠ … := ha`, `change`, and a `mem_…_iff := Iff.rfl` lemma. A `SubringClass` instance
  wrapping a `ValuationSubring` eta-expands (`add_mem {p} hx hy := …`). A lemma about `↑?x` of a
  subtype does not match a bare variable: `exact (lemma ⟨x, h⟩).symm`.

**Class group, `FractionalIdeal`, Noether normalization**
- `Place.ext` needs its expected type (bind the conclusion as a `have` spelled
  `ofHeightOneSpectrum v = p`); `↥(adeleSubspace (D + Finsupp.single p 1))` needs the sum ascribed
  `(… : Divisor k F)` ("cannot coerce to sort").
- `FractionalIdeal R⁰ K` is a `Semifield` (Dedekind `R`; `IsDedekindDomainInv.commGroupWithZero`
  is an `abbrev`, not an instance): `zpow`, `Units.mk0`, `zpow_ne_zero`,
  `Finset.prod_ne_zero_iff` apply.
- `FractionalIdeal.count` (via `Associates.count`) to `multiplicity`: `Associates.factors_mk`,
  `count_some`, `Multiset.count_map_eq_count'` twice, `map_subtype_coe_factors'`,
  `factors_eq_normalizedFactors`, `count_normalizedFactors_eq_multiplicity` (`simp only` reduces the
  subtype coercion). `FractionalIdeal.count` lemmas live in `DedekindDomain/Factorization.lean`,
  which does not import `AdicValuation.lean`.
- In `have : ∀ w {x}, x ≠ 0 → …`, `fun w hx ↦` binds `hx` to `x`: write `fun w {_} hx ↦`.
- `IsUnit.of_mul_eq_one`; `Int.eq_one_or_neg_one_of_mul_eq_one'`; no `Subring.map_top`.
  `Set.range (X : Fin 1 → MvPolynomial (Fin 1) k) = {X 0}` is `ext p; simp [eq_comm]`.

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
