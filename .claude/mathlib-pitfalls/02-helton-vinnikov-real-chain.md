# Pitfalls 2: the Helton–Vinnikov real chain

Source: records/20260917_180012 (all parts).

**Quadratic forms, `AdjoinRoot`, trace**
- `QuadraticForm.sigNeg` is not exposed: use `sigPos_neg : sigPos (-Q) = sigNeg Q`; bounds on
  `sigPos` are ToMathlib's `sigPos_le_card_of_ker_nonpos`, `card_le_sigPos_of_pos`.
- No `AdjoinRoot.liftHom`: `liftAlgHom f (Algebra.ofId R S)`, passing the `aeval` root proof
  directly (through `rwa [aeval_def]`, later `rw`s hit "motive is not type-correct").
- `Complex.reLm_apply` is `reLm_coe`; `push_cast` does not move `ofReal` through an `if`;
  `Finset.sum_ite_eq'` is the `if x = a` form; `AdjoinRoot.powerBasis'_basis` is not a `@[simps]`
  lemma; `Ideal.inf_eq_mul_of_isCoprime` → `mul_eq_inf_of_isCoprime`; `roots_one` is `∅`;
  `Monic.natDegree_eq_zero` is the `= 0 ↔ = 1` lemma.
- `BilinForm.Nondegenerate` is `SeparatingLeft ∧ SeparatingRight`; `LinearEquiv.ofLinear` →
  `ofLinearMap`; `LinearMap.map_smul₂` leaves `B (c • x) y` applied; `DistribMulAction.toLinearMap`
  → `DistribSMul.toLinearMap`; `Submodule.linearProjOfIsCompl` → `projectionOnto`.
- Orthogonal bases only over fields (`exists_orthogonal_basis`). `Basis` is `Module.Basis`
  (without `open Module`: "unknown identifier `Basis`"). `Real.sqrt` needs
  `Mathlib.Analysis.Real.Sqrt`; the bilinear-form files lack `linear_combination`
  (the tool for `i * i = -1` computations, in a field and in its polynomial ring).
- `conv_rhs => rw [← b.sum_repr x]` then plain `simp` undoes it (`Basis.sum_repr` is `@[simp]`).
- `induction hc with | @sq_add a s hs ih` names the implicit tail of `IsSumSq.sq_add`.

**Orders, `WithTop`/`WithBot`, `Lex`**
- `WithTop ℕ` has no `WellFoundedLT` by that name (`ℕ∞` has); `WithBot ℕ` has no `SuccAddOrder`.
  `exact_mod_cast` does not identify `WithBot.some` with `Nat.cast` (`Nat.cast_withBot`, `←
  WithBot.coe_add` first). `ENat.coe_lt_top` → `natCast_lt_top`; `ENat.mul_top`, not `WithTop.`.
- `Pi.Lex`: prove `toLex x < toLex y` by `⟨i, fun j hj ↦ _, _⟩`; define a measure as a plain
  function and apply `toLex` only in the `<`, or `rw [dif_pos]` fails under it.
- `Lex ℝ⸨X⸩` is a linearly ordered field (`toLex` commutes with ring operations by `rfl`): write
  positivity `0 ≤ toLex x`, criterion `HahnSeries.lt_iff`.
- `simp` turns `Fin.castSucc ⟨i, h⟩` into `⟨i, _⟩` before `Fin.lastCases_castSucc` fires
  (`simp only` with the two, then `rfl`).
- `div_le_div_iff` → `div_le_div_iff₀`; `mul_le_mul_left` is not the iff
  (`mul_le_mul_iff_of_pos_left`); no `Int.neg_natAbs_le` (`neg_abs_le`, `Int.abs_eq_natAbs`);
  `lia` cannot do `(e * 2 : ℤ) ∣ 2 * n → (e : ℤ) ∣ n` (destructure, `mul_left_cancel₀`).

**Power, Laurent and Hahn series**
- `(PowerSeries.expand e he : K⟦X⟧ →+* K⟦X⟧)` does not elaborate: add `(R := K)`; `RingHom.coe_coe`
  in proofs. Mixing polynomials and power series: `namespace Polynomial` + `open scoped
  PowerSeries`; with `HahnSeries`: `open HahnSeries hiding C`; `R⸨X⸩[X]` needs `open scoped
  Polynomial` ("Invalid field notation").
- `taylor_apply` takes `r` before `f`; a copied Mathlib `def` may need `noncomputable`; `set` on
  `f.natDegree` over `K⸨X⸩` times out.
- `HahnSeries.embDomainAlgHom` cannot define a substitution on `R⸨X⸩` (`Algebra R R⸨X⸩` is
  `powerSeriesAlgebra`, not `HahnSeries.instAlgebra`): use `embDomainRingHom`.
  `PowerSeries.coeff_coe (i : ℤ)` is the coefficient bridge over `K⸨X⸩`. For ToMathlib's
  `HahnSeries.mapRingHom`, fix the goal with `change` before bundled coercions unify.
- `Finset.mem_val` is an `Eq` of `Prop`s (`Finset.mem_def.2`); `minpoly.natDegree_le` names its
  rings `A`, `B`; use `IntermediateField.finrank_top'`; `congr 2` on `A * single a 1 = A * single b
  1` leaves `single a = single b`.
- `Polynomial.continuousAt` on a neighbourhood gives `(𝓝 0).1 …`: bind `have h : ∀ᶠ …` first.
- `push_cast` does not push a ring hom through `Nat.cast` (`simp only [map_natCast, …]`); a `rfl`
  equation `algebraMap R E = ψ` must be rewritten both ways before `ring` sees one atom; `(q :
  ℝ⟦X⟧)` and `algebraMap ℝ[X] ℝ⟦X⟧ q` are defeq, not syntactically equal.
- `RingTheory/PowerSeries/Expand.lean` does not import `Algebra/Polynomial/Expand.lean`.

**Dedekind domains, integral closures, instances**
- `IsDedekindDomain (integralClosure A L)`, `IsFractionRing`, `Module.Finite`, `IsLocalization` are
  instances only for `K = FractionRing A`; for `RatFunc ℝ` apply `integralClosure.isDedekindDomain
  A K L` etc. `IsTorsionFree ℝ[X] (AdjoinRoot g)` times out (by hand); `IsTorsionFree B L` is not
  found from `IsFractionRing B L`; `Module.IsTorsionFree.trans_faithfulSMul` gives towers.
- A lemma about `((I : Submodule B L) : Set L)` passed where `N : Submodule R L` is expected
  unifies `R := B`: name `N := (…).restrictScalars A`. `rw [inv_inv]` on fractional ideals fails,
  `exact (inv_inv (…)).symm` works.
- `IsIntegralClosure.isIntegral A L b` is about `b : B` (compose `.algebraMap`); `isIntegral_iff`
  needs `(A := B)`; `Algebra.IsIntegral.isIntegral` needs `(R := …)`.
- `AlgebraicClosure F` already has `Algebra K _` and the tower: redefining is an `SMul` diamond.
  Instances repeated as section variables: "Overlapping instance parameters".
- A non-canonical `let _ : Algebra ℝ[X] ℝ⟦X⟧ := ψ.toAlgebra` works locally, but quoted theorems
  keep the canonical instance: state `have`s through unaffected maps (a named `ψ`).
- An equality of ring homs into `ℝ⸨X⸩` mentioning `algebraMap ℝ[X] ℝ⸨X⸩` diverges: state it
  pointwise, conclude by `Polynomial.ext` + `coeff_map`, never `RingHom.ext`.
- `Ideal.Quotient.field` is a `def`: `attribute [local instance]` (else no `IsSimpleRing`). Nested
  integral closures (`B[i] ⊆ L(i)`) exceed `synthInstance.maxHeartbeats` (symptom: a nonsensical
  `SMul` search).
- `Finset.prod_pow` is `∏ (f i)^n = (∏ f i)^n`; `finprod_eq_prod_of_mulSupport_subset` leaves the
  summand unbeta-reduced; `IsUnit.of_mul_eq_one` (not `isUnit_of_…`); no `even_zero`.
- `Algebra ℂ` on a concrete type with an `Algebra ℝ`: `Algebra.complexToReal` (priority 900)
  displaces `Subalgebra.algebra'` (500) and breaks towers — put the `ℂ`-structure on a variable.
  `algebraMap` of a named `RingHom.toAlgebra` is not `rfl`-visible:
  `rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]`.
- `Algebra.FiniteType.trans` needs `(S := …)`; `FiniteType.of_restrictScalars_finiteType` takes
  three rings explicitly; `Module.Finite → Algebra.FiniteType` is an instance.

**Mathlib has**: `Different.lean` (`Submodule.traceDual`, `FractionalIdeal.dual`, `dual_eq_mul_inv`,
`differentIdeal`, `coeIdeal_differentIdeal`, `not_dvd_differentIdeal_iff`, `differentIdeal_ne_bot`),
`isIntegral_discr_mul_of_mem_traceDual`, `IsIntegralClosure.isLocalization_of_isSeparable`,
`Module.free_of_finite_type_torsion_free'`; Weierstrass preparation
(`PowerSeries.exists_isWeierstrassFactorization`, `Polynomial.IsDistinguishedAt.algEquivQuotient`),
`PowerSeries.expand`, `PowerSeries.maximalIdeal_eq_span_X`, `IsAdicComplete (Ideal.span {X})`,
`LaurentSeries.ratfuncAdicComplRingEquiv`, `HahnSeries/Lex.lean`; `Polynomial.Splits` (unary;
`.scaleRoots`, `.roots_map_of_injective`, `splits_iff_card_roots`),
`lifts_and_natDegree_eq_and_monic`, `lifts_iff_coeff_lifts`, `expand_eq_comp_X_pow`,
`scaleRoots_eval₂_mul`, `WfDvdMonoid.max_power_factor`;
`IntermediateField.exists_algHom_of_splits_of_aeval`, `adjoin_rootSet_isSplittingField`,
`Normal.of_isSplittingField`, `minpoly.algHom_eq`, `minpoly.isIntegrallyClosed_eq_field_fractions'`,
`AlgHom.card_of_splits`, `Complex.liftAux (i : A) (h : i * i = -1) : ℂ →ₐ[ℝ] A`;
`FractionalIdeal.count` (`count_mul`/`zpow`/`inv`), `Ideal.relNorm` (`relNorm_eq_pow_of_isMaximal`
needs `PerfectField (FractionRing R)`), `ClassGroup.mk0_surjective`/`mk0_eq_mk0_iff`,
`Algebra.intNorm`, `Irreducible.natDegree_le_two`, `X_pow_sub_C_irreducible_of_prime` (root),
`PerfectField.ofCharZero`; `Module.Basis.ofIsLocalizedModule`, `charpoly_leftMulMatrix` (root; name
`(R := …) (S := …)`), `LinearMap.charpoly_toMatrix`, `Algebra.toMatrix_lmul_eq`,
`AdjoinRoot.minpoly_root`, `Polynomial.coe_injective` (ring explicit, about `toPowerSeries`);
`Matrix.dotProduct` is root `dotProduct`.

**Mathlib lacks** (now in `ToMathlib/`): `AdjoinRoot` trace formula and CRT, signature of a trace
form, perfectness of `dualSubmoduleToDual` on a lattice, Harder/Djoković for `K[X]`-lattices
(after Knus VII §2; Knus's scan has no text layer — render pages with `gs`), Puiseux and Newton
polygons, factorization lifting along a henselian ring, completeness of `k⟦X⟧` in Weierstrass's
form, finite extensions of `K((x))`, `trace_eq_sum_embeddings` without `[IsAlgClosed E]`,
`IsSumSq.map`/`inv`/`div`, an `Algebra (RatFunc K) K⸨X⸩` instance (`RatFunc.toLaurentSeries`).
Also absent: a henselian `k⟦X⟧`, `Valued` on `HahnSeries`, `discr_mem_differentIdeal` beyond
number fields, and (not needed) `L ⊗_K K_v ≅ ∏ L_w`, `Polynomial.exists_root_of_splits` (use
`Splits.roots_ne_zero`, which takes `natDegree ≠ 0`), narrow class groups.
