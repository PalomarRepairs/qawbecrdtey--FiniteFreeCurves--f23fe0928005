---
paths:
  - "HeltonVinnikov/**"
  - "HeltonVinnikov.lean"
  - "ToMathlib/**"
  - "ToMathlib.lean"
---

# Mathlib inventory 2: the Helton–Vinnikov real and Hermitian chains

What this pin of Mathlib has and lacks for the areas of pitfalls `02` and `04`
(`.claude/mathlib-pitfalls/`), moved here from those files; names already in `ToMathlib/` are
marked. Add a name confirmed present or missing to the section of its area.

## From pitfalls 2: the Helton–Vinnikov real chain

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
`Algebra.intNorm`, `Irreducible.natDegree_le_two`, `irreducible_X_pow_sub_C_of_prime` (root),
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

## From pitfalls 4: the Hermitian chain (H3–H6)

**Mathlib has**: `FractionalIdeal.dual_eq_dual_mul_dual` (codifferent in a tower, avoiding the
`FractionRing` separability instances of `differentIdeal_eq_differentIdeal_mul_differentIdeal`),
`aeval_derivative_mem_differentIdeal` with `Ideal.eq_top_of_isUnit_mem`,
`minpoly.isIntegrallyClosed_eq_field_fractions` with `Polynomial.map_injective`,
`Complex.liftAux`/`algHom_ext`/`conjAe`, `RatFunc.mapRingHom`,
`IsFractionRing.ringEquivOfRingEquiv`, `IsFractionRing.div_surjective`,
`Complex.conj_eq_iff_real`/`_re`, `LinearIndependent.pair_iff`, `Basis.unitsSMul`,
`Polynomial.isUnit_iff`, `C_injective`, `degree_map_eq_of_injective`, `PowerBasis.ofAdjoinEqTop`
(`_gen`, `_dim`; `ofAdjoinEqTop'` over a general base) with `PowerBasis.finrank`,
`Algebra.adjoin_adjoin_of_tower`, `Algebra.adjoin_induction`, `aeval_algHom_apply`,
`Matrix.fromBlocks_map`/`_transpose`, `transpose_submatrix`, `submatrix_map`.

**Mathlib lacks**: `Algebra R[X] S[X]` (it would clash with `Algebra.id` at `S = R`); any `Star` on
`Polynomial`, so no `IsHermitian` over `ℂ[x]` (carry the conjugation as a `RingEquiv`);
Harder/Djoković (`ToMathlib/LinearAlgebra/SesquilinearForm/`).
