---
paths:
  - "FiniteFreeCurves/**"
  - "FiniteFreeCurves.lean"
  - "Walsh/**"
  - "Walsh.lean"
  - "Fujie/**"
  - "Fujie.lean"
  - "ToMathlib/**"
  - "ToMathlib.lean"
---

# Mathlib inventory 1: the paper's chapters, Walsh, Fujie

What this pin of Mathlib has and lacks for the areas of pitfalls `01` and `03`
(`.claude/mathlib-pitfalls/`), moved here from those files; names already in `ToMathlib/` are
marked. Add a name confirmed present or missing to the section of its area.

## From pitfalls 1: `Polynomial/`, `Convolution/`, `Score/`, `Curve/` basics, Walsh, Fujie

**Mathlib has** `Multiset.prod_X_sub_C_coeff` (`RingTheory/Polynomial/Vieta`),
`Polynomial.eq_of_infinite_eval_eq`, `IsRealClosed` (definition only), Sylvester's law of inertia
(`QuadraticForm/Signature.lean`). **Lacks** Jacobi's formula for `det`, `tr (MᵀM) = ∑ Mᵢⱼ²`, ordered
orthogonal diagonalisation (now `ToMathlib/`), Puiseux series.

## From pitfalls 3: the paper's §§3–8 and Appendices A–B (`Curve/` to `Outlook/`)

**Mathlib has**: `Matrix.charpoly_fin_two`, `det_fin_two_of`; `Polynomial.natDegree_linear_le`,
`leadingCoeff_linear`, `leadingCoeff_prod`, `eq_zero_of_natDegree_lt_card_of_eval_eq_zero`,
`one_lt_rootMultiplicity_iff_isRoot`, `natDegree_iterate_derivative`, `coeff_iterate_derivative`,
`comp_C_mul_X_coeff`, `IsMonicOfDegree`, `zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg` (vacuous
if rootless), `wronskian` (`wronskian a b = a b' - a' b`), `natDegree_derivative`/
`leadingCoeff_derivative` (`HasUniqueDiv`), `Monic.of_mul_monic_left`, `scaleRoots_eval_mul`,
`natDegree_divByMonic`, `modByMonic_add_div` (no `Monic`), `natDegree_modByMonic_lt`,
`natDegree_sum_le_of_forall_le`, `taylor_coeff_zero`/`_one`; `Finset.sum_erase_eq_sub`,
`card_le_one`, `card_union_add_card_inter`, `one_lt_card`, `ssubset_iff_of_subset`,
`prod_pow_eq_pow_sum`, `exists_subsuperset_card_eq`/`exists_superset_card_eq`, `toLeft`/`toRight`,
`sum_fiberwise_of_maps_to'` (sums `f j`), `card_eq_sum_card_image`, `sum_disjSum`,
`Fintype.sum_sumElim`, `expect_add_distrib`, `Fintype.balance_add`/`sum_balance`/`expect_balance`,
`Fintype.card_le_one_iff_subsingleton` (`Data/Fintype/EquivFin.lean`), `finrank_span_eq_card`
(root), `Submodule.mem_span_pair`, `Matrix.range_cons_cons_empty`, `Fin.exists_succAbove_eq`;
`Composition`, `cycleType_finRotate_of_le` + `lcm_cycleType`, `orderOf_pow`,
`MvPolynomial.homogeneousComponent`, `funext_set`, `IsHomogeneous.eval_smul`/`aeval_smul`
(v4.36.0); Cauchy–Schwarz `Finset.sum_mul_sq_le_sq_mul_sq` and `Real.sum_mul_le_sqrt_mul_sqrt`
(`Analysis/Real/Sqrt.lean`), `sum_sq_le_sq_sum_of_nonneg`;
`doublyStochastic`, `StrictConvexOn.map_sum_lt`, `strictConvexOn_rpow`, `Even.strictConvexOn_pow`;
`strictMonoOn_of_deriv_pos`, `antitoneOn_of_deriv_nonpos`, `hasDerivAt_iff_tendsto_slope`,
`tendsto_finsetSum`/`Prod`, `nhdsGT_le_nhdsNE`, `Filter.Tendsto.eventually_lt_const`,
`ContDiffAt.abs`, `ContDiffAt.exists_lipschitzOnWith`, `ContDiffAt.fderiv_right`,
`pi_norm_le_iff_of_nonneg`, `norm_le_pi_norm`, `Real.add_one_le_exp`, `geom_sum_eq`
(`Algebra/Field/GeomSum.lean`), `eq_neg_of_add_eq_zero_left`, `Nat.descFactorial_eq_zero_iff_lt`.

**Mathlib lacks** (now in `ToMathlib/` unless said): `Matrix.IsSymm` under conjugation; "two
finsets of a fintype overlap unless small"; strict convexity of `|x|^p`; Jensen for
`doublyStochastic`; `wronskian` over `ℝ`; "monic with multiplicity = degree is `(X - C a)^n`";
simplicity of roots from `roots.Nodup`; the single-root implicit function theorem for
polynomials; `C^k` coefficients of products of families; root multiplicity under a nonzero
scalar or `scaleRoots`; converse of `Composition.index`; group powers of `finRotate`; homogeneous
components vs restriction to a line; Cauchy–Schwarz for a pair of families; `Fin 3` Gram and
Newton identities, the cubic discriminant; Minkowski for a bare `√(∑ fᵢ²)`; the quadratic Taylor
bound of a `C²` map. Not anywhere: the cycle type of a power of a cycle, a discriminant as a
polynomial in the coefficients, Gauss quadrature, orthogonal polynomials, orthogonality of
`Polynomial.hermite` (built in `FiniteFreeCurves/Score/Quadrature.lean`).
