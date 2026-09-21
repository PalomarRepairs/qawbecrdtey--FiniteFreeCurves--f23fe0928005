# Session 2026-09-21 04:30:53 UTC — Chapter 11 (`Geometry/`): paper Section 7

## Prompt

> Now let's work on Chapter 11. Please take special care of the correctness of definitions and
> theorems along with code quality as the codebase is getting large.

(after `/clear`; the book's chapter 11 is paper Section 7: the real singularities of `C_w`,
the collision arrangement, the covering of the real projective line, the non-real discriminant
gap and the entropy criterion.)

## Method

The pattern of chapters 4–10 (`chapter-sessions-parallel-workers`): a written design spec
before any Lean, a numerical pre-check in Python before the spec was frozen, the lead writing
and building the shared foundation, then parallel workers on disjoint new modules, then the
book, the record, `CLAUDE.md`, and two `/code-review xhigh` passes.

This chapter *was* a fork candidate, unlike chapters 6–10: the import graph of the planned
modules is a fan, not a chain — `Singularities`, `Arrangement`, `Covering` and `Discriminant`
are mutually independent and only `EntropyCriterion` sits below two of them.

## Numerical pre-check (exact rational arithmetic, Python)

Run before the spec was written; all of it confirmed the paper's statements, and two of the
checks changed the design.

- **Example 7.3**: `curvePoly ![-1,0,1] ![-1,0,1] ![-1,0,1] 0 y t = X(X² − ((y+t)² + y²))` for
  every sampled `(y, t)` — exact.
- **Corollary 7.5**: for `n = 4` and every composition, the construction `u = α`,
  `v i = β i + b (c.index i)` gives the prescribed multiplicity pattern at `[-1 : 1]` and a
  simple fiber at every other parameter.
- **Theorem 7.2**, both directions, `n = 4`: with the multiplicities computed *exactly* (gcd
  chain with the derivative — a first attempt with `numpy.roots` and a `1e-6` tolerance
  reported false failures, because an `r`-fold root is perturbed by `eps^(1/r)`), every
  `w ∈ L + ℝ^S` with `|S| = n - r` has a fiber with a root of multiplicity `≥ r`, and each of
  332 randomly generated colliding directions lies in the union for its own multiplicity.
- **Theorem 7.1**: for `n = 3` and `n = 4` the homogeneous components of the local equation
  below `r` vanish and the degree-`r` one is *exactly* `tangentConst • (homogenised
  tangentPoly)` — so the constant of paper eq. (87) is the project's `tangentConst` on the
  nose, and the cone is the homogenisation of `tangentPoly`.
- **The branch reversal**: at `Y = ±10⁻³` past a triple collision the three colliding roots
  appear in opposite orders, and the half-turn `(y,t) ↦ (-y,-t)` negates and reverses the whole
  sorted fiber.
- **The combinatorial maximum**: for `n = 3 … 8` the maximum of `∑ rⱼ(rⱼ−1)` over compositions
  with at least two parts is `(n−1)(n−2)`, attained only at `(1, n−1)` and `(n−1, 1)`.
- **The monodromy permutations**: `(2,1,1) ↦ (0 2 1 3)`, a single four-cycle; `(1,2,1) ↦ (0 3)`
  with two fixed points; two blocks `(r,s)` give exactly the rotation by `s`, with `gcd(r,s)`
  cycles of length `n/gcd(r,s)`.
- **Corollary 7.8**: `w_* = I_α⁻¹ s(α) ⊕ I_β⁻¹ s(β)` lies in the split locus exactly for
  Hermite inputs, at independent scales and shifts, and then with `a = b = 0` and
  `c = 2/(n(n−1))` — which is the paper's claim and confirms that the equality case is not an
  artifact of the normalisation.

Run *after* the Lean, on the finished definition of `ϑ` as a supremum (`n = 4`, so
`(n-2)/n = 1/2`): `ϑ = 1` on the split locus, `ϑ = 1/2` on `Σ₃ \ L` (one exceptional label),
`ϑ = 0` on random directions, and `ϑ = 1` for a pure translation `w = 2·1 ⊕ (-1)·1`, whose
collision is at `[0 : 1]` — the case the paper insists an affine definition would miss.

## Design spec (written before any Lean, in the scratchpad)

Module map, exact statement shapes, hypotheses, routes and file ownership for six modules of
`Geometry/` plus the `ToMathlib/` support. Its job, as in chapters 4–10, was to test the book's
planned route against the available API, and it changed the plan in seven places; all seven are
listed in §"Deviations" below and are mirrored in the book.

The import graph of the planned modules is a **fan**, not a chain: `Singularities`,
`Arrangement`, `Covering` and `Discriminant` are mutually independent, and only
`EntropyCriterion` sits below two of them. So this chapter, unlike 6–10, *was* a fork
candidate, and was run that way: the lead wrote and built the shared foundation
(`ToMathlib/` and `Geometry/LocalEquation.lean`), froze it, forked four workers on the four
independent new files, updated the book while they ran, then wrote `EntropyCriterion.lean`,
wired the roots, ran the full build and the axiom census.

## What compiled

`lake build` is green over all five libraries; the only `sorry` in the package is still
`HeltonVinnikov.classGroup_exists_pow_eq` (Hanselka's Theorem 4.1).

### New modules

| file | content |
|---|---|
| `FiniteFreeCurves/Geometry/LocalEquation.lean` | `IsLocalEquation`, existence from `IsMonicTernaryForm`, uniqueness, and the two bridges `homogeneousComponent_eq_of_tendsto` and `coeff_taylor` |
| `FiniteFreeCurves/Geometry/Singularities.lean` | paper Theorem 7.1: `homogeneousComponent_localEq`, its converse, `eq_of_two_le_rootMultiplicity`, `curvePoly_sub_smul`, `simpleRooted_curvePoly_of_ne` |
| `FiniteFreeCurves/Geometry/Arrangement.lean` | paper Theorem 7.2 (`collisionLocus_eq`, `collisionLocus_self`, `coordSubspace`, the support bound, the dimension and the distinctness) and Example 7.3 |
| `FiniteFreeCurves/Geometry/Covering.lean` | paper eq. (90) (`blockReversal`, `monodromy`), the local layer of Theorem 7.4, Corollaries 7.5 and 7.6, the two degree-four examples |
| `FiniteFreeCurves/Geometry/Discriminant.lean` | paper Corollary 7.7's combinatorial core on `collisionPairs` |
| `FiniteFreeCurves/Geometry/EntropyCriterion.lean` | paper eq. (93)–(97) (`collisionProportion`) and Corollary 7.8 |
| `ToMathlib/Algebra/Polynomial/Roots.lean` | `roots.Nodup` ⟺ every multiplicity `≤ 1` |
| `ToMathlib/Combinatorics/Enumerative/Composition.lean` | `Composition.index` characterised; the size of a block |
| `ToMathlib/GroupTheory/Perm/Fin.lean` | the powers of `finRotate` |

### Extended modules

* `ToMathlib/RingTheory/MvPolynomial/Homogeneous.lean`: `IsHomogeneous.aeval_C_mul_X`,
  `coeff_aeval_C_mul_X` (the restriction of a polynomial to a line through the origin reads off
  its homogeneous components) and `IsHomogeneous.funext_of_eval_cons_one` (a binary form is
  determined by its dehomogenisation).
* `ToMathlib/Algebra/MvPolynomial/Eval.lean`: `eval_aeval_C_mul_X`.
* `ToMathlib/Analysis/Polynomial/Order.lean`: `Polynomial.coeff_eq_of_tendsto_div_pow`.
* `ToMathlib/Algebra/Order/BigOperators/Ring/Finset.lean`: `Finset.sum_sq_le_of_one_le` and
  `Finset.exists_eq_sub_one_of_sum_sq_eq` (the discrete convexity `∑ fᵢ² ≤ (N-1)² + 1`).
* `FiniteFreeCurves/Tangent/Convolution.lean`: `tendsto_eval_rescaledPoly`, the limit form of
  `rescaledPoly_zero`, which is how Theorem 7.1 reads the tangent cone.
* `FiniteFreeCurves/Tangent/Discriminant.lean`: `collisionPairs_congr`,
  `collisionPairs_comp_perm`, `collisionPairs_smul`, `collisionPairs_sortedRoots_scaleRoots` —
  the invariance that makes `ϑ` projective.
* `FiniteFreeCurves/Polynomial/RealRooted.lean`: `SimpleRooted.rootMultiplicity_le_one` and
  `simpleRooted_of_rootMultiplicity_le_one`, which ten files now use in place of the three-line
  unfolding through `Multiset.nodup_iff_count_le_one` and `Polynomial.count_roots`
  (`Convolution/Atoms`, `Tangent/Simplicity`, `Tangent/Branches`, `Contraction/Frozen`,
  `Polynomial/Rolle`, `Polynomial/RealRooted`, `Polynomial/SmoothRoots`, `Geometry/Arrangement`,
  `Geometry/Singularities`, and `ToMathlib/Algebra/Polynomial/FieldDivision`).

### `#print axioms`

Every declaration of `Geometry/` is unconditional except four, all in `EntropyCriterion.lean`:
`optimalDirection_mem_splitLocus_iff`, `collisionProportion_optimalDirection_eq_one_iff`,
`collisionProportion_optimalDirection_eq_one_iff_isHermiteRoots` and
`collisionProportion_optimalDirection_le`. They reach `sorryAx` through paper Corollary 1.3
(`sum_sq_jacobian_eq_iff`) and paper Theorem 1.5 (`stam_eq_iff`), i.e. through
Helton–Vinnikov. **Theorems 7.1, 7.2, 7.4 (local), Corollaries 7.5, 7.6, 7.7 and paper
eq. (93)–(97) are all unconditional.**

## Deviations from the book's plan (all mirrored in the book)

1. **A seventh module, `Geometry/LocalEquation.lean`.** "Singular point" and "tangent cone" are
   not Mathlib notions, and the curve is carried by the *family* of its fibers, so Theorem 7.1
   is the first statement of the project that needs the form itself. `IsLocalEquation` is a
   predicate, not a `def`: the construction from `IsMonicTernaryForm` chooses homogeneous
   witnesses, the polynomial does not depend on the choice, and uniqueness says so.
2. **`Composition'` is Mathlib's `Composition`.** The planned bespoke structure is exactly
   Mathlib's, with `sizeUpTo` (the `N_j`), `index` and `blocksFun` already proved.
3. **Milestone `ms:thm74` is restated.** The planned `monodromy_eq` continues the labelled roots
   along a half-circle of parameters; continuing a root *along a path through a singular fiber*
   is a covering-space argument Mathlib does not have, and the project's own continuation
   theorems (`Polynomial/SmoothRoots.lean`, `ToMathlib/…/ImplicitFunction/Polynomial.lean`) are
   local. What the paper's proof uses at each of the two places *is* local, and that is what is
   delivered: `sortedRoots_curvePoly_neg` (σ_rev) and
   `IsBranchData.eventually_lt_iff_pos`/`_neg` (σ_blk, as a lexicographic order).
4. **Corollary 7.6 delivers the rotation and the covering degree, not the cycle count.**
   `monodromy_twoBlocks = finRotate n ^ s` and `orderOf … = n / gcd r s`; Mathlib has
   `cycleType_finRotate_of_le` but nothing for a power of a cycle, so `gcd(r,s)` cycles is not
   formalized.
5. **`ϑ` is a supremum over the nonzero parameters** of `collisionRate`, chapter 10's entropy
   divergence rate — which is exactly what paper eq. (94) says `ϑ` is — rather than a sum over
   a chosen collision fiber. That makes the definition projective with no case split, and
   Lemma 3.3 together with the invariance of `collisionPairs` under a dilation and a
   permutation makes the supremum attained. The `(⇒)` halves of (95) and (97) then need no
   attainment argument at all: the values are the multiples `k/(n(n-1))` of one step, so a
   supremum that exceeds every smaller multiple is attained (`exists_collisionPairs_eq`).
6. **Corollary 7.7's core is stated for root vectors, not compositions**, as
   `collisionPairs_le_of_not_const` and `collisionPairs_eq_iff`, and needs **no `3 ≤ n`**: "not
   constant" already forces `2 ≤ n`, and at `n = 2` the pattern `(1,1)` *is* the pattern
   `(n-1,1)`. (Only the underlying `ToMathlib` equality case needs a total of at least three,
   because at total two the all-ones weights also attain the bound.)
7. **Three planned `hβ` hypotheses were dropped**: from `collisionLocus_eq`,
   `collisionLocus_self` and hence from eq. (95)–(97). Simplicity of an input enters those
   proofs only to rule out the parameter `t = 0`, and `yα` already supplies it.
   Example 7.3 is two named theorems, not an anonymous `example`, as with paper Example 3.1 and
   Example 5.4.

## The one substitution the chapter runs on

`curvePoly_sub_smul`: in the chart `t = 1` with local coordinate `Y = y + c`, the fibers of
`h_w` are the affine family of chapter 10 with base configurations `u - cα`, `v - cβ` and
*velocities* `α`, `β`. Everything in §1.1 is chapter 10 read through it. The one place where
the paper's argument does not transfer verbatim is the hypothesis of Lemma 6.2, "one simple
fiber": the paper uses the base fiber `[1 : 0]`, which is not in the chart. Lemma 3.3 supplies
it instead — the collision is at `Y = 0`, so every other `Y` gives a fiber with distinct roots,
and `Y = 1` will do (`simpleRooted_curvePoly_of_ne`).

## Out of scope, and said so in the module docstrings

* the global layer of Theorem 7.4 (geometric reducedness, the normalization, its components,
  absolute irreducibility from a single cycle) — no normalization of a curve in Mathlib;
* the identification of the subspaces of Theorem 7.2 as the irreducible components of `Σ_r` as
  a real algebraic set;
* the count of zeros of the *binary form* `Disc_x h_w`, and the rationality half of
  Corollary 7.7 — the project has no discriminant of a polynomial as a polynomial in its
  coefficients (book §1.4) and no genus;
* the cycle count of Corollary 7.6;
* a `collisionComposition` definition (a map from a root vector to the `Composition` of its
  multiplicities): nothing in the chapter needs it once `ϑ` is a supremum of `collisionRate`
  and Corollary 7.7's core is stated on `collisionPairs`.

## Dead ends and false starts

* The first numerical check of Theorem 7.2 reported four spurious failures, because it read
  multiplicities off `numpy.roots` with a `1e-6` tolerance: an `r`-fold root is perturbed by
  `eps^(1/r)`, so a quadruple root looks like four simple ones. Redone with an exact gcd chain
  over `ℚ`, both directions came out clean.
* `MvPolynomial.funext_set` (equality from a box with infinite sides) would have given
  `IsHomogeneous.funext_of_eval_cons_one` in three lines, but `Mathlib/Algebra/MvPolynomial/Funext.lean`
  is *not* reachable from `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean`, so using it would
  have made the merge cost an import. The proof instead handles the line `X₁ = 0` by hand — the
  values there are those of a univariate polynomial with infinitely many roots — and uses
  `IsHomogeneous.funext`, which is in the destination file. The merge costs nothing.
* `decide` on `(monodromy c).cycleType` and even on `monodromy c i = 2`: both get stuck in the
  kernel, the first at `Equiv.Perm.cycleFactorsAux`, the second at the `Nat.find` inside
  `Composition.index`. The degree-four examples go through `List.formPerm` instead.
* `Polynomial.rootMultiplicity` under `scaleRoots`: searched for, absent, and not needed —
  Fujie can be applied to the fiber at `(y, t)` as it stands and the block equations divided by
  `t` afterwards, because `yα + tu` and `(y/t)α + u` differ by the nonzero scalar `t`.

## Mathlib searches

**Found and used, nothing restated:** `MvPolynomial.funext`,
`IsHomogeneous.funext` (and `MvPolynomial.funext_set`, found but deliberately not used, see
above), `homogeneousComponent` with `sum_homogeneousComponent` and
`homogeneousComponent_isHomogeneous`, `comp_aeval`, `aeval_bind₁`;
`Finset.sum_sq_le_sq_sum_of_nonneg`, `Finset.exists_subsuperset_card_eq`,
`Finset.exists_superset_card_eq`, `Finset.toLeft`/`toRight`/`card_toLeft_add_card_toRight`,
`Finset.sum_fiberwise_of_maps_to'` (the primed one), `Finset.card_eq_sum_card_image`,
`Finset.card_filter_add_card_filter_not`, `Finset.card_equiv`, `Fintype.sum_equiv`;
`Submodule.finrank_sup_add_finrank_inf_eq`, `finrank_span_eq_card`, `Fintype.card_coe`;
`Composition.{sizeUpTo, index, sizeUpTo_index_le, lt_sizeUpTo_index_succ, mem_range_embedding_iff,
mem_range_embedding_iff', blocksFun, embedding}`; `Fin.revPerm`, `finRotate_apply`,
`cycleType_finRotate_of_le`, `Equiv.Perm.lcm_cycleType`, `orderOf_pow`,
`List.isCycle_formPerm`, `List.support_formPerm_of_nodup`, `Equiv.Perm.IsCycle.cycleType`,
`Function.Involutive.toPerm`; `nhdsGT_le_nhdsNE`, `nhdsLT_le_nhdsNE`,
`Filter.Tendsto.eventually_lt_const`, `exists_lt_of_lt_ciSup`, `le_ciSup`, `ciSup_le`;
`Polynomial.one_lt_rootMultiplicity_iff_isRoot`, `taylor_coeff_zero`, `taylor_coeff_one`,
`eq_zero_of_infinite_isRoot`, `Prod.mk_eq_zero`, `div_le_div_iff₀`, `div_eq_div_iff`.

**Searched for and missing** (now in `ToMathlib/`, except the last): any link between
`Polynomial.roots.Nodup` and `rootMultiplicity`; the restriction of a multivariate polynomial
to a line through the origin, and its coefficients as the homogeneous components; the converse
characterisation of `Composition.index` and the cardinality of a block; the group power of
`finRotate` applied (Mathlib has only the iterate form `finCycle_eq_finRotate_iterate`, with the
exponent in `Fin n`); the coefficients of a real polynomial read off a limit `p(y)/yʳ`; the
discrete convexity `∑ fᵢ² ≤ (N-1)² + 1`; `Polynomial.rootMultiplicity` under `scaleRoots`;
and — deliberately not added — **the cycle type of a power of a cycle**.

## Open `sorry`s

One, unchanged: `HeltonVinnikov.classGroup_exists_pow_eq` in `HeltonVinnikov/Hanselka.lean`.

## Book

Chapter 11 rewritten in full: a new Definition 11.1 and Milestone `ms:localeq` for the local
equation; the proof of Theorem 7.1 rewritten around the substitution and the two bridges;
Theorem 7.2's and Example 7.3's boxes filled in; §2.1 rewritten for Mathlib's `Composition`;
§2.2 rewritten to say what the local layer is and why the global one is out of scope; §2.3 for
the third conjunct of Corollary 7.5 and for the rotation form of Corollary 7.6; §3.1 for the
statement on root vectors; §3.2 for the supremum definition of `ϑ`. Appendix A.1.1 (the
paper-statement table), A.1.2 (the milestone stages) and A.1.3 (the two file tables) updated,
and the `ToMathlib` census of chapter 2 §1.4. `make` passes all three guards; the eleven pages
of chapter 11 were rendered and read, which caught two long milestone titles whose header bars
were stretched across the box and one listing comment that wrapped badly.

## Code review

`/code-review xhigh --fix` over the session's tree: **eleven findings, none of them a
mathematical error** (the same pattern as chapters 6–10). It applied four documentation fixes
itself and deferred seven, which were then done by hand, as the project's habit expects.

**Applied by the review.** A stale milestone listing in chapter 4 (`contDiff_coeff_conv` had
been renamed to `contDiff_coeff_rootPoly_conv` and moved to `Convolution/Smooth.lean` in an
earlier session, and the box still showed the old name under the old file); Appendix A.2.1
"Current status", which had never been updated for chapter 11 (session stamp, the six
`Geometry/` modules, the `ToMathlib` counts, and a now-false claim that chapter 11's listings
were unchecked shapes); the missing "all done" marker on the "6: collision" row of A.1.2; and
the one pair of straight ASCII quotes in the whole book's prose, in the sentence this session
had added to the chapter-2 census.

**Deferred by the review, done afterwards.** All seven, in three groups.

*Hypotheses that were not minimal.*
`Finset.exists_eq_sub_one_of_sum_sq_eq` lost its `3 ≤ ∑ f`: at total two the all-ones
configuration *is* the extreme one, so the `exfalso` branch becomes a derivation of
`#s = 2`. That in turn removed the whole `n = 2` special case of `collisionPairs_eq_iff` and
its helper `card_filter_eq_one_of_card_image` (about twenty lines).
`collisionProportion_eq_iff` and `collisionProportion_optimalDirection_le` dropped the paper's
`3 ≤ n` for `2 ≤ n`, joining (95) and (96); at `n = 2` the statement is degenerate but true.
Conversely, `exists_velocity_fiber_eq` **kept** `StrictMono b` and earned it: the proof used
only `hb.injective`, and the conclusion said nothing about the *order* of the composition,
which is the point of Corollary 7.5, so the ordered form
`sortedRoots n (curvePoly α β u v (-1) 1) = b ∘ c.index` was added as a second conjunct
(with `Composition.monotone_index`, new in `ToMathlib/`).

*Declarations in the wrong library.* `card_eq_add_card_ne` (a specialisation of
`Finset.card_filter_add_card_filter_not`) became
`Fintype.card_filter_eq_add_card_filter_ne` in `ToMathlib/Data/Fintype/Card.lean`, stated for
`f : ι → α`; the anonymous global `instance : Nonempty {p : ℝ × ℝ // p ≠ 0}` became the named
`Subtype.instNonemptyNe` in a new `ToMathlib/Logic/Nontrivial/Basic.lean`, for any nontrivial
type and any excluded point.

*Duplication.* `two_le_of_not_const` no longer reproves "a non-constant family on a fintype has
two indices"; it calls `Fintype.two_le_card_of_not_const`, the lemma `Contraction/` already
uses, through a one-line `funext` bridge. And `exists_max_erase`, which computed an argmax the
*inequality* discarded, was split: `one_le_split` works at an arbitrary index, and only the
equality case asks for the maximum.

Final counts after the pass: **eighty-three `ToMathlib/` modules, two hundred and fifty
lemmas, fourteen definitions; thirty-one of them imported by `FiniteFreeCurves/`.** `lake
build` green, `make` green with all three guards, and the changed pages rendered again.

### Second pass

A second `/code-review xhigh --fix` over the whole tree, run after the book, gave **nine
further findings, again none of them a mathematical error** and all different from the first
pass's — the pattern the project has seen since chapter 7. It fixed eight itself:

* three module docstrings: an overstated merge cost in
  `ToMathlib/Analysis/Convex/DoublyStochasticMatrix.lean` (the destination already reaches
  `Jensen.lean` through seven intermediate files — the exact trap `CLAUDE.md` warns about), a
  wrong home for `exists_ne` in the new `ToMathlib/Logic/Nontrivial/Basic.lean`, and the
  missing "why this is not in `ToMathlib/`" sentence on `exists_smul_of_mul_eq_mul`;
* **a restatement this session had itself created**: `Polynomial/SmoothRoots.lean` and
  `Tangent/Branches.lean` each re-derived
  `Polynomial.eval_derivative_ne_zero_of_roots_nodup`, which had been in `ToMathlib/` since
  the chapter-9 session and had no main-library consumer. Both now call it, which is why the
  count of `ToMathlib` modules the main library imports went from thirty-one to thirty-two;
* duplication *inside* the new code: five copies of `0 < n(n-1)` and of the two `ℕ`→`ℝ` casts
  in `EntropyCriterion.lean`, four copies of the truncated-subtraction bookkeeping in
  `Discriminant.lean`, two hand-rolled proofs of `Prod.mk_eq_zero` in `Arrangement.lean`, and
  one dead `have`.

The ninth — that `coordVec` restates the standard basis
`(Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))` — it reported and skipped as a
redesign. It is not: the identification is two lines (`funext`, `cases j`, `simp`), and with it
the independence lemma becomes `Basis.linearIndependent.comp`. Done by hand, with a docstring
saying why `coordVec` is still spelled out (the rest of the file uses its *duality* with
`coordFun`, not its basis-hood). Its follow-up note — that
`ToMathlib/Algebra/Polynomial/FieldDivision.lean` now serves chapters 4 and 10 as well as 5 —
was applied to the two places in the book that attribute it.

After both passes: `lake build` green (3924 jobs, the one documented `sorry`), `make` green
with all three guards, the axiom census unchanged (four conditional theorems), and the twelve
pages of chapter 11 rendered and read again.

### Third pass

A third `/code-review xhigh --fix` gave **eleven findings, again none of them a mathematical
error**; it cross-checked every new statement against the paper's eqs. (85)–(98) extracted from
the PDF, every `\lean{}` and `\file{}` citation in the book, and every `ToMathlib` merge-cost
claim against Mathlib's transitive import graph. It applied six: three more shared-proof
extractions inside the new code (the `rootPoly (sortedRoots …) = curvePoly …` bridge, which
moved to `Curve/Form.lean` as `rootPoly_sortedRoots_curvePoly` and `rootMultiplicity_curvePoly`;
the "a constant fiber would put `w` in the split locus" argument, three times in
`EntropyCriterion.lean`; two pairs of duplicated `have`s in `Discriminant.lean`), a regrouping
of the shared arithmetic of the two `ToMathlib` convexity theorems, and two documentation
corrections — including one this session had introduced (the merge-cost claim of
`ToMathlib/Analysis/Calculus/ImplicitFunction/Polynomial.lean` argued from a cycle that does
not exist; the real reason is layering) and one stale parenthetical in `CLAUDE.md`.

Of the five it reported and left, three were done by hand:

* `twoBlocks` was a re-implementation of `Composition.append (single r _) (single s _)`; it is
  now *defined* as that, with `blocks_twoBlocks` as the one lemma, and stays in `Covering.lean`
  with a docstring saying why (it is paper Corollary 7.6's hypothesis, not a general fact);
* the two degree-four theorems were renamed `cycleType_monodromy_twoOneOne` /
  `_oneTwoOne`, matching the `twoOneOne` / `oneTwoOne` they are about;
* `linearIndependent_coordVec`'s four-line `have` became `congrFun coordVec_eq_basis`.

Two were **declined, with reasons**, which is where this stops.
Unifying `IsBranchData.eventually_lt_iff_pos` and `_neg` — the reviewer's own suggestion is a
reflected `IsBranchData`; a cheaper sign-parameterised private lemma was drafted and measured
at about fifty lines against the fifty-six it would replace, so the deduplication is nominal
and the risk is not. And the shared coefficientwise skeleton of `scaleRoots_conv` and
`comp_C_mul_X_conv` is chapter-3 code in a foundational module, outside this session's diff;
extracting an `ext_conv` helper there is a change the project owner should make deliberately.

Across the three passes: twenty-six findings, **no mathematical error in any of them**;
eighteen fixed by the reviews, six by hand afterwards, two declined on the record.

### Rendering the changed pages

Per the project's rule, every page this session changed was rendered
(`gs -sDEVICE=png16m`) and read. Chapter 11 occupies PDF pages 124–134 (book pages 116–126);
the appendix tables A.1.1–A.1.3 and A.2.1 were re-read as well.

Three apparent defects at 150 dpi turned out to be **artifacts of the render resolution**: an
em-dash in the Corollary 7.7 discussion, the opening brackets of `[y : t]` on the chapter's
first page, and an em-dash at the start of a line inside the `Composition` Lean note. All three
are present both in the PDF's text layer and, at 400 dpi, in the ink. The lesson for later
sessions is that 150 dpi is *not* enough to judge thin punctuation: check the text layer with
`pypdf` first (a character the fifth failure mode drops is missing from the text layer too),
and re-render at 400 dpi before believing the eye.

One real, pre-existing wart was confirmed and left alone: **`ₗ` (U+2097) is drawn by the
`latinmodern-math` fallback as a math-italic subscript `l`**, not in the mono design, so
`→ₗ[ℝ]` in a listing looks like `→ι[ℝ]`. It is legible and correct, `make check-glyphs`
passes (a glyph *is* found), and it has been so since chapter 2 — the book has twelve such
occurrences in chapters 2, 3, 4, 11, 13 and 14. Reordering `\lstuniRanges`' fallback list
would change many other glyphs book-wide, which is not a chapter-11 change.

### Content that runs off the *right* margin

`make`'s three guards catch Unicode that `listings` misplaces, characters LuaTeX had to drop,
and content that runs off the *bottom* of a page. None of them catches an overfull `\hbox` —
content that runs off the **right** margin — although LuaTeX reports it in `main.log` exactly
as it reports the `\vbox` case. The check is

```bash
grep -n 'Overfull \\hbox' papers/main.log
```

It found ten. **Two were this session's and are fixed:**

* `chapter-11/section-3/subsection-2.tex`, the display of eqs. (95)–(97), 5.5pt too wide: the
  two `\qquad` separators are now `\quad`;
* `chapter-A/section-1/subsection-1.tex`, the A.1.1 `longtable`, 7.5pt too wide in **every**
  row including the header — its four `p{}` columns plus `\tabcolsep` add up to 16.07cm against
  a 15.8cm text block, so the whole table hung into the margin. The "Content" column is now
  3.0cm instead of 3.4cm. This one is older than the session, but the session is what widened
  the rows that made it visible, and the table is one this session edited.

**Seven remain, all in chapters this session did not otherwise touch**, so they are reported
rather than fixed:

| File | Line(s) | Too wide | Kind |
|---|---|---|---|
| `chapter-1/section-3/subsection-1.tex` | 31–43 | 6.3pt | prose with `\file{…Curve/TernaryForm.lean}` |
| `chapter-3/section-1/subsection-1.tex` | 4–6 | 16.1pt | Definition 3.1's inline math |
| `chapter-3/section-4/subsection-1.tex` | 27 | 13.3pt | milestone header bar (title + path) |
| `chapter-3/section-4/subsection-3.tex` | 12–22 | 53.1pt | the assumption `tabular{lll}` |
| `chapter-4/section-3/subsection-1.tex` | 11–15 | 30.9pt | prose with `\lean{hermite_eq_deriv_gaussian}` |
| `chapter-6/section-2/subsection-2.tex` | 10 | 25.8pt | the `\[ … \]` of paper Example 3.1 |
| `chapter-14/section-2/subsection-3.tex` | 3 | 41.6pt | prose with long `\lean{}`s |

Four of them (the prose ones) would go away at once with `\emergencystretch=1em` in
`preamble.tex`, at the price of reflowing the whole book; the milestone header wants a shorter
title, as two chapter-11 boxes did this session; the `tabular` wants `p{}` columns, as A.1.1
just got; and the display wants its separators narrowed, as eq. (95)–(97) just did. Clearing
all seven is what would let a fourth guard, `make check-hbox`, be wired in beside the other
three — which is the right end state, since this failure is as silent to `make` as the other
three were.

## Follow-up prompt: clear all seven and add the guard

> Yes, please clear all seven and add the check-hbox guard.

### One of the seven was not cosmetic

Rendering Milestone 3.8's header at 400 dpi showed that an overfull `\hbox` in a `tcolorbox`
**title bar is clipped, not merely pushed into the margin**: the bar read
`Milestone 3.8  Real-rootedness of the outputFiniteFreeCurves/Convolution/RealRooted.lea` —
the `\hfill` between title and path had collapsed to nothing and the last characters of the
file name were *absent from the PDF*, with nothing in the log but the overfull warning. So this
class belongs with the other three silent failures after all, and the premise of the Makefile's
own comment ("an overfull `\hbox` only sticks into the margin, which one can see") was wrong.
That comment is corrected.

The cause is that `after title` typeset the path as `\texttt{\detokenize{#3}}`, which has **no
breakpoint anywhere**, so TeX could neither break the header nor shrink it. Reproduced in a
14-line standalone file (`\documentclass[11pt,a4paper,openany]{book}` — at `10pt` it does not
reproduce), which also showed the fix.

### What was changed

Two of the four shapes now cure themselves, so the fix is in `preamble.tex` and the Makefile
rather than in the chapters:

* **`after title={\hfill\normalfont\small\path{#3}}`** — `\path` breaks after a `/`, so a
  header too long for one line wraps instead of clipping. Headers that fit are unchanged; the
  two multi-file headers (Milestones 4.6 and 4.9) now break after a `/` rather than after the
  `, ` between file names, which is if anything tighter.
* **`\emergencystretch=2em`** — TeX's third line-breaking pass, which runs *only* on a
  paragraph that would otherwise be overfull. Measured by building the book with it at `0pt`
  and at `2em` and diffing the underfull lists: it cleared all four prose cases (chapters 1, 3,
  4 and 14) and introduced **exactly one** loose line in the whole book, Definition 3.1 at
  badness 1424, against 40 pre-existing underfull lines, several at badness 10000.

Three local changes for the shapes `\emergencystretch` cannot reach:

* `chapter-3/section-4/subsection-1.tex` — Milestone 3.8's title, "Real-rootedness of the
  output", left the path no room even with `\path`: it wrapped with no gap and a lone `lean` on
  the second line. It is now **"Walsh for root vectors"**, which is what the box contains
  (`exists_rootPoly_conv`, `realRooted_rootPoly_conv`, `rootPoly_sortedRoots_conv`). The
  candidates were measured with `\savebox`/`\the\wd` rather than guessed: the bar's inner
  width is 445.4pt, the path is 208.8pt, so the title must stay under 236.6pt — "Walsh for root
  vectors" is 208.4pt (27pt of gap), "Root-vector form of Walsh" 232.5pt (3pt) and the old title
  249.9pt. No prose cites the title; `\ms`/`\cref` print only the number.
* `chapter-3/section-4/subsection-3.tex` — the assumption table was `{@{}lll@{}}` and its widest
  row made it 53pt wider than the text block. It is now three `>{\raggedright}p{}` columns,
  3.1 + 6.6 + 5.2cm.
* `chapter-6/section-2/subsection-2.tex` — paper Example 3.1's display carried the identity and
  both matrices on one line; it is a two-line `gather*` now.

One further tweak, for typography rather than for the guard: `degree~$n$~is` in Definition 3.1,
which stops "is" from being left alone on a third line after `\emergencystretch` re-broke the
paragraph.

### The guard

`make check-hbox` greps `main.log` for `^Overfull .hbox`, prints each one with two lines of
context and exits 1; it is wired into the `main.pdf` rule after `check-overflow` and, like the
others, can be run on its own. The comment above the rule lists the four shapes and their
fixes, so the next person who trips it is told what to do. Tested both ways: it fails on a log
with a fabricated overfull line and passes on the real one.

### The book's own maintenance rules

Appendix A.2.2 listed only two of the guards: `check-overflow` was added in
`records/20260917_180012` and never written up there. It now has an item for each of the four,
and the closing paragraph says that three of them read `main.log` and that each can be run on
its own. That is a pre-existing gap in the book, closed here because this session added the
fourth guard.

### Result

`make`: 197 pages, "check-listings: 175 files, every listing character is covered",
"check-glyphs: every character reached the PDF.", "check-overflow: no page overflowed.",
"check-hbox: nothing ran into the margin." **Zero** overfull `\hbox`es, down from ten; 41
underfull, up from 40. No LaTeX error. Every page that changed was rendered and read: the two
chapter-3 spots, chapter 6's display, chapters 1, 4 and 14's prose, and the two multi-file
milestone headers. No Lean file was touched; `lake build` is unchanged.
