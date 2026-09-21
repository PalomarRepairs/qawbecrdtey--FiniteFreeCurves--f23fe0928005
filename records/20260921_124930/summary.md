# Session 20260921_124930 — the repository `README.md`

## Prompt

> Now create a `README.md` for those who will look into this repository. Specify which
> declaration maps to `Theorem 1.1`, `Theorem 1.2`, `Corollary 1.3`, `Theorem 1.4`, and
> `Theorem 1.5`.

## What was done

`README.md` at the repository root was replaced. It had been the unmodified Lake template (the
GitHub Pages / Actions setup boilerplate from `lake new`), which said nothing about the project.
The new file is 297 lines and has these sections:

* what the repository is, with the paper's arXiv number and the two non-code deliverables;
* **Where the paper's main results live** — the requested map, as a table plus the Lean
  signatures of the five statements in full;
* **What rests on the one `sorry`** — the statement of `HeltonVinnikov.classGroup_exists_pow_eq`
  and a two-column table of what does and does not reach `sorryAx`;
* building (Lean, Loogle, the book), the repository layout and the subproject/`ToMathlib` rules,
  a vocabulary table (paper notion → Lean name → file), the house conventions, and pointers into
  the book and `records/`.

Nothing under `FiniteFreeCurves/`, `ToMathlib/`, the three subprojects or `papers/` was touched.

## The requested map

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1, eq. (9) | `FiniteFree.exists_symm_pencil` | `FiniteFreeCurves/Curve/Defect.lean` |
| Theorem 1.1, eq. (10) | `FiniteFree.defect_eq_offDiagEnergy` | `FiniteFreeCurves/Curve/Defect.lean` |
| Theorem 1.1, eq. (34) | `FiniteFree.defect_eq_zero_iff` | `FiniteFreeCurves/Curve/Defect.lean` |
| Theorem 1.2, eq. (11) | `FiniteFree.splitsIntoLines_curvePoly_iff` | `FiniteFreeCurves/Curve/Split.lean` |
| Theorem 1.2, eq. (12) | `FiniteFree.splitsIntoLines_curvePoly_iff_mem_splitLocus`, `finrank_splitLocus` | `FiniteFreeCurves/Curve/Split.lean` |
| Corollary 1.3, eq. (13) | `FiniteFree.sum_sq_jacobian_eq_iff` | `FiniteFreeCurves/Curve/SingularDirection.lean` |
| **Remark** 1.4 | — (see below) | — |
| Theorem 1.5 (Stam) | `FiniteFree.stam_eq_iff` | `FiniteFreeCurves/Equality/Stam.lean` |
| Theorem 1.5 (entropy power) | `FiniteFree.entropyPower_eq_iff` | `FiniteFreeCurves/Equality/EntropyPower.lean` |
| Theorem 1.5 (the two agree) | `FiniteFree.invFisher_eq_iff_entropyPower_eq` | `FiniteFreeCurves/Equality/EntropyPower.lean` |
| Theorem 1.6 | `homogeneousComponent_localEq`, `eq_of_two_le_rootMultiplicity`, `collisionLocus_eq` | `Geometry/Singularities.lean`, `Geometry/Arrangement.lean` |

**The prompt's `Theorem 1.4` does not exist.** The paper's number 1.4 is **Remark 1.4**, which
sits immediately after Corollary 1.3 and says that both simplicity hypotheses are needed: for
`P_β = xⁿ` the output is `P_α` and every centered `u ⊕ 0` preserves norm, an `(n-1)`-dimensional
space. Checked three ways: `pypdf`'s text of the PDF (the sentence "Remark1.4.The distinction
between the two simplicity hypotheses is important. If `P_β = x^n` …" runs on directly from
Corollary 1.3's eq. (13); the only other "1.4"s in the paper are citations, `[KS06, Proposition
1.4]`), the book's Appendix A.1.1 table (the row reads "Remark 1.4 … (remark)"), and the book's
`papers/chapter-7/section-3.tex`, which states it as a `remark` environment. It has no Lean
declaration of its own: its content is the `hβ : Function.Injective β` hypothesis carried by
`splitsIntoLines_curvePoly_iff` and `sum_sq_jacobian_eq_iff`, and the computation behind the
counterexample is `FiniteFree.conv_X_pow`. The README says all of this in a blockquote under the
table rather than silently omitting the row, so a reader who comes with the same question is not
left guessing.

## Verification

Both claims the README makes about the state of the package were checked, not copied from
`CLAUDE.md`:

* `lake build` — **exit 0**, 3931 jobs, and exactly one warning,
  `HeltonVinnikov/Hanselka.lean:95:8: declaration uses 'sorry'`. `grep` for a `sorry` *term*
  across all five libraries finds that one line and no other.
* `#print axioms` on 34 declarations, in three scratch files under the session scratchpad. Every
  row of the README's conditional/unconditional table is from that output. Confirmed conditional:
  `exists_symm_pencil`, `defect_nonneg`, `defect_eq_zero_iff`, `sum_sq_jacobian_le`, `stam`,
  `sum_sq_jacobian_eq_iff`, `weighted_score_eq_iff`, `stam_eq_iff`, `entropyPower_eq_iff`,
  `invFisher_eq_iff_entropyPower_eq`, `entropy_concave`, `heltonVinnikov`. Confirmed
  **unconditional**: `defect_eq_offDiagEnergy`, `sum_sq_jacobian_balance`, `curvePoly_quadratic`,
  `represents_quadratic`, `collision_param_unique`, `exists_common_collapse`,
  `splitsIntoLines_curvePoly_iff`, `splitsIntoLines_curvePoly_iff_mem_splitLocus`,
  `splitLocus_inf_separatelyCentered`, `finrank_splitLocus`, `homogeneousComponent_localEq`,
  `two_le_rootMultiplicity_of_homogeneousComponent`, `eq_of_two_le_rootMultiplicity`,
  `collisionLocus_eq`, `isHermiteRoots_heatFlow`, `hasDerivAt_entropy_heatFlow`,
  `centeredDist_rootMap_lt_iff`, `tendsto_fisherInfo_mul`,
  `isGreatest_isStabilityConstant_three`, `conv_X_pow`, `RealRooted.conv`,
  `exists_atom_of_two_le_rootMultiplicity_conv`.
* Module counts in the layout section are `find … -name '*.lean' | wc -l`: 59 under
  `FiniteFreeCurves/`, 86 under `ToMathlib/`, 4 `Walsh/`, 7 `Fujie/`, 12 `HeltonVinnikov/`.

## One correction made while writing

`conv_X_pow` was first written in the README as `Polynomial.conv_X_pow`. It is in namespace
`FiniteFree` (`Convolution/Def.lean` opens `Polynomial` but declares inside `namespace
FiniteFree`), so the qualified name was wrong; fixed before finishing.

## Not done, deliberately

* **The book was not touched.** Appendix A.1.3's file tables list the Lean modules of the five
  libraries; a repository-root `README.md` is not one, so there is no table row for it and no
  milestone box is affected. Nothing in the README states a Lean fact the book does not already
  state.
* **`CLAUDE.md` was not extended.** No new Mathlib pitfall was found this session — the only
  tools used were `grep`, `pypdf`, `lake build` and `#print axioms`, all already documented.
* No commit was made (the user makes every commit).

## Open `sorry`s

One, unchanged: `HeltonVinnikov.classGroup_exists_pow_eq` in `HeltonVinnikov/Hanselka.lean`
(Hanselka's Theorem 4.1 — the class group of a Dedekind domain finitely generated over an
algebraically closed field of characteristic zero is divisible).

## Dead ends

None. The only surprise was the prompt's `Theorem 1.4`, resolved as above.

## Mathlib lemmas searched for

None — no Lean code was written this session.

---

## Follow-up prompt

> Please insert Theorem 1.6 into the list, too.

Theorem 1.6 was already in the README's top table (both rows, added in the first prompt); what it
was missing from was the **"The statements in full"** subsection below it, which had given the
Lean signatures of Theorems 1.1, 1.2, Corollary 1.3 and Theorem 1.5 and stopped there. That is
the list the prompt meant, and a Theorem 1.6 subsection was inserted at its end.

The paper's Theorem 1.6 has three assertions, which are four Lean theorems in two files:

| Paper's assertion | Lean | File |
|---|---|---|
| every real singularity is an ordinary multiple point with distinct real tangent lines | `homogeneousComponent_localEq` | `Geometry/Singularities.lean` |
| … and nothing smooth is mistaken for one (the converse) | `two_le_rootMultiplicity_of_homogeneousComponent` | `Geometry/Singularities.lean` |
| they lie in at most one fiber of `[x:y:t] ↦ [y:t]` | `eq_of_two_le_rootMultiplicity` | `Geometry/Singularities.lean` |
| eq. (16), the arrangement `Σ_r = ⋃_{\|S\|=n-r} (L_{α,β} + ℝ^S)` | `collisionLocus_eq` | `Geometry/Arrangement.lean` |

All four signatures are quoted verbatim. The top table's first Theorem 1.6 row was extended with
the converse theorem, which it had omitted, and its "Statement" cell now reads "real
singularities are ordinary, and lie in one fiber".

### One claim corrected before finishing

The section first ended "All four are unconditional, and **no statement of the chapter** needs
the paper's `2 ≤ n`." The second half is false as stated: `collisionLocus_self`
(`Geometry/Arrangement.lean:469`) does carry `(hn : 2 ≤ n)`. Narrowed to "none of **them**
carries the paper's `2 ≤ n`", which is what the four signatures show. The unconditionality half
was already verified by `#print axioms` in the first prompt (all four: `[propext,
Classical.choice, Quot.sound]`).

`tangentPoly`/`tangentConst` (`Tangent/Convolution.lean:134,149`) and `IsLocalEquation`
(`Geometry/LocalEquation.lean:59`) were confirmed to be where the prose says they are. No Lean
file was touched, so no rebuild was needed.
