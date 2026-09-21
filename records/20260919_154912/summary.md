# Session 2026-09-19 15:49 UTC — Chapter 7, the split classification

## Prompt

> Now let's work on Chapter 7. Please take special care of the correctness of definitions and
> theorems along with code quality as the codebase is getting large.

Book chapter 7 = paper Section 3, second half: Lemma 3.3, Lemma 3.4, Theorem 1.2 with the split
locus, Corollary 1.3.

## Result

Chapter 7 is done. Four new modules of `FiniteFreeCurves/Curve/`, one new `ToMathlib/` module,
additions to six existing modules (plus a two-line refactor of `Curve/Defect.lean` and the two
root modules), the book updated, no new `sorry`. `lake build` is clean
(3875 jobs) with the package's single known `sorry`, `HeltonVinnikov.classGroup_exists_pow_eq`.

`#print axioms` on the eighteen new or changed declarations: **only `sum_sq_jacobian_eq_iff`
reaches `sorryAx`**. Lemmas 3.3 and 3.4, Theorem 1.2 and the whole split locus are
unconditional, which is what §7.2.2 of the book had predicted but not yet delivered — the
split classification now rests on nothing at all (Walsh and Fujie being proved).

## Method

Spec first (`chapter-sessions-parallel-workers`), in the scratchpad, before any proof:
module map, exact statement shapes, hypotheses, routes, ownership. **No forks**: the four
modules form a chain (`Collision → Rigidity → Split → SingularDirection`), so there was nothing
disjoint to own, exactly as in the chapter-6 session. Then the shared additions to the frozen
foundational modules, then the four modules in order, then `/code-review xhigh`, then the book.

Before writing the book, paper equations (46), (47) and (48) were checked **numerically** in
Python (scratchpad `check46.py`): the coefficient formula for `⊞ₙ`, random `α, β, a, b, c, y, t`
in degrees 2–4. Eq. (46) agrees to `1e-13`; `J(α° ⊕ β°) = γ°` agrees to finite-difference
accuracy; `‖γ°‖² = ‖α°‖² + ‖β°‖²` is exact. A velocity off the split locus was checked to give
a non-affine output motion, so the forward direction of Theorem 1.2 has content and the right
orientation.

## What was built

### New modules

`FiniteFreeCurves/Curve/Collision.lean` (Lemma 3.3, `ms:lemma33`)
: `card_add_card_le_of_mul_ne_mul` (the incidence count for one input),
  `collision_param_unique` (paper Lemma 3.3), `collision_time_unique` (the affine chart
  `y = 1`).

`FiniteFreeCurves/Curve/Rigidity.lean` (Lemma 3.4, `ms:lemma34`, `ms:constant-output`)
: `variance_add_smul_of_affine` (variance additivity read along the trajectory),
  `variance_velocity_add` (`Var z = Var u + Var v`), `exists_common_collapse`.

`FiniteFreeCurves/Curve/Split.lean` (Theorem 1.2, `ms:split`, `ms:splitlocus`)
: `splitLocus`, `mem_splitLocus_iff`, `curvePoly_smul_one_add_smul_balance` (paper eq. (46)),
  `splitsIntoLines_curvePoly_of_mem_splitLocus`, `splitsIntoLines_curvePoly_iff`,
  `splitsIntoLines_curvePoly_iff_mem_splitLocus`, `finrank_splitLocus`.

`FiniteFreeCurves/Curve/SingularDirection.lean` (Corollary 1.3, `ms:cor13`)
: `jacobian_balance` (paper eq. (47)), `sum_sq_jacobian_balance`,
  `splitLocus_inf_separatelyCentered`, `sum_sq_jacobian_eq_iff`.

`ToMathlib/Data/Fintype/Card.lean`
: `Finset.card_add_card_le_fintypeCard_add_card_inter` — two finsets of a fintype overlap by
  at least `#s + #t - card α`. Mathlib has `card_union_add_card_inter` and `card_le_univ`
  separately. (Renamed and moved here from `Data/Finset/` by the second review, below.)

### Additions to existing modules

* `Polynomial/RootVector.lean`: `rootMultiplicity_rootPoly` (multiplicity as a block size, over
  any `[IsDomain R] [DecidableEq R]`), `nodup_roots_rootPoly_iff` (extracted from the old
  anonymous `have key` inside `simpleRooted_rootPoly_iff`, which now uses it),
  `sortedRoots_rootPoly_comp_sort` (`sortedRoots n (rootPoly ρ) = ρ ∘ Tuple.sort ρ`, no
  hypothesis). New `public import Mathlib.Data.Fin.Tuple.Sort`.
* `Polynomial/Statistics.lean`: `sum_sq_balance`, `variance_eq_zero_iff_exists_smul_one`,
  `balance_ne_zero_of_injective`, `variance_add_add_variance_sub` (the second difference),
  `sum_smul_one_add_smul_balance`.
* `Convolution/Moments.lean`: `sum_sq_balance_sortedRoots_conv` (paper eq. (48)).
* `Convolution/Atoms.lean`: `exists_collision_blocks_of_not_nodup` (Fujie in root-vector form);
  `open Finset` added.
* `Curve/Form.lean`: `curvePoly_one` (the fiber over `y = 1` is the convolution of the moving
  inputs); `Curve/Defect.lean`'s `sortedRoots_curvePoly_one` reproved through it.
* `Score/RootMap.lean`: `rootMap_balance` (`Ω(α°, β°) = Ω(α, β)°`) and
  `hasDerivAt_rootMap_line` (the chain rule along a line of inputs, extracted from
  `Curve/Defect.lean`). New `public import FiniteFreeCurves.Convolution.Moments`.

## Statement changes against the book's plan, and why

Every one of these is an application of the project's rule to check whether a hypothesis is
part of a statement before adding it.

| planned | delivered | reason |
|---|---|---|
| `collision_param_unique` with `(y₁,t₁) ≠ 0`, `(y₂,t₂) ≠ 0` | no such hypotheses | the conclusion `y₁t₂ = y₂t₁` is *true* at the origin — both sides are `0` — so the degenerate parameter is harmless rather than excluded |
| `exists_common_collapse` with `hn : 2 ≤ n` | no `hn` | `hz : ∃ i j, z i ≠ z j` already forces `2 ≤ n` |
| `exists_common_collapse` with `hγ : Function.Injective γ` | derived inside | `hΩ 0` is `P_α ⊞ P_β = P_γ`, and `hα` + Fujie make the output simple (found by the code review) |
| `splitsIntoLines_iff` with `hn : 2 ≤ n` | no `hn` | for `n ≤ 1` both sides hold, with `c = 0` |
| `norm_jacobian_eq_iff` with `hn : 2 ≤ n` | `sum_sq_jacobian_eq_iff`, no `hn` | for `n ≤ 1` the space `𝒱` is `{0}`; `n = 0` is handled by the vectors being unique |
| `finrank_splitLocus` with `hβ` | only `hα` and `2 ≤ n` | one nonzero `α°` already makes the three generators independent |
| `curvePoly_balance_velocity` (paper eq. (42)) | **dropped** | nothing needs it; see below |
| `eq_zero_of_roots_curvePoly_const` | `variance_velocity_add`, in `Curve/Rigidity.lean` | the honest statement is `Var z = Var u + Var v`, which needs no hypothesis and is what the classification consumes |
| `jacobian_radial`, `sum_sq_balance_rootMap` | `jacobian_balance`; eq. (48) is `sum_sq_balance_sortedRoots_conv` in `Convolution/Moments.lean` | `rootMap` is definitionally `sortedRoots n (… ⊞ …)`, so a `rootMap` copy of (48) would be a restatement |
| `splitLocus_inf_separatelyCentered` in `Curve/Split.lean` | in `Curve/SingularDirection.lean` | it is the only statement about the split locus that mentions `𝒱`; keeping `𝒱` out of `Split.lean` is what keeps the classification free of `Score/Transport.lean` and its Hermite machinery |

### Paper eq. (42) is dead code and is not formalized

The paper reduces Theorem 1.2 to the separately centered space by the shear
`h_w(x,y,t) = h_{u°⊕v°}(x - t(a+b), y, t)`, so that the two translation speeds can be recovered
at the end as `a = ū`, `b = v̄`. The formal proof does not need it: **both branches of the case
analysis produce `a` and `b` directly** — in the parallel branch they are the two constant
velocities `variance_velocity_add` supplies, in the other they are `(K - ᾱ)/t₀` and
`(L - β̄)/t₀` for the two collapse values of Lemma 3.4. So the planned lemma would have had no
consumer, and per `check-necessity-before-milestone` it was dropped rather than written; the
book's §7.2.1 keeps the paper's proof and a `leannote` records the departure.

### Convolution vocabulary, not `curvePoly`

Lemma 3.4, `variance_velocity_add` and the case analysis of Theorem 1.2 are stated with
`rootPoly (α + t • u) ⊞[n] rootPoly (β + t • v) = rootPoly (γ + t • z)`, which is paper eq. (41)
("as unordered root multisets": two monic real-rooted polynomials of the same degree are equal
exactly when their root multisets are). The new `curvePoly_one` is the bridge, used once in
`Collision.lean` and once in `Split.lean`. Nothing in `Rigidity.lean` mentions the curve.

## The code review (`/code-review xhigh`) and what it changed

The review confirmed the build and the axiom claims and found no false theorem. Twelve findings,
all acted on:

1. *(correctness of documentation)* "dimension three in every degree" is false for `n ≤ 1`, and
   the theorem right below it carries `2 ≤ n`. Fixed in the Lean docstring, the module
   docstring and the book (§7.2.3).
2. The record directory was empty while seven book status lines pointed at it — this file.
3. `Collision.lean`'s module docstring claimed `[0 : 1]` "is a genuine collision parameter";
   it only *can* be one (it is exactly when `P_u ⊞ P_v` has a repeated root, e.g. for a pure
   translation). Reworded.
4. `Atoms.lean`'s module docstring still said the file restates nothing; it now has
   `exists_collision_blocks_of_not_nodup`. Docstring and the matching CLAUDE.md sentence fixed,
   with the reason that this is the passage to root vectors and not the declaration
   `records/20260915_145524` deliberately dropped (that one was a polynomial-vocabulary
   weakening that hid the exact multiplicity; this one hides nothing, because the atom theorem
   is still visible through the same import).
5. `hγ` in `exists_common_collapse` is derivable — dropped (see the table above).
6. `hline`/`hjac` in `SingularDirection.lean` duplicated `hline`/`hroot` in `Defect.lean`.
   Extracted as `hasDerivAt_rootMap_line` in `Score/RootMap.lean`; both call sites turned over
   to it, thirteen lines of chain-rule boilerplate removed.
7. The coordinate sum `∑ (a + c ρ°ᵢ) = na` was inlined twice. Extracted as
   `sum_smul_one_add_smul_balance` in `Polynomial/Statistics.lean`; both call sites turned over.
8. The "variance of the sorted output" step was written twice inside `Rigidity.lean`. Hoisted as
   `variance_add_smul_of_affine`; both theorems of the file now start from it.
9. Two identical `by have := variance_nonneg u; …; linarith` blocks in `Split.lean`. Merged.
10. `card_add_card_le_of_mul_ne_mul` mentions no project vocabulary, so it belongs in
    `ToMathlib/`. **Partly accepted**: what is genuinely general is
    `#s + #t ≤ card α + #(s ∩ t)`, which is now
    `Finset.card_add_card_le_fintypeCard_add_card_inter` in `ToMathlib/Data/Fintype/Card.lean`; the
    two-parameter statement about the fibers of `y ρ + t ω` is the incidence step of paper
    Lemma 3.3 and stays with its consumer, with a docstring saying so. (Precedent: the two
    theorems of `HeltonVinnikov/Degree.lean` that state only Mathlib facts.)
11. `sum_sq_jacobian_eq_iff`'s docstring cited `sum_sq_jacobian_le`, which lives in
    `Curve/Stam.lean` and is not imported here. Reworded to name the file, and to say that "the
    operator norm is 1" is that bound together with `sum_sq_jacobian_balance` and is
    deliberately not a single declaration, since `‖J|_𝒱‖` would need the restricted operator.
12. Two declarations both labelled "Paper eq. (48)". `sum_sq_jacobian_balance` is now labelled
    "Corollary 1.3, first assertion: eq. (47) followed by eq. (48)", so a grep for a paper
    equation number still has one answer.

## Mathlib names: found

`Finset.card_le_one`, `Finset.card_union_add_card_inter`, `Finset.card_le_univ` (already
`Fintype.card α`, no `card_univ` step), `Multiset.count_map`, `Polynomial.count_roots`,
`Fintype.linearIndependent_iff`, `finrank_span_eq_card` (root namespace, `Fintype`-indexed
family), `Submodule.mem_span_insert`, `Submodule.mem_span_pair`, `Submodule.mem_span_singleton`,
`Submodule.span_le`, `Matrix.range_cons`, `Matrix.range_cons_cons_empty`, `Ioi_mem_nhds`,
`Fintype.balance_add`, `Fintype.balance_sub`, `Fintype.sum_balance`, `Fintype.card_mul_expect`,
`Tuple.sort`, `Tuple.monotone_sort`, `hasDerivAt_pi`, `HasDerivAt.congr_of_eventuallyEq`,
`HasDerivAt.unique`, `HasFDerivAt.comp_hasDerivAt_of_eq`.

## Mathlib names: missing

* "two finsets of a fintype overlap unless they are small" — only the exact count
  `card_union_add_card_inter` and the bound `card_le_univ` exist separately. Now
  `Finset.card_add_card_le_fintypeCard_add_card_inter` in `ToMathlib/Data/Fintype/Card.lean`.

## Pitfalls hit (all at Mathlib `v4.33.1`)

* The comprehension notation `#{i | p i}` is **scoped to `Finset`**: without `open Finset` the
  parser fails at `#`. `open Finset in` before the one declaration is enough
  (`Polynomial/RootVector.lean` does that). Over `ℝ` it drags in `Real.decidableEq`, which is
  noncomputable, so a `def` using it would need `noncomputable`; a `theorem` is fine.
* `{i | p i}` **elaborates as a `Set`** wherever the expected type is not propagated — writing
  `#({i | p i} ∩ {i | q i})` fails with "has type `Set (Fin n)` but is expected to have type
  `Finset ?m`". Introducing the two finsets through a helper `∀ I J : Finset (Fin n), …` and
  closing with `refine key _ _ ?_` fixes it.
* `Multiset.count_map` gives `card (s.filter fun a ↦ b = f a)` — the equation is **reversed**
  relative to `#{i | ρ i = a}`. `simp only [eq_comm]` then `rfl` closes it; `Finset.card_filter`
  does not.
* `rw [Prod.ext_iff] at h` leaves the projections unreduced: the hypothesis becomes
  `(u, v).1 = …`, and a later `rw [h.1]` reports "did not find `(u, v).1`" in a goal about `u`.
  `congrArg Prod.fst h` has the reduced type and works.
* `simpa using hρ h01` does **not** turn `(⟨0, _⟩ : Fin n) = ⟨1, _⟩` into `False` — simp made no
  progress at all. `congrArg Fin.val` first, then `simp at`.
* A lemma stated about `sortedRoots n (rootPoly α ⊞[n] rootPoly β)` does not `rw` inside a goal
  that displays `rootMap α β`, although the two are definitionally equal (`rootMap` is a plain
  `def`). Quote it as a `have` whose statement is written with `rootMap`; that typechecks by
  unfolding, and then `rw` works. The same trick is needed for `expect_sortedRoots_conv` inside
  `rootMap_balance`.
* `congr 1 with i` on `rootPoly A = rootPoly B` sometimes closes the goal outright (the two
  argument functions are defeq), and then the next tactic reports "no goals"; sometimes it
  leaves the pointwise goal. Both happen in this session's files.
* A `by rwa [curvePoly_one]` proof passed to a lemma with two implicit parameters of the same
  type let the elaborator unify `t₁` with `t₂`, producing the vacuous `t₂ = t₂`; pinning both
  with `(t₁ := t₁) (t₂ := t₂)` fixes it.
* `Finset.card_le_univ` already produces `Fintype.card α`; `rw [card_univ]` then fails.

## Dead ends

* **`separatelyCentered` was almost moved** from `Score/Transport.lean` down to
  `Polynomial/Statistics.lean`, so that `Curve/Split.lean` could state
  `splitLocus_inf_separatelyCentered` without importing the Hermite machinery. Rejected: the
  move would force a rebuild of everything above `Statistics.lean` and would put a definition
  about pairs of velocity vectors in the file about the statistics of one. Moving the single
  affected *theorem* to `Curve/SingularDirection.lean` — which needs `𝒱` anyway — achieves the
  same separation at no cost.
* **Stating Lemma 3.4's hypothesis with root multisets** (`(curvePoly α β u v 1 t).roots =
  Finset.univ.val.map (fun i ↦ γ i + t * z i)`), as the book planned. Equivalent, but every use
  would convert to polynomials first; the polynomial form is what the producer has and what the
  consumers want.
* **`card_add_card_le_of_mul_ne_mul` with the blocks written as `#{i | y * ρ i + t * ω i = a}`.**
  Fujie's theorem produces them as `#{i | (y • ρ + t • ω) i = a}`, and the two do not match
  syntactically, so `lia` could not combine the four bounds. Stating the lemma in the `•` form
  removes the conversion and reads better ("the moving vector").

## Open `sorry`s

One, unchanged: `HeltonVinnikov.classGroup_exists_pow_eq` (Hanselka's Theorem 4.1), in
`HeltonVinnikov/Hanselka.lean`. Nothing in chapter 7 adds to it;
`FiniteFree.sum_sq_jacobian_eq_iff` is the only declaration of the chapter that reaches it, and
only through `defect_eq_zero_iff`.

## Book

`make` in `papers/` succeeds; 177 pages; no undefined reference, `check-listings`,
`check-glyphs` and `check-overflow` all pass; the eleven overfull hboxes are the pre-existing
ones.

Updated: all of `chapter-7` (the four milestone boxes, the new
`lem:velocity-variance`, three new `leannote`s recording the departures listed above); the
milestone boxes `ms:rootpoly`, `ms:sortedroots`, `ms:statistics` (chapter 2),
`ms:conv-additivity`, `ms:conv-atoms` (chapter 3), `ms:roots-smooth` (chapter 4),
`ms:curvepoly` (chapter 5), each with its new declarations and an amended status line; the
`ToMathlib` census in chapter 2 §1.4; the Fujie and Helton–Vinnikov consumer subsections
(chapter 13 §2.3, chapter 14 §2.3); and Appendix A.1.1, A.1.2, A.1.3, A.2.1.

`\deps` lines changed only by additions (`ms:lemma33` gained `ms:conv-atoms`;
`ms:constant-output` gained `ms:sortedroots`; `ms:split` gained `ms:roots-smooth` and
`ms:constant-output`; `ms:splitlocus` gained `ms:statistics` and `ms:transport`; `ms:cor13`
gained `ms:splitlocus` and `ms:conv-additivity`). Every one of them is a milestone of a theme
that already has an arrow into the target theme, or of the target theme itself, so **Figure 1.1
is unchanged**: `ms:conv-atoms` and `ms:conv-additivity` are in the convolution node and
`ms:statistics` in the polynomial node, both of which reach the split and `cor13` nodes through
the chain already drawn; `ms:roots-smooth` and `ms:transport` are in the root-map node, which
reaches them through the curve node; `ms:constant-output` and `ms:splitlocus` are inside the
split node.

## Next

Chapter 8 (`Equality/`): Proposition 4.1, Theorem 1.5, Corollary 4.2, Theorems 4.3–4.4. Its
interface into chapter 7 is `sum_sq_jacobian_eq_iff`, so everything it proves will reach
`sorryAx` through the Helton–Vinnikov assumption.

## Follow-up prompt: second code review (`/code-review xhigh --fix`)

> `/code-review xhigh --fix`

A second review, run over the whole working tree rather than the chapter-7 diff alone: the four
new `Curve/` modules, the two of chapter 6 (`Defect.lean`, `Stam.lean`, still uncommitted), the
additions to eight existing modules, the two new `ToMathlib/` modules, the book and `CLAUDE.md`.

**No correctness finding**, as in the first review. The mathematics of every new statement was
re-derived independently (including paper Example 3.1 against the Lagrange identity), the
`#print axioms` claims in the three new module docstrings and in `CLAUDE.md` were recomputed and
are exactly right, the `ToMathlib/` census reproduces under the recipe `CLAUDE.md` prescribes
(sixty-nine modules, two hundred and nineteen `^theorem`s, fourteen definitions), both
merge-cost claims were checked transitively, the single-importer invariant holds for all three
subprojects, and `FiniteFreeCurves.lean` imports all thirty modules. Eleven findings, all about
placement, naming and documentation.

### Applied by the review

1. **The book's `ms:statistics` count was wrong** — `papers/chapter-2/section-2/subsection-3.tex`
   said "fourteen lemmas listed" where the listing and `Polynomial/Statistics.lean` have fifteen.
   The chapter-7 diff had bumped `9 → 14` for five new lemmas and carried an existing off-by-one
   forward; the count recipe is `grep -c '^theorem'`, as for the `ToMathlib/` census.
2. **The new `ToMathlib/` module did not mirror its destination.** Its docstring and the book
   both named `Mathlib/Data/Fintype/Card.lean` — correctly: that is where `Finset.card_le_univ`
   lives (line 115), and `Mathlib/Data/Finset/Card.lean` cannot host the lemma without an import
   cycle — while the file sat at `ToMathlib/Data/Finset/Card.lean`. Moved to
   `ToMathlib/Data/Fintype/Card.lean`, visiting `ToMathlib.lean`, the Appendix A.1.3 table, the
   chapter-2 census, the `CLAUDE.md` directory census, the consumer's import and docstring, and
   (afterwards, three stale paths the `--fix` pass missed) this record. The lesson is now in
   `CLAUDE.md`: **a `ToMathlib/` path is a claim about where the lemma upstreams to, and the
   destination is where the lemma the proof *uses* lives, not where the namespace suggests.**
3. **`Curve/Stam.lean` did not say it is entirely conditional.** Every neighbouring module of
   chapters 6–7 states its axiom status; this one described "the finite free Stam inequality,
   for all monic real-rooted inputs" and left a reader to discover that all four of
   `sum_sq_jacobian_le`, `weighted_score_contraction`, `invFisher_le_invFisher_rootMap` and
   `stam` reach `sorryAx` through `defect_nonneg`. A paragraph now names them.
4. **Dead import.** `Curve/TernaryForm.lean` imported `Mathlib.Data.Fin.Tuple.Sort`, which
   `Polynomial/RootVector.lean` — imported publicly one line above — gained this session.
5. **A duplicated derivation.** `γ = Ω(α, β)` from an orthogonal diagonalisation was written
   out twice in `Curve/Defect.lean`. Extracted as `Represents.eq_rootMap_of_transpose_mul`;
   `exists_transpose_mul_eq_diagonal_rootMap` and `defect_eq_zero_of_splitsIntoLines` both use
   it, with unchanged axiom profiles.

### Applied afterwards, on re-reading the findings the `--fix` pass had skipped

6. **The new lemma's name hid which `card` is which.** Its statement is
   `#s + #t ≤ Fintype.card α + #(s ∩ t)`, so three of the four cardinalities are `Finset.card`
   and the name `card_add_card_le_card_add_card_inter` read as a relation among four of them.
   Renamed `Finset.card_add_card_le_fintypeCard_add_card_inter`: `fintypeCard` is Mathlib's atom
   for `Fintype.card` when another `card` occurs in the same name (`Set.fintypeCard_eq_ncard`),
   and the neighbour `Finset.card_le_univ` can write `univ` for the same quantity only because
   it names no other. The docstring says so. The book needed no change: it names the file and
   describes the lemma, never its name.
7. **`Matrix.IsSymm.mul_mul_transpose` against Mathlib's Hermitian analogue.** The review wanted
   the plain name `Matrix.isSymm_mul_mul_transpose`, after
   `Matrix.isHermitian_mul_mul_conjTranspose`. Not renamed, **documented instead**: the
   destination file's own closure lemmas are dot notation with the hypothesis first
   (`IsSymm.add`, `IsSymm.smul (h) (k)`, `IsSymm.map`, `IsSymm.submatrix`), and the module's
   converse `IsSymm.of_transpose_mul_mul`, which has no Hermitian analogue, reads the same way
   only under dot notation. The module docstring now records that Mathlib made the opposite
   choice for the Hermitian case, so the decision is visible to whoever upstreams it.

### Not applied, deliberately

* **`card_add_card_le_of_mul_ne_mul` to `ToMathlib/`** (raised again; the first review had
  already split it). What is general in it *is* in `ToMathlib/` since that review; what stays is
  the incidence step of paper Lemma 3.3, whose content is that `y ρ + t ω` has non-constant
  fibers at non-proportional parameters. The lemma's own docstring argues the case, which is
  what `CLAUDE.md` asks of a deviation.
* **Extracting the `arith` helper inside `stam`.** Since `x⁻¹ ^ 2 * x = x⁻¹`, its hypothesis is
  `S ^ 2 * z ≤ S` for `S = x⁻¹ + y⁻¹ > 0`, so the general content is the two-step
  `S ^ 2 * z ≤ S → 0 < S → 0 < z → S ≤ z⁻¹` — `le_of_mul_le_mul_left` and `le_div_iff₀`, too
  thin for `ToMathlib/` and not reusable as it stands: chapter 8's Theorem 1.5 is the *equality*
  case of the same optimisation, which is a different statement (an `iff`). If it is extracted,
  it should be extracted then, in the form both uses need.
* **Merging `hadd`/`hsub` in `sum_sq_rootMap_second_difference` into a parallelogram law.** The
  two terms `∑ (ρ + ω)ᵢ²` and `∑ (ρ - ω)ᵢ²` are not adjacent in the goal, so a parallelogram
  `have` cannot be `rw`n — it would have to be handed to `linear_combination` — and nothing else
  needs it: the variance analogue `variance_add_add_variance_sub` is proved straight from
  `Finset.expect`, not through the sum-of-squares identity. Two four-line `have`s and a `ring`
  is not worse than one `have` and a `linear_combination`.
* **The argument order of `fisherInfo_of_le_one` / `invFisher_of_le_one`** (`(hn : n ≤ 1)
  (α : Fin n → ℝ)`, data last, where the file's other lemmas take `{α}` implicit with the
  hypotheses last). The inconsistency is real, but both signatures are printed in the book
  (chapter 4 §2.1) and used in three places, and the change buys only uniformity. Recorded so
  that the next reader knows it was weighed.

### Build

`lake build` green at 3875 jobs, the sole warning the documented
`HeltonVinnikov/Hanselka.lean:95: declaration uses 'sorry'`; no linter warnings. `make` in
`papers/` green at 177 pages, `check-listings` (175 files), `check-glyphs` and `check-overflow`
all passing. `#print axioms` unchanged: `sum_sq_jacobian_eq_iff` is still the only declaration
of chapter 7 that reaches `sorryAx`.
