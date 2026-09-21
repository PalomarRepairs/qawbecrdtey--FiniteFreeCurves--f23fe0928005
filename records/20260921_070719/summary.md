# Session 2026-09-21 07:07:19 UTC — Chapter 15 (`Outlook/`): paper Section 8, Conjecture 8.1

## Prompt

> Finally! Now let's work on Chapter 15. Please take special care of the correctness of
> definitions and theorems along with code quality as the codebase is getting large.

(after `/clear`; the book's chapter 15 is paper Section 8 and the paper's three appendices. Its
only scheduled Lean milestone is `ms:conj81`, the statement of Conjecture 8.1 and the paper's
degree-three proof of it, eq. (102).)

## Method

The pattern of chapters 4–11 (`chapter-sessions-parallel-workers`): the paper's Section 8 read
in full, a numerical pre-check in Python, a written design spec before any Lean, then the code,
the book, the record, `CLAUDE.md`, and a `/code-review xhigh` pass. **No forks**: the milestone
is one new module sitting on top of four existing ones, so there is no disjoint work.

## Numerical pre-check (Python, before the spec)

`scratchpad/check102.py`, `check102b.py`. Everything the paper asserts checked out, and two
checks changed the design.

- **The third central moment adds** under `⊞[n]` for degrees 2–6 (|Δ| ≤ 6e-14), and the
  **fourth does not** (|Δ| between 5e-3 and 25). This is what made the new
  `sum_cube_sortedRoots_conv` worth stating in every degree rather than only in degree three.
- `∑ᵢ ρᵢ⁴ = ½(∑ᵢ ρᵢ²)²` for centered `ρ ∈ ℝ³`, exactly.
- The paper's two projected squared norms, `(A²+B²)/6 − T²/R` on the input side and
  `R²/6 − T²/R` on the output side, agree to 8 digits with the projections computed directly.
- `defect ≥ ½ · (4AB/R²) · dist²` on 400 random degree-three inputs; the worst ratio was 1.073,
  so the inequality is tight but not attained at random directions.
- The paper's sharp example `α = β = (-1,0,1)`, `u = v = (1,-2,1)`: `J w = (1,-2,1)`, squared
  speeds 12 and 6, variance factor 1, squared distance 12 — so `c₃ = 1/2` is attained.

## A correctness defect in the book's planned statement

The book planned the right-hand side with `Metric.infDist w (splitLocus α β : Set _)`. That is
**wrong**: the metric Mathlib puts on `(Fin n → ℝ) × (Fin n → ℝ)` is the *supremum* metric (sup
norm on each factor, max of the two), not the Euclidean one paper eq. (100) uses. The planned
statement was therefore a different — and strictly weaker — conjecture, for which `1/2` is not
the constant the paper computes. The project never uses Mathlib's metric on root vectors for
this reason (`centeredDist`, `Contraction/Transport.lean`, is written out by hand), and the
replacement follows that precedent: `sqDistSplitLocus` is the infimum over the split locus of
the explicit squared Euclidean distance, and `sqDistSplitLocus_eq` evaluates it on `𝒱`.

Found while writing the statement shapes, which is what the spec is for.

## What was written

### New

- `ToMathlib/Algebra/BigOperators/Fin.lean` — the two identities a vector of `Fin 3 → R` with
  vanishing coordinate sum satisfies because it lies in a plane:
  `Fin.two_mul_sum_sq_quadratic_of_sum_eq_zero` (the sum of the squares of `p ρ² + q ρ + r` in
  terms of the power sums; the case `q = r = 0` is Newton's `2∑ρ⁴ = (∑ρ²)²`) and
  `Fin.gram_eq_of_sum_eq_zero` (the Gram determinant of three such vectors vanishes). Both are
  polynomial identities, so both hold over any `CommRing`; both are `Fin.sum_univ_three`,
  eliminate the third coordinate, `ring`. The merge would cost
  `Mathlib/Algebra/BigOperators/Fin.lean` the import of `Mathlib/Tactic/Ring.lean`, which does
  not reach it (checked: `import Mathlib.Tactic.Ring` does not know `Fin.sum_univ_three`).
- `FiniteFreeCurves/Outlook/Stability.lean` — `sqDistSplitLocus`, `sqDistSplitLocus_eq`,
  `StabilityConjecture`, `stabilityConjecture_three` and the private arithmetic core
  `defect_ge_of_gram`.

### Extended

- `ToMathlib/Algebra/Order/BigOperators/Ring/Finset.lean`:
  `Finset.sum_mul_add_sum_mul_sq_le`, Cauchy–Schwarz for two families at once
  (`sum_mul_sq_le_sq_mul_sq` on `s.disjSum t`) — the shape a velocity `w = u ⊕ v` needs. Used
  three times.
- `FiniteFreeCurves/Polynomial/RootVector.lean`: `six_mul_coeff_rootPoly`, Vieta for the third
  coefficient in power sums. Induction on `n`, splitting off `α₀`; the step needs
  `two_mul_coeff_rootPoly` for the tail as well as the induction hypothesis, because
  `(X − C α₀)·P_{α'}` reads the *two* top coefficients of `P_{α'}`.
- `FiniteFreeCurves/Polynomial/Statistics.lean`: `expect_add_smul` — moving along a vector with
  vanishing coordinate sum does not move the mean.
- `FiniteFreeCurves/Convolution/Moments.lean`: `convWeight_one_two`, `coeff_conv_add_three` and
  `sum_cube_sortedRoots_conv` (the third central moment adds, in every degree, for centered
  inputs).
- `FiniteFreeCurves/Score/RootMap.lean`: `sum_cube_balance_rootMap`, `sum_jacobian`,
  `hasDerivAt_sum_pow_line`, `hasDerivAt_sum_pow_rootMap_line`,
  `sum_pow_mul_balance_jacobian` and its two instances `sum_mul_balance_jacobian` (paper
  eq. (48) differentiated) and `sum_sq_mul_balance_jacobian`.

## The degree-three proof, as written

Write `a = α°`, `b = β°`, `g = Ω(α,β)°`, `R = ‖a‖² + ‖b‖²`, `T = ∑a³ + ∑b³`, `W = ‖u‖² + ‖v‖²`,
`S = ⟨u,a⟩ + ⟨v,b⟩`, `P = ⟨u,a²⟩ + ⟨v,b²⟩`, `ζ = Jw`.

1. `∑g = 0`, `∑g² = R` (eq. (48)), `∑g³ = T` (new), `∑ζ = 0`, `⟨g,ζ⟩ = S`, `⟨g²,ζ⟩ = P` — the
   last three by differentiating the first three along `t ↦ (α+tu, β+tv)`.
2. `Q = 3Rg² − 3Tg − R²` has `⟨g,Q⟩ = 0` and `⟨Q,ζ⟩ = K := 3RP − 3TS`.
3. The Gram determinant of `ζ, g, Q` vanishes (they lie in a plane), so
   `R · Nq · ‖ζ‖² = R K² + Nq S²`, where `Nq = ‖Q‖²`.
4. `2Nq = 3R⁴ − 18RT²` and `2Ns = 3R²(A²+B²) − 18RT²` for the input-side
   `(Qa, Qb) = (3Ra² − 3Ta − RA, 3Rb² − 3Tb − RB)`, both from the one quadratic-sum identity.
5. `Nq > 0` because `Ω(α,β)` is simple: `Q = 0` would make the three distinct `gᵢ` roots of one
   quadratic. (Taking differences pairwise gives `R(gᵢ+gⱼ) = T` for each pair, hence `g₀ = g₂`.)
6. `⟨(a,b), (Qa,Qb)⟩ = 0`, so Cauchy–Schwarz applied to `(u − ca, v − cb)` at `c = S/R` gives
   `R K² ≤ ((A+B)W − S²) · Ns`.
7. Arithmetic: `Nq − Ns = 3R²AB` and `3R⁴ − 2Nq = 18RT² ≥ 0`, whence
   `2AB/R² · (W − S²/R) ≤ W − ‖ζ‖²`. Since `variance α = A/3`, the conjecture's factor
   `4 Var α Var β / (Var α + Var β)²` is `4AB/R²` and `c = 1/2` is what the chain produces.

**`#print axioms` reports no `sorryAx`** for `sqDistSplitLocus_eq`, `stabilityConjecture_three`
or any of the new supporting lemmas: the Helton–Vinnikov assumption is not used. Only the
*definition* `defect` comes from `Curve/Defect.lean`; Theorem 1.1 is not needed.

## Deviations from the book's plan, all mirrored in the book

1. `Metric.infDist` → `sqDistSplitLocus` (above).
2. The conjecture is stated with `∀ u v, (u, v) ∈ separatelyCentered n` rather than
   `∀ w ∈ separatelyCentered n` with `w.1`, `w.2`, matching `sum_sq_jacobian_eq_iff`.
3. Two supporting milestones grew: the third moment identity in `ms:conv-additivity` and the
   three differentiated moment identities in `ms:roots-smooth`.
4. Optimality of `c₃ = 1/2` was left out of the first pass and added on the follow-up prompt
   (below), which is where `sum_sq_jacobian_three` was extracted.

## Mathlib names: found, missing, or misremembered

- Found and used: `Finset.sum_mul_sq_le_sq_mul_sq` (Cauchy–Schwarz, squared version, in
  `Algebra/Order/BigOperators/Ring/Finset.lean`), `Finset.sum_disjSum`, `Fintype.sum_sumElim`,
  `ciInf_le_of_le`, `le_ciInf`, `Fintype.balance_add`, `Fintype.sum_balance`,
  `Fintype.expect_balance`, `HasDerivAt.congr_deriv`, `Finset.sum_fn`, `le_of_mul_le_mul_right`,
  `pow_eq_zero_iff`, `le_div_iff₀`, `div_le_iff₀`, `eq_neg_of_add_eq_zero_left`.
- `Fintype.expect_add_distrib` **does not exist** (the distributivity lemma is
  `Finset.expect_add_distrib`); the shortest route is `Fintype.expect_eq_sum_div_card` and the
  `Finset` sum lemmas.
- Mathlib has **no** Cauchy–Schwarz for a pair of families and no `Fin 3` Gram or Newton
  identity; all three are now in `ToMathlib/`.

## Pitfalls hit (new ones for `CLAUDE.md`)

- **`ω` is not a legal identifier** in a file that `open scoped ContDiff`s: it is the smoothness
  index. `∀ ρ ω : Fin n → ℝ` fails with `unexpected token 'ω'; expected ',' or binderPred`. The
  same family as the `π`/`λ` traps.
- **`𝔼` needs `open scoped BigOperators`** even when `Finset` is open.
- `HasDerivAt.sum`'s finset argument is named `u`, not `s`, and it returns a `Finset` sum of
  *functions*: `simpa [Finset.sum_fn]`.
- `simpa using hf.pow k` on a `HasDerivAt` goal rewrites `fun t ↦ f t ^ k` to `(fun t ↦ f t) ^ k`
  (`Pi.pow`) **and** picks the `NormedAlgebra.toNormedSpace` module path where the goal has
  `Semiring.toModule`, so the two do not unify. `HasDerivAt.congr_deriv` avoids it: the function
  then comes from the goal and only the derivative is massaged.
- **`set` is the wrong tool for a proof this size.** Fourteen `set`s of sums made `isDefEq`
  diverge (200000 heartbeats) at a `nlinarith`, because the lemma outputs contain the unfolded
  sums while the goal contains the let-bound names. The fix is the project's usual one made
  explicit: do every step that needs the definitional unfolding first, each as one
  explicitly-typed `have`, then `clear_value` all of them and do the algebra on opaque atoms.
  After `clear_value` the defining equations are still there, so `simp only [← hAdef, …]` folds
  a sum that a later lemma produces.
- `rw [← hadef]` under a `Subtype.mk` whose proof mentions the rewritten term is a
  "motive is not type correct"; `change` to the folded form works (the linter prefers `change`
  to `show` here anyway).
- `field_simp` closed three goals that a following `ring` then reported as "No goals to be
  solved" — worth a build before adding the `ring`.
- `⨅ z ∈ S, f z` would be wrong for a real infimum (`⨅ _ : False, a` is `sInf ∅ = 0`); the
  subtype form `⨅ z : ↥S, f z` is what the definition uses.

## Dead ends

- A first `hq0`/`hgq` were attempted at the sum level with `Finset.sum_add_distrib` and
  `← Finset.mul_sum`. It works, but each identity needs the summand rewritten pointwise first;
  introducing the three projected vectors **opaquely**
  (`obtain ⟨Q, hQ⟩ : ∃ Q, ∀ i, Q i = … := ⟨_, fun _ ↦ rfl⟩`) and reusing one `hsumqm` helper is
  half the length and is what the final proof does.
- `Fin.two_mul_sum_sq_quadratic_of_sum_eq_zero` cannot be applied to a `set`-defined `Q`,
  because `set` cannot fold a term that appears only under a binder. The opaque `obtain` with a
  pointwise equation can, through `simp only [hQ]`.

## Open `sorry`s

One, unchanged: `HeltonVinnikov.classGroup_exists_pow_eq` (Hanselka's Theorem 4.1). Nothing in
this session touches it, and nothing in this session depends on it.

## Verification

- `lake build`: 3926 jobs, no error, no linter warning, the one known `sorry`.
- `#print axioms` on all ten new public declarations: `propext, Classical.choice, Quot.sound`
  only.
- `make` in `papers/`: 198 pages, all four guards clean (`check-listings`, `check-glyphs`,
  `check-overflow`, `check-hbox`). One overfull `\hbox` was introduced and fixed by splitting a
  display, exactly the shape the guard is for.
- Pages 180, 181 and 186 rendered at 400 dpi and read. The em-dashes on page 180 looked dropped
  at 200 dpi and are present at 400 dpi and in the text layer — the documented 150/200-dpi trap.

## Book

- Chapter 15 §1.1 rewritten: the distance, the degree-three proof, what is not formalized, and
  `ms:conj81` with a `\statusdone` line.
- `ms:conv-additivity` (chapter 3): the third-moment identity added to the proposition, the
  prose and the listing.
- `ms:roots-smooth` (chapter 4): the three differentiated moment identities added.
- `ms:rootpoly`, `ms:statistics` (chapter 2): `six_mul_coeff_rootPoly`, `expect_add_smul`.
- `ms:tomathlib` (chapter 2): the new module and the extension described.
- Appendix A.1.1: rows for eq. (100) and eq. (102). Appendix A.1.3: `Outlook/Stability.lean` is
  done, `ToMathlib/Algebra/BigOperators/Fin.lean` added. Appendix A.2.1: the census is now
  eighty-four `ToMathlib/` modules, two hundred and fifty-three lemmas, fourteen definitions,
  and **the only milestone boxes of the whole book that are not done are the two postponed
  "easy cases" boxes**, `ms:walsh-easy` and `ms:fujie-easy`.

## What was deliberately not done

- Optimality of `c₃` (above).
- The paper's appendices A, B and C (chapter 15 §2). They are not scheduled, and nothing in the
  main library needs them. Appendix A.1's eigenvalue equation is within reach of chapter 4's
  tools; its orthogonality needs Gauss–Hermite quadrature, which Mathlib does not have.

## Code review (`/code-review xhigh`, whole uncommitted tree)

The reviewer read the tracked diff and all new modules (~5,700 lines), re-derived the paper
equations by hand, rebuilt, checked `#print axioms` against the book's unconditionality claims
and the `ToMathlib/` merge-cost import directions, and ran the book's guards. **It found no
correctness bug.** Eight consistency findings; seven acted on, one declined.

Acted on:

1. **`Tangent/Example.lean` never connected the two halves of paper Example 6.5.** Nothing said
   that the polynomials `conv_doubleCollision` convolves are `rootPoly (α + εu)` and
   `rootPoly (β + εv)`, so a transcription error in either would not have been caught, and the
   rescaling the module docstring claimed to exhibit was stated nowhere. Fixed by three new
   theorems: `rootPoly_doubleCollision_left`, `rootPoly_doubleCollision_right` and
   `eval_conv_doubleCollision` (`ε⁻²h_ε(εz) = -2(z² − 7/3) + ε(z³ − 5z)`, stated at the level of
   evaluations because it is not a polynomial identity in `ε`). This is a chapter-10 file; the
   book's `ms:ex65` box was updated in the same pass.
2. **Appendix A.1.3 rows stale for five existing files this work extended** — `Moments.lean`,
   `Score/RootMap.lean`, `Polynomial/Statistics.lean` (this session) and `Derivative.lean`,
   `Polynomial/RealRooted.lean` (earlier sessions). All five rewritten.
3. **`ToMathlib/Algebra/BigOperators/Fin.lean`'s path.** Neither statement is *about* big
   operators, and the merge costs `Mathlib/Tactic/Ring.lean` in a low file. Kept the path and
   said why in the module docstring: Mathlib has no Gram matrix to state the second lemma
   through (`Matrix.det_fin_three` would only move the expansion to the use sites), and **no
   Mathlib file has both `Fin.sum_univ_three` and `ring` in scope**, so every destination pays
   the tactic import — this one is at least where the lemma the proofs use lives.
4. **`Convolution/Moments.lean`'s header contradicted its first sentence** after the edit, and
   overstated the third moment (which adds only for centered inputs). Both fixed.
5. **`Tangent/Simplicity.lean` reached `rootMultiplicity_conv_add` only transitively**, through
   an import of `Convolution/Multiplicity.lean` that no proof in `Tangent/Convolution.lean`
   needs. The import moved to the file that uses it.
6. **`index_blockReversal` and `blockReversal_blockReversal`** (`Geometry/Covering.lean`) were
   unused verbatim restatements of the `blockRevFun` lemmas, cited by nothing and by no book
   box. Deleted.
7. **`Geometry/EntropyCriterion.lean`**: the alias `hn2 : 2 ≤ n := hn` (two names for one
   hypothesis, used inconsistently) and a `by exact` around a one-term proof. Both removed.

**Declined, on the record:** the five-fold `![…] 2 = … := rfl` workaround in
`Contraction/Mixing.lean`. Only two of the five are actual duplicates, and hoisting them would
mean naming the vector literals, which that file — like `Curve/Defect.lean` and
`Tangent/Example.lean` for their examples — deliberately writes inline; two private lemmas about
an unnamed literal are not clearer than the two `rfl`s.

After the fixes: `lake build` clean (3926 jobs, one known `sorry`), `make` in `papers/` clean
with all four guards, `#print axioms` unchanged.

## Follow-up prompt

> Yes, please formalize the optimality of $c_3=1/2$.

### What it needed

The paper's example is `α = β = (-1,0,1)`, `u = v = (1,-2,1)`, where `Jw = (1,-2,1)`. Producing
that `Jw` means knowing `‖Jw‖²`, and the first pass had that only *inside* the proof of
`stabilityConjecture_three`. So the session extracted it, which turned out to improve the module
rather than merely enable the example.

### New and changed

- `ToMathlib/Algebra/BigOperators/Fin.lean`: a third identity,
  `Fin.cube_sub_six_sq_of_sum_eq_zero` —
  `(∑ρᵢ²)³ - 6(∑ρᵢ³)² = 2((ρ₀-ρ₁)(ρ₀-ρ₂)(ρ₁-ρ₂))²` for `∑ρ = 0`. That is the discriminant of
  the depressed cubic with roots `ρ` (Newton: `e₂ = -p₂/2`, `e₃ = p₃/3`, so
  `-4e₂³ - 27e₃² = (p₂³ - 6p₃²)/2`), again a `ring` identity over any commutative ring.
- `FiniteFreeCurves/Outlook/Stability.lean`, restructured:
  - `six_mul_sq_lt_cube_three` — `6T² < R³`, the positivity of the denominator of eq. (102). It
    now goes through the discriminant identity plus injectivity of the output root vector,
    replacing the first pass's fifteen-line "three distinct roots of one quadratic" argument.
  - `sum_sq_jacobian_three` — the closed formula
    `R(R³ - 6T²)‖Jw‖² = 6(RP - TS)² + S²(R³ - 6T²)`, with `R, T, S, P` as named parameters
    pinned by hypotheses. This is the whole geometric half of eq. (102): the Gram relation, the
    two pairings of `Jw`, and `‖Q‖²`.
  - `IsStabilityConstant n c` split out of `StabilityConjecture n`, which is now
    `∃ c, 0 < c ∧ IsStabilityConstant n c`.
  - `isStabilityConstant_three`, `stabilityConjecture_three` (now one line),
    `le_half_of_isStabilityConstant_three` and `isGreatest_isStabilityConstant_three`.
  - the arithmetic core became `defect_ge_of_sum_sq_jacobian`, with seven hypotheses instead of
    nine and no `Nq`/`Ns` in its statement: writing `M = R³ - 6T²` and `Ms = R(A²+B²) - 6T²`, it
    turns on `M - Ms = 2ABR` and `M ≤ R³`.

The extraction did **not** duplicate the atom preamble, as the first pass had feared: the moment
facts (`hg0`, `hgR`, `hgT`, `hj0`, `hjS`, `hjP`) moved wholly into `sum_sq_jacobian_three`, and
what stays in `isStabilityConstant_three` is only the input side. The module grew from 421 to
541 lines while gaining one definition and four public theorems and losing the ad-hoc
quadratic-root argument.

### Numerical check of the closed formula

`scratchpad/check_closed.py`, run after the Lean: on 200 random degree-three inputs and
separately centered velocities the identity `R(R³ - 6T²)‖Jw‖² = 6(RP - TS)² + S²(R³ - 6T²)`
holds to a worst relative error of `1.1e-7` (the limit of the finite-difference Jacobian), and
at the paper's example the two sides are `256‖Jw‖²` and `1536` exactly.

### The example, in numbers

`R = 4`, `T = 0`, `S = 0`, `P = 4`; the closed formula reads `4·64·‖Jw‖² = 6·16²`, so
`‖Jw‖² = 6` against `‖w‖² = 12`. `w ⊥ α°⊕β°`, so the squared distance to the split locus is
`12`; both variances are `2/3`, so the factor is `1`; the inequality reads `12c ≤ 6`.

### Pitfalls

- `linear_combination` with coefficients containing `R⁻¹` fails: its `ring1` cannot use
  `R ≠ 0`, and the residual is a sum of terms `X - X·R·R⁻¹`. Multiply the goal through instead —
  `refine mul_left_cancel₀ (a := 3 * R) (by positivity) ?_` — and give integer coefficients.
- `nlinarith` on the final Cauchy–Schwarz step (degree 6 in ten atoms) hit the 200000-heartbeat
  limit. Replacing it with the explicit cancellation
  `le_of_sub_nonneg (le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < 3 * (A+B)))` followed by
  `rw [mul_zero, key]` and `linarith` is instant.
- `pow_pos_iff` is not the `0 < a ^ 2` lemma; it is `sq_pos_of_ne_zero`
  (`alias ⟨_, sq_pos_of_ne_zero⟩ := sq_pos_iff`).
- The `![…] 2` trap of `CLAUDE.md` again: `norm_num` evaluates indices `0` and `1` of a vector
  literal but not `2`, so every numeric goal in the example carries
  `have hα2 : (![(-1 : ℝ), 0, 1]) 2 = 1 := rfl` in its `norm_num` set.

### The dependency graph

Figure 1.1 (chapter 1 §1.3) deliberately gains no node for `ms:conj81`, and the prose now says
why: the milestone sits below the split node, but it borrows only the *definition* `defect` from
chapter 6, so an arrow from the defect node would read as though the degree-three case rested on
the Helton--Vinnikov assumption — which `#print axioms` says it does not — while an arrow
stopping at the split node would hide the `defect` it is stated with.

### Verification

`lake build` clean (3926 jobs, one known `sorry`); `#print axioms` on all six new declarations
reports only `propext, Classical.choice, Quot.sound`; `make` in `papers/` clean with all four
guards; the changed pages rendered at 400 dpi. Book updated: chapter 15 §1.1 (the proof
paragraph now names the closed formula and the discriminant, and "what is not formalized"
became "the constant is optimal"), Appendix A.1.1's eq. (102) row, A.1.3's two rows, the
`ToMathlib/` census (eighty-four modules, two hundred and fifty-four lemmas) and the chapter-2
narrative.

### Code review of the follow-up (`/code-review xhigh`, the new module and its support)

The reviewer rebuilt, re-derived every step of eq. (102) by hand, checked `#print axioms`
against the module docstring's unconditionality claim, and confirmed `IsStabilityConstant`
matches the paper's hypotheses. **No correctness defect.** Eleven findings, ten acted on, one
declined.

Acted on:

1. **`sqDistSplitLocus_eq`'s docstring cited `splitLocus_inf_separatelyCentered`, which is not
   in scope** — `Curve/SingularDirection.lean` is not imported (verified: the import chain
   `Split → Rigidity → Collision → Form → TernaryForm` never reaches it). The docstring now
   says the reduction is *re-proved* here, and why: importing that file would drag Corollary
   1.3, the one conditional statement of chapter 7, under an otherwise unconditional module.
2. **The "Mathlib has only the sup metric" framing was misleading.** Mathlib *does* have the
   Euclidean structure (`EuclideanSpace ℝ (Fin n)`, `WithLp 2 (· × ·)`); what is true is that
   the project's root vectors are bare `Fin n → ℝ` by design and the *bare* product carries the
   sup metric. Corrected in the docstring, in the book and above.
3. **`hsumqm`, `hsq`, `hlin` were byte-identical in the two degree-three theorems** — extracted
   as four private lemmas `sum_quadratic_three`, `sum_quadratic_mul`, `sum_sq_mul_self`,
   `sum_mul_self`.
4. **The centered-output setup was repeated verbatim** in `six_mul_sq_lt_cube_three` and
   `sum_sq_jacobian_three` — extracted as the private `exists_balance_rootMap`, which hands back
   `g` *opaquely* with its three moments and its injectivity. That also removed a `set`/
   `clear_value` pair from the second proof.
5. **`ToMathlib/Algebra/BigOperators/Fin.lean`'s docstring still said "the two lemmas below"**
   after the third was added.
6. **Appendix A.1.2's milestone-order table still had `outlook … optional`** although the box,
   Appendix A.1.1 and A.1.3 all said done. The row now reads "Walsh, Fujie (ii); *not*
   Helton–Vinnikov; done".
7. **Figure 1.1 has no node for `ms:conj81`** — already addressed before the review landed, and
   strengthened afterwards: the paragraph now names the two milestones it really rests on
   (`ms:conv-additivity`, `ms:roots-smooth`) as well as saying why no arrow from the defect node
   is drawn.
8. `open Polynomial` was unused (verified by the reviewer by deleting it and rebuilding).
9. The module docstring pointed at `defect_ge_of_sum_sq_jacobian` without saying it is `private`.
10. Two `norm_num` calls in the optimality proof were handed the `rfl` index lemma of a vector
    their goal does not mention, and one section marker had lost its blank line.

**Declined, on the record:** binding the two vector literals of the optimality example with
`set` instead of inlining them ~25 times. The example files of this project — `Curve/Defect.lean`
for paper Example 3.1, `Contraction/Mixing.lean` for 5.4, `Tangent/Example.lean` for 6.5 — all
write their literals inline, and a `set` here would also hide them from the `norm_num` calls
that have to *compute* with them. This is the same decision as the declined finding of the first
pass, for the same reason.

After the fixes: `lake build` clean (3926 jobs, one known `sorry`), `#print axioms` unchanged on
all six declarations, `make` clean with all four guards. `Outlook/Stability.lean` is 555 lines.
