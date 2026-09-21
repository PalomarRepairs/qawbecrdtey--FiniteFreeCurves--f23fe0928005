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

---

## Second follow-up prompt

> Now let's work on Appendix A's coupling spectrum. Please take special care of the correctness
> of definitions and theorems along with code quality as the codebase is getting large.

The paper's Appendix A, Theorem A.1: for `τ, σ > 0` the partial Jacobian
`E_{n;τ,σ} = D₁Ω(h⁽τ⁾, h⁽σ⁾)` (eq. (103)) has the `n` vectors
`v⁽ᵐ'τ⁾ᵢ = -H_{n,τ}⁽ᵐ⁾(h⁽τ⁾ᵢ)/H_{n,τ}'(h⁽τ⁾ᵢ)` (eq. (104)) as an orthogonal eigenbasis, with
eigenvalues `(τ/(τ+σ))^{(m-1)/2}` (eq. (105)); consequently `E` is symmetric positive definite,
its operator norm on `1⊥` is `√(τ/(τ+σ))`, and `spec(E_n) = {1, 2^{-1/2}, …, 2^{-(n-1)/2}}`
(eqs. (106)–(107)), proving a conjecture of [Has26].

The book had this down as *partly* out of reach: "the eigenvalue equation is well within reach
of the tools of ch. 4; orthogonality needs the quadrature formula, which Mathlib does not have."
That was right about Mathlib and wrong about the conclusion — see the second milestone below.

### Milestone 1 — `FiniteFreeCurves/Score/Quadrature.lean` (new, 446 lines)

Gauss–Hermite quadrature, built **algebraically**: no measure, no integral, no Gaussian density.

The substitute for the Gaussian integral is the moment functional
`gaussExpect τ p = (heatOp p.natDegree (-τ) p).eval 0`, i.e. `(exp((τ/2)∂²)p)(0)` — the *inverse*
heat operator of `Score/Hermite.lean`, read at the origin. Taking the truncation index to be
`p.natDegree` makes the definition self-contained, and `gaussExpect_eq_eval_heatOp` (any larger
index gives the same value, from `heatOp_eq_of_le` by a two-case split on `N ≤ p.natDegree`) is
what makes it additive with **no degree hypothesis**.

Three properties carry the file, one line each from operator identities already present:

1. `gaussExpect_heatPoly`: `𝓛(H_{k,τ}) = δ_{k,0}`, from `heatOp_heatOp` (`-τ + τ = 0`) and
   `heatPoly_zero_right`.
2. `gaussExpect_X_mul`: `𝓛(Xp) = τ 𝓛(p')`, from `heatOp_X_mul` evaluated at `0`, where the term
   `X · heatOp p` dies, plus `derivative_heatOp`.
3. `gaussExpect_heatPoly_mul_heatPoly`: `𝓛(H_{a,τ}H_{b,τ}) = δ_{a,b} a! τᵃ`. Induction on `a`
   with `b` universally quantified: `H_{a+1,τ} = XH_{a,τ} - τH'_{a,τ}` (no three-term
   recurrence, so **no `a = 0` case split**), then (2) and `derivative_mul` collapse it to
   `τ 𝓛(H_{a,τ} H'_{b,τ})`, and `derivative_heatPoly` finishes with a case split on `b`.

Then `exists_sum_heatPoly` (every `p` with `∀ m ≥ d, p.coeff m = 0` is a combination of
`H_{0,τ}…H_{d-1,τ}`; induction on `d`, subtracting `p.coeff d • heatPoly d τ`, with the
hypothesis phrased on coefficients rather than on `degree` so that the base case is
`Polynomial.ext`), hence `gaussExpect_mul_heatPoly`: `𝓛(qH_{n,τ}) = 0` for `deg q < n`.

`cdKernel n τ y = ∑_{k ≤ n} (n!τⁿ)/(k!τᵏ) · H_{k,τ}(y) • H_{k,τ}` is Christoffel–Darboux cleared
of denominators; `cdKernel_succ` is the scalar identity `(n+1)!τⁿ⁺¹ = (n+1)τ · n!τⁿ`, and
`christoffelDarboux` is an induction whose step is the three-term recursion. At a root `y` of
`H_{n+1,τ}` the right-hand side becomes `H_{n,τ}(y) • ((X - C y) * G)`; cancelling `X - C y`
(`mul_left_cancel₀`, `K[X]` a domain) identifies `G` with the kernel, and `𝓛` reads off the
`H_{0,τ}` coefficient — `gaussExpect_cofactor`, `𝓛(G)·H_{n,τ}(y) = n!τⁿ`.

Over `ℝ` with `τ > 0` that gives `gaussExpect_rootPoly_succAbove`,
`𝓛(H_{n+1,τ}/(X - hᵢ)) = (n+1)!τⁿ/H'(hᵢ)`, hence the weight
`gaussWeight n τ i = n!τⁿ⁻¹/H'(hᵢ)²` (positive). Exactness on `deg p < 2n`
(`gaussExpect_eq_sum_gaussWeight`) is division by `H_{n,τ}` plus interpolation of the remainder,
where interpolation is done by hand — the difference has degree `< n` and vanishes at `n`
distinct points, which is `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`, and the
Lagrange basis is `rootPoly (h ∘ i.succAbove)` from `Polynomial/RootVector.lean`. Mathlib's
`Lagrange.interpolate` is never needed. The consumer's form is
`sum_eval_heatPoly_mul_div_sq`, paper eq. (112).

### Milestone 2 — `FiniteFreeCurves/Outlook/Coupling.lean` (new, 632 lines)

**The eigenvalue equation splits into two halves that are independent of each other**, and the
first carries no eigenvalue at all. This is the session's one real idea.

*Geometric half* (`hermiteCoupling_hermiteMode`, paper eq. (110)):
`E_{n;τ,σ} v⁽ᵐ'τ⁾ = v⁽ᵐ'τ⁺σ⁾`, with no scalar and no hypothesis on `m`. Perturb `H_{n,τ}` to
`H_{n,τ} + t ∂ᵐH_{n,τ}`. For `m ≥ 1` the perturbation has degree `< n`, so the family is monic
of degree `n` for **every** `t` (`natDegree_heatPoly_add_smul`) and `Polynomial/SmoothRoots.lean`
applies with no restriction on `t`; its derivative at `t = 0` is exactly `v⁽ᵐ'τ⁾`. Convolving
with `H_{n,σ}` is the heat operator (`conv_heatPoly`, eq. (109)), which is linear and commutes
with `∂ᵐ`, so the convolved family is the *same* family at parameter `τ + σ`
(`conv_heatPoly_add_smul`). Both ends of the chain rule are therefore implicit differentiation
of one and the same family, and `HasDerivAt.unique` closes it. `m = 0` is separate and trivial
(`hermiteMode_zero`).

*Scalar half* (`pow_smul_hermiteMode`, paper eq. (111)): `c^{m-1} • v⁽ᵐ'c²τ⁾ = v⁽ᵐ'τ⁾`. This
needed the Appell iterate, added to `Score/Hermite.lean`:
`iterate_derivative_heatPoly : ∂ᵐH_{n,τ} = (n.descFactorial m : K) • H_{n-m,τ}`, unconditional
because `Nat.descFactorial` vanishes for `m > n` (and `derivative_heatPoly'`, its `m = 1` case in
the uniform form `H' = n H_{n-1}`, valid at `n = 0`). With it both modes become ratios of heat
polynomials, `scaleRoots_heatPoly` gives `H_{a,c²τ}(cx) = cᵃH_{a,τ}(x)` (`eval_heatPoly_mul`,
through `Polynomial.scaleRoots_eval_mul`), `sortedRoots_heatPoly_eq_smul` scales the roots, and
the exponents are `(m-1)+(n-m) = n-1`.

Composing the two with `c = √((τ+σ)/τ)` is `hermiteCoupling_hermiteMode_eq_smul`, eq. (105),
with the eigenvalue written `√(τ/(τ+σ)) ^ (m-1)` so that no `Real.rpow` appears;
`hermiteCoupling_self_hermiteMode` is eq. (107).

Orthogonality (`sum_hermiteMode_mul_hermiteMode`, eq. (112)) is the Appell property plus
Milestone 1: `⟨v⁽ᵐ⁾, v⁽ˡ⁾⟩ = (n)ₘ(n)ₗ ∑ᵢ H_{n-m}(hᵢ)H_{n-l}(hᵢ)/H'(hᵢ)²`, and the sum is
quadrature applied to a product of two heat polynomials of degree `< n`. The diagonal is
`τᵐ⁻¹‖v⁽ᵐ'τ⁾‖² = (n)ₘ`, using `Nat.factorial_mul_descFactorial`. Indexed by `Fin n`
(`hermiteModes`), orthogonality plus nonvanishing gives `linearIndependent_hermiteModes` (pair a
vanishing combination with one mode) and `hermiteModeBasis`; expanding in that basis gives
`sum_hermiteCoupling_mul` (symmetry), `sum_hermiteCoupling_mul_self_pos` (positive
definiteness), `exists_ne_zero_hermiteCoupling_eq_smul_iff` (eq. (106)) and
`sum_sq_hermiteCoupling_le` (the paper's operator norm on `1⊥`, written out as sums of squares
because `Fin n → ℝ` carries the sup norm). The first mode is `-1` (`hermiteMode_one`), which is
what makes `1⊥` the span of the rest.

### Correctness checks (the prompt asked for these)

Independent of Lean, in Python:

- `heatPoly 4 1 = x⁴ - 6x² + 3` with roots `(-b,-a,a,b)`, `a = √(3-√6)`, `b = √(3+√6)`, matching
  paper Example A.2;
- the four modes computed from the Lean *definition* reproduce the paper's
  `v⁽¹⁾ = -(1,1,1,1)`, `v⁽²⁾ = -h`, `v⁽³⁾ = √6(-1,1,1,-1)`, `v⁽⁴⁾ = √6(1/b,-1/a,1/a,-1/b)` to
  eight digits;
- `⟨v⁽ᵐ⁾, v⁽ˡ⁾⟩ = δ (n)ₘ`, i.e. `4, 12, 24, 24` on the diagonal and `0` off it;
- a finite difference of `Ω` itself (root map via the differential symbol) gives
  `E v⁽ᵐ'τ⁾ / v⁽ᵐ'τ⁾` constant and equal to `(τ/(τ+σ))^{(m-1)/2}` for `(τ,σ) = (1,1), (1,3),
  (2,½)`, and `‖E v⁽ᵐ'τ⁾ - v⁽ᵐ'τ⁺σ⁾‖ < 5·10⁻⁹`, confirming eq. (110) as well.

### Mathlib: found, missing

Found: `Polynomial.scaleRoots_eval_mul`, `Polynomial.natDegree_divByMonic`,
`Polynomial.modByMonic_add_div` (no `Monic` hypothesis), `Polynomial.natDegree_modByMonic_lt`,
`Polynomial.natDegree_sum_le_of_forall_le`, `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`,
`Fin.exists_succAbove_eq`, `Nat.factorial_mul_descFactorial`, `Nat.descFactorial_succ`,
`Nat.descFactorial_eq_zero_iff_lt`, `Finset.sum_sub_distrib`, `pow_le_pow_of_le_one`,
`Fintype.linearIndependent_iff`, `basisOfLinearIndependentOfCardEqFinrank'` (the unprimed one
needs `[Nonempty ι]` and fails at `n = 0`; the primed one needs only `[FiniteDimensional K V]`),
`sq_pos_of_ne_zero`, `Finset.sum_pos'`.

Missing, and therefore built here: **any Gauss quadrature at all**, orthogonal polynomials of any
kind, and the orthogonality of `Polynomial.hermite` — Mathlib's two Hermite files
(`RingTheory/Polynomial/Hermite/{Basic,Gaussian}.lean`) contain no inner product and no integral
against the Gaussian. Nothing new went into `ToMathlib/`: every statement of
`Score/Quadrature.lean` mentions `heatPoly`, which is this project's vocabulary, so by the rule
of `CLAUDE.md` it belongs in the main library.

### Pitfalls hit

- **`n !` is scoped notation in `namespace Nat`.** `(a ! : K)` in a file that does not `open Nat`
  fails with `unexpected token ':'; expected no space before or term`, which does not mention the
  notation. The project spells it `a.factorial`, and that is what this file does.
- `Polynomial.coeff_eq_zero_of_natDegree_lt` matched `p.coeff d` (the *scalar* in
  `p.coeff d • q.coeff m`) instead of `q.coeff m`; pin `(p := …) (n := …)`.
- The documented `rw [← h]` motive hazard, twice more: `rw [← rootPoly_sortedRoots_heatPoly _]`
  and `conv_lhs => rw [heatPoly_eq_X_sub_C_mul …]` both rewrite the `heatPoly n τ` *inside*
  `sortedRoots n (heatPoly n τ)`. Cure both times: state the fact forward, as
  `congrArg (eval _) hfac` or `have hne := lemma …; rwa [hP] at hne`.
- The documented `?_`-absorbed-in-`obtain` trap, once: `obtain ⟨c, hc⟩ := ih (p := …) fun m hm ↦ ?_`
  silently produced one goal, and the second bullet reported "No goals to be solved". Cure: state
  the hypothesis as a `have` first.
- `field_simp` closing a goal so that a following `ring` errors — three times.
- The fourth silent failure mode of the book struck again: `\lean{gaussWeight}` inside a `\[…\]`
  display broke math mode, with the first error 30 lines before the misleading ones.
- `hermiteMode_one` was first documented as "paper eq. (115)", which is Example A.2's display of
  the degree-four modes; the general statement `v⁽¹'τ⁾ = -1` is the last step of the proof of
  Theorem A.1. Corrected in the Lean docstring and the book listing.

### Deliberately not done

- Paper eq. (113)–(114), `E_{n;τ,σ} = exp(-Aₙ log((τ+σ)/τ))` with `Aₙ` the classical
  inverse-square-gap matrix. It needs uniqueness for a *matrix* ODE and `Matrix.exp`, neither of
  which the project uses anywhere else, and it yields nothing the eigenbasis does not already
  give. Said so in the module docstring and in the book.
- Example A.2 in Lean: it would need `±√(3±√6)` written down, the kind of computation the
  closed formula of `Outlook/Stability.lean` was designed to avoid. The numerical check above
  plays its role.
- Appendices B and C stay unscheduled; the book's Appendix B paragraph now points at
  `sum_sq_hermiteCoupling_le` as the one-step rate Theorem B.2 perturbs.

### Verification

- `lake build`: clean, 3928 jobs, the only warning the known `HeltonVinnikov/Hanselka.lean:95`
  `sorry`. (`lake env lean` does not apply `lakefile.toml`'s linter options, so both new modules
  were checked with `lake build`.)
- `#print axioms` on all eighteen headline declarations of the two new modules (and on
  `iterate_derivative_heatPoly`): `[propext, Classical.choice, Quot.sound]` — no `sorryAx`.
- No line over 100 characters; no linter warning.
- `make` in `papers/`: clean, 205 pages, all four guards (`check-listings`, `check-glyphs`,
  `check-overflow`, `check-hbox`) passing.
- Pages 63–66 (chapter 4 §3.4) and 186–189 (chapter 15 §2) rendered at 400 dpi and read.

### Book

- **New** `chapter-4/section-3/subsection-4.tex`, §4.3.4 "Gauss--Hermite quadrature", with
  Milestone `ms:hermite-quadrature`; wired into `chapter-4/section-3.tex`.
- **Rewritten** `chapter-15/section-2/subsection-1.tex`, §15.2.1 "Appendix A", with Milestone
  `ms:appA-spectrum`, and the "what is not formalized" paragraph.
- `chapter-15/section-2.tex` (Appendix A is now formalized), `chapter-15/section-2/subsection-2.tex`
  (Appendix B's one-step rate is available).
- `chapter-4/section-3/subsection-2.tex`: `ms:heatop`'s status line gains
  `iterate_derivative_heatPoly` and `derivative_heatPoly'`.
- `chapter-4/section-3/subsection-3.tex`: a stray `.` before `; session` in `ms:heatpoly-props`'s
  status line, found while reading the rendered page (pre-existing).
- `chapter-1/section-3/subsection-1.tex`: the "deliberately absent" paragraph now covers three
  milestones and says why the quadrature/Theorem A.1 chain is not drawn in Figure 1.1.
- `chapter-A/section-1/subsection-1.tex` (six new rows for eqs. (103)–(114) and Example A.2),
  `subsection-2.tex` (stages 2 and 8), `subsection-3.tex` (two new file rows),
  `chapter-A/section-2/subsection-1.tex` (seven `Score/` modules, two `Outlook/` modules).

### Code-quality pass (generalize and move, don't restate)

Written first where they were needed, then moved to the lowest layer that has them, which also
removed duplication that predated this session:

- `eval_rootPoly_self : (rootPoly α).eval (α i) = 0` → `Polynomial/RootVector.lean`, over any
  `CommRing`. **Four files had been proving it inline** (`Score/HermiteRoots.lean`,
  `Equality/Hermite.lean` twice, and the new `Outlook/Coupling.lean`); all now use it.
- `eval_heatPoly_mul : H_{n,c²τ}(c x) = cⁿ H_{n,τ}(x)` → `Score/Hermite.lean`, over any field of
  characteristic zero, next to the `scaleRoots_heatPoly` it is the evaluation form of.
- `sortedRoots_heatPoly_sq_mul`, `eval_heatPoly_sortedRoots`,
  `injective_sortedRoots_heatPoly`, `eval_derivative_heatPoly_ne_zero` → `Score/HermiteRoots.lean`.
  The injectivity was being rebuilt from `strictMono_sortedRoots_iff` in **three** places, one of
  them `Equality/Hermite.lean`'s `injective_sortedRoots_heatPoly_one`, which is now a one-liner
  from the general form.
- Inside `Outlook/Coupling.lean`, `sum_mul_hermiteModes_eq` moved next to the pairing lemma it
  belongs with.

The book's milestone status lines follow the code: `ms:rootpoly` gains `eval_rootPoly_self`,
`ms:heatop` gains `eval_heatPoly_mul`, `ms:heatpoly-props` gains the four `HermiteRoots` lemmas,
and `ms:hermite-quadrature` and `ms:appA-spectrum` lost the names that moved out of them. A
script checked that every signature displayed in the two new milestone boxes matches the Lean
source character for character.

### Files touched

New: `FiniteFreeCurves/Score/Quadrature.lean`, `FiniteFreeCurves/Outlook/Coupling.lean`,
`papers/chapter-4/section-3/subsection-4.tex`.
Changed in the main library: `Score/Hermite.lean` (the two Appell lemmas and
`eval_heatPoly_mul`), `Score/HermiteRoots.lean` (four moved lemmas, one inline proof replaced),
`Polynomial/RootVector.lean` (`eval_rootPoly_self`), `Equality/Hermite.lean` (three inline
proofs replaced), `FiniteFreeCurves.lean` (two imports).
Changed elsewhere: `CLAUDE.md` and eleven book files.
No `ToMathlib/` module was added or changed; its census (84 modules, 254 lemmas) is unchanged,
as is the count of 33 `ToMathlib` modules that `FiniteFreeCurves/` imports.

## Third follow-up prompt

> Now let's work on Appendix B. Please take special care of the correctness of definitions and
> theorems along with code quality as the codebase is getting large.

Paper Appendix B, *Local convergence in root distance*: Proposition B.1, Theorem B.2 and
Corollary B.3, together with equations (116)–(126). All of it is formalized and unconditional.
Equations (118)–(119), the cumulant description, are deliberately not (see below).

### What Appendix B says

On `M_n = {r : r₁ < ⋯ < rₙ, ⟨r,1⟩ = 0, ‖r‖₂² = n(n-1)}` (eq. (116)) the *normalized
self-convolution* `T_n(r) = roots↑(2^{-1/2} * (P_r ⊞ₙ P_r))` (eq. (117)) fixes the Hermite vector
`h = h⁽¹⁾`, has derivative `√2 Eₙ` there (Prop. B.1), and contracts the Euclidean distance to `h`
by `2^{-1/2} + ε` on a small enough ball (Thm B.2), with the exact dyadic rate
`exp(Bₙe₀) 2^{-k/2} e₀` after `k` steps (Cor. B.3).

### Milestones

| Milestone | Content |
|---|---|
| `ms:appB-manifold` | eq. (116)–(117): `IsNormalizedRoots`, `selfConvMap`, forward invariance, the fixed point |
| `ms:appB-linear` | Prop. B.1, eq. (120)–(121): `selfConvDeriv = √2 Eₙ`, the eigenvalues, the operator norm on `T_h M_n` |
| `ms:appB-contraction` | eq. (122)–(126): Thm B.2 and Cor. B.3 |

### The three routes worth recording

**Proposition B.1 is one chain rule and then all of Appendix A.** `T_n(r) = 2^{-1/2} Ω(r,r)`, so
the only new input is that the two identical arguments contribute the same partial derivative.
That is `jacobian_swap` on the diagonal, extracted as `jacobian_diag : J(u,u) = 2 • J(u,0)` and
put in `Score/RootMap.lean` next to the other symmetries of `J`, where it is a statement about
`Ω` and not about Appendix B. Everything else — eq. (121), the radial multiplier `1`, the
operator norm on the tangent space — is read off the eigenbasis of Theorem A.1.

**The tangent space needed Appendix A sharpened, not extended.** `sum_sq_hermiteCoupling_le` had
been stated for `u ⊥ 1` only. The general statement is `sum_sq_hermiteCoupling_le_pow`: if `u` is
orthogonal to the first `j` modes then `‖Eu‖² ≤ (τ/(τ+σ))ʲ‖u‖²`, because `u` is then a
combination of the modes `m > j` and their eigenvalues are at most `√(τ/(τ+σ))ʲ`. The old
statement is `j = 1` and `T_h M_n` is `j = 2`. Nothing in the proof changed but the index.

**Theorem B.2 and Corollary B.3 are one inequality.** Both come from eq. (125),
`‖T_n(r) - h‖₂ ≤ 2^{-1/2}‖r-h‖₂ + K‖r-h‖₂²`, whose two halves are

* the quadratic Taylor remainder (below), and
* the *constraint*: on `M_n`, `‖r‖₂² = ‖h‖₂²` gives `2⟨h,d⟩ + ‖d‖₂² = 0` for `d = r - h`, so the
  radial part of `d` is `ah` with `a = -‖d‖₂²/(2‖h‖₂²)` — the one direction on which `DT_n(h)`
  has multiplier `1` is entered only *quadratically*. That is the whole reason a fixed point with
  an eigenvalue `1` is still attracting on `M_n`.

The iteration is shared (`iterate_selfConvMap_of_forall`, which takes the one-step estimate as a
hypothesis): at rate `ρ = 2^{-1/2} + min(ε, (1-2^{-1/2})/2)` it gives forward invariance and
eq. (122)–(123), and at `ρ = (1+2^{-1/2})/2` it gives the geometric bound on `∑ⱼ eⱼ` that
Corollary B.3 needs, the rest of which is `1 + x ≤ exp x` in an induction on
`e_k ≤ qᵏe₀ exp((K/q)∑_{j<k} eⱼ)`.

### Correctness checks, independent of Lean

`scratchpad/checkB.py` recomputes the appendix numerically for `3 ≤ n ≤ 6` from the *Lean*
definitions (the convolution by the same coefficient formula as `FiniteFree.conv`, the heat
polynomial by the same truncated exponential):

* `∑ hᵢ = 0` to `10⁻¹⁵` and `∑ hᵢ² = n(n-1)` exactly, so `h ∈ M_n`;
* `‖T_n(h) - h‖ < 5·10⁻¹⁵`;
* `DT_n(h)` by central differences agrees with `√2 Eₙ` (itself a central difference of `Ω` in its
  first argument) to `10⁻⁸`;
* `DT_n(h) v⁽ᵐ⁾ = 2^{(2-m)/2} v⁽ᵐ⁾` for every `m` (the ratio is constant across coordinates; the
  only `inf` printed is division by a mode coordinate that is exactly `0`, e.g. the middle
  coordinate of `v⁽²⁾ = -h` in odd degree);
* `⟨v⁽ᵐ⁾,1⟩ = ⟨v⁽ᵐ⁾,h⟩ = 0` to `10⁻¹³` for `m ≥ 3`, which is eq. (120);
* the largest singular value of `DT_n(h)` restricted to `span{v⁽³⁾,…,v⁽ⁿ⁾}` is `2^{-1/2}` to
  `10⁻⁹`;
* along orbits from random points of `M_n`, `‖T_n(r)-h‖/‖r-h‖ ≤ 2^{-1/2}` and
  `e_k/(2^{-k/2}e₀) ≤ 1`, with the ratio tending to `2^{-1/2}` as `e₀ → 0` in degree three, where
  `M_3` is one-dimensional and `v⁽³⁾` is the only direction.

### Mathlib: two things it does not have

Both are about Mathlib's own objects, so both went to `ToMathlib/`.

* `ToMathlib/Analysis/Real/Sqrt.lean`, `Real.sqrt_sum_add_sq_le`: Minkowski's inequality for a
  bare `√(∑ᵢ (fᵢ+gᵢ)²)`. Mathlib has the triangle inequality only through the normed-space
  structure of `EuclideanSpace`/`PiLp`, and `Real.Lp_add_le` only in `rpow` form; neither applies
  to a family whose type carries a different norm. Three lines from Mathlib's own
  `Real.sum_mul_le_sqrt_mul_sqrt`, which sits in the destination file.
* `ToMathlib/Analysis/Calculus/ContDiff/RCLike.lean`,
  `ContDiffAt.exists_forall_norm_sub_sub_fderiv_le_sq`: a `C²` map has a quadratic Taylor
  remainder. Mathlib turns `C¹` into a first-order expansion in every form (`HasFDerivAt`,
  `HasStrictFDerivAt`, `ContDiffAt.hasStrictFDerivAt`) but has nothing that turns `C²` into
  `O(‖y-x‖²)`. The proof is `ContDiffAt.fderiv_right` + `ContDiffAt.exists_lipschitzOnWith` (the
  derivative is Lipschitz near the point) + `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`
  on a closed ball of radius `‖y-x‖`. The destination is `RCLike.lean`, which already reaches the
  mean value inequality; the merge would cost it one import of `ContDiff/Comp.lean`, and nothing
  in the `ContDiff` chain imports `RCLike.lean`, so that direction is acyclic.

### The Euclidean length

`Fin n → ℝ` carries the *sup* norm, so `‖·‖` in Mathlib is not what the appendix measures with.
`euclidNorm ρ = √(∑ᵢ ρᵢ²)` went into `Polynomial/Statistics.lean`, the module about the
statistics of a root vector: it is the third one after the mean and the variance, and
`sum_sq_balance` already says `euclidNorm (balance ρ)² = n Var(P_ρ)`. Thirteen lemmas: nonneg,
the defining square, zero, `= 0 ↔ ρ = 0`, positivity, `euclidNorm (ρ - ω)` with the subtraction
pushed onto coordinates, monotonicity in `∑ ρᵢ²`, negation, `sub_comm`, Minkowski, `‖c • ρ‖`, the
coordinate bound, and the two comparisons with Mathlib's norm.

Those two comparisons, `‖ρ‖ ≤ euclidNorm ρ ≤ √n ‖ρ‖`, are the whole bridge to Mathlib's analysis
and they are enough: the Taylor bound's constant is existential, so proving it in Mathlib's norm
and reading it in this one costs a factor `√n` that disappears into `K`. The *linear* term, the
one whose constant `2^{-1/2}` is sharp, never leaves the Euclidean length. `WithLp` is a
*structure* at this Mathlib version, so `EuclideanSpace ℝ (Fin n)` is not a transparent synonym
of `Fin n → ℝ` and routing the analysis through it would have cost a `ContinuousLinearEquiv` on
every statement; the two inequalities cost nothing.

### Code-quality pass

* `centeredDist` (`Contraction/Transport.lean`, paper Theorem 5.3) was spelling out
  `√(∑ᵢ (ρ°ᵢ - ω°ᵢ)²)`; it is now `euclidNorm (balance r - balance r')`. Only
  `centeredDist_eq_of_expect_eq` and one `have` inside `centeredDist_rootMap_lt` changed proof.
* `∑(f-g)² = ∑f² - 2∑fg + ∑g²` started life in `Outlook/Convergence.lean` and was moved to
  `ToMathlib/Algebra/BigOperators/Ring/Finset.lean` as `Finset.sum_sub_sq`, over any commutative
  ring, next to the parallelogram law it is a sibling of.
* `sum_sq_hermiteCoupling_le` was generalized in place to `sum_sq_hermiteCoupling_le_pow` and kept
  as its `j = 1` corollary, so the book's Appendix A listing is unchanged.
* `jacobian_diag` went to `Score/RootMap.lean`, not to `Outlook/Convergence.lean`.
* Appendix A gained the facts Appendix B needed that belong to it: `hermiteMode_two`
  (`v⁽²'τ⁾ = -h⁽τ⁾/τ`, the Hermite equation at a root), `hermiteCoupling_sortedRoots_heatPoly`,
  `sum_hermiteMode` and `sum_hermiteMode_mul_sortedRoots_heatPoly` (the two halves of eq. (120)),
  and `hermiteMode_ne_zero`.

### Deliberately not done

* **Paper eq. (118)–(119)**, `κ_m(P_{T_nᵏ(r)}) = 2^{k(1-m/2)} κ_m(P_r)`. It is the appendix's own
  aside on [AP18], it needs the formal logarithm of the differential symbol of
  `Convolution/Symbol.lean` — a development of its own — and it proves none of B.1–B.3. Its claim
  that `(κ₃,…,κₙ)` are analytic local coordinates would additionally need `M_n` as a manifold.
* **`M_n` as a `Set` or a manifold.** `IsNormalizedRoots` is a three-field structure and the
  tangent space appears only as the two orthogonality conditions of eq. (120). Nothing in the
  appendix needs more, and a manifold structure would be a large development used once.
* **Appendix C** stays unscheduled.

### Pitfalls hit (new ones for `CLAUDE.md`)

* `WithLp` is a structure here, so `EuclideanSpace ℝ (Fin n)` is not defeq-transparent to
  `Fin n → ℝ`.
* `mem_nhds_iff` is ambiguous between the root namespace and `Metric`; `mem_ball_iff_norm` is
  root-namespace only.
* `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'` wants `NormedSpace ℝ E`; over `RCLike 𝕂`
  open with `let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕂 E`, as Mathlib does.
* One `rw [← dist_eq_norm]` rewrote *both* norms of `‖A - B‖ ≤ K * ‖z - x‖`.
* `ContDiffAt.comp`/`HasFDerivAt.comp` unified `g ∘ f` from the first argument and chose
  `f := Prod.mk r` for the diagonal; pass `(f := fun s : Fin n → ℝ ↦ (s, s))` and give the inner
  `have` an explicit type, because `contDiffAt_id.prodMk contDiffAt_id` elaborates as
  `fun x ↦ (id x, id x)`.
* `ContDiffAt.const_smul` takes the scalar first, `HasFDerivAt.const_smul` last.
* `(by tac : ∀ i ∈ s, P i)` makes the tactic see the `∀`; write `fun i _ ↦ by tac`.
* `nlinarith [f (by norm_num), …]` is a parse error (`expected ']'`); hoist the `by` to a `have`.
* `simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]` normalised `∑(A - B + C)`
  unpredictably; `simp only [mul_sum]` then `rw [← sum_sub_distrib, ← sum_add_distrib]` then
  `sum_congr` is deterministic.
* `Function.iterate_succ` leaves a `^[0]`; add `Function.iterate_zero, id_eq`.
* `le_or_lt` is not an identifier at this version; `by_cases` instead.
* `smul_right_injective` names its scalar `r`, and the equation must be stated beta-reduced.
* Two `python .replace()` calls failed silently on a whitespace mismatch and the old proof stayed
  in the file, which showed up only as a confusing error two rounds later. Every scripted edit in
  this part asserts that the search string is present.

### Mathlib names: found or missing

Found: `Real.sum_mul_le_sqrt_mul_sqrt`, `ContDiffAt.exists_lipschitzOnWith`,
`ContDiffAt.fderiv_right`, `ContDiffAt.eventually`,
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`, `LipschitzOnWith.dist_le_mul`,
`convex_closedBall`, `pi_norm_le_iff_of_nonneg`, `norm_le_pi_norm`, `Real.norm_eq_abs`,
`inv_lt_one_of_one_lt₀`, `Real.add_one_le_exp`, `Real.log_pow`, `Real.log_sqrt`,
`Real.exp_le_exp`, `pow_le_pow_left₀`, `sum_le_card_nsmul`, `Function.iterate_succ_apply'`,
`mul_le_of_le_one_left`, `geom_sum_eq`, `IsGreatest`.
Missing: Minkowski for a bare `√(∑ fᵢ²)`; a quadratic Taylor remainder for a `C²` map; a bound
`∑_{i<k} ρⁱ ≤ 1/(1-ρ)` (proved inline by the telescoping identity).

### Open `sorry`s

None added. The package still has exactly one, `HeltonVinnikov.classGroup_exists_pow_eq`.

### Verification

* `lake build`: clean, 3931 jobs, the only warning the known
  `HeltonVinnikov/Hanselka.lean:95:8: declaration uses 'sorry'`.
* `#print axioms` on 26 declarations — every headline theorem of `Outlook/Convergence.lean`, the
  new Appendix A lemmas, `jacobian_diag`, the two new `ToMathlib` lemmas, `euclidNorm_add_le` and
  `centeredDist_rootMap_lt` (to check the refactor) — returns exactly
  `[propext, Classical.choice, Quot.sound]`.
* No line over 100 characters anywhere in `FiniteFreeCurves/` or `ToMathlib/`.
* The numerical check above.
* `make` in `papers/`: clean, 209 pages, all four guards passing.
* Pages 7, 28, 29, 106, 181–184 and 188 rendered at 400 dpi and read.

### Book

New: three milestone boxes in a rewritten `chapter-15/section-2/subsection-2.tex`
(`ms:appB-manifold`, `ms:appB-linear`, `ms:appB-contraction`), with the two `leannote` boxes that
say why `M_n` is a structure and why the Euclidean length is written out.
Changed: `chapter-15/section-2.tex` (Appendices A *and* B are formalized now);
`chapter-15/section-2/subsection-1.tex` (`ms:appA-spectrum` status line: the five new lemmas);
`chapter-2/section-2/subsection-3.tex` (`ms:statistics`: `euclidNorm` and its API);
`chapter-9/section-2/subsection-2.tex` (`ms:thm53`: the new `centeredDist` body);
`chapter-1/section-3/subsection-1.tex` (six milestones deliberately absent from Figure 1.1, not
three); `chapter-A/section-1/subsection-1.tex` (five new statement-table rows, replacing the one
that said Appendix B was not formalized); `chapter-A/section-1/subsection-3.tex` (the file tables:
`Outlook/Convergence.lean`, the two new `ToMathlib` modules, the two changed rows);
`chapter-A/section-2/subsection-1.tex` (the census).

`preamble.tex` changed too, and this is a book defect the session found rather than caused:
the milestone header's `after title={\hfill…\path{#3}}` leaves *no* gap when the path's first
line happens to fill the title bar exactly, so the title runs straight into the file name. It is
now `\hskip 1em plus 1fill`. `make check-hbox` cannot see this — nothing overflows — only a
render can, which is the fifth silent failure shape the book has produced.

### Files touched

New: `FiniteFreeCurves/Outlook/Convergence.lean`, `ToMathlib/Analysis/Real/Sqrt.lean`,
`ToMathlib/Analysis/Calculus/ContDiff/RCLike.lean`.
Changed in the main library: `Polynomial/Statistics.lean` (`euclidNorm` and thirteen lemmas, two
new imports), `Score/RootMap.lean` (`jacobian_diag`), `Outlook/Coupling.lean` (five new lemmas
and the generalization), `Contraction/Transport.lean` (`centeredDist` through `euclidNorm`),
`FiniteFreeCurves.lean` (one import).
Changed in `ToMathlib/`: `Algebra/BigOperators/Ring/Finset.lean` (`Finset.sum_sub_sq`),
`ToMathlib.lean` (two imports).
Changed elsewhere: `CLAUDE.md` and nine book files.
`ToMathlib/` census: 86 modules, 257 lemmas, 14 definitions; `FiniteFreeCurves/` now imports 35
distinct `ToMathlib` modules.
