# Session 2026-09-21 00:35 UTC — Chapter 8, Hermite equality

## Prompt

> Now let's work on Chapter 8. Please take special care of the correctness of definitions and
> theorems along with code quality as the codebase is getting large.

Book chapter 8 = paper Section 4: Proposition 4.1, the Stam half of Theorem 1.5, eq. (53) and
Corollary 4.2, the de Bruijn identity (55), Theorem 4.3, Theorem 4.4 and the entropy-power half
of Theorem 1.5.

## Result

Chapter 8 is done. Seven new modules of `FiniteFreeCurves/Equality/` (the book planned six),
additions to seven existing modules, the book chapter rewritten, no new `sorry`. `lake build`
is clean with the package's single known `sorry`,
`HeltonVinnikov.classGroup_exists_pow_eq`; `make` in `papers/` builds a 181-page PDF with all
three guards passing.

`#print axioms` on the fifty-one declarations of `Equality/`: **the Hermite vocabulary
(`Equality/Hermite.lean`, twenty-one declarations), the whole de Bruijn module and ten of the
fourteen declarations of `Equality/EntropyConcavity.lean` are unconditional.** Everything that is an
*inequality* or an equality case — Proposition 4.1, Stam equality, eq. (53), Corollary 4.2,
entropy concavity, Theorems 4.3, 4.4 and 1.5 — reaches `sorryAx`, through
`sum_sq_jacobian_eq_iff` and `sum_sq_jacobian_le`, i.e. through Helton–Vinnikov and Hanselka's
Theorem 4.1. That split is what the book now records, and it is sharper than the forward
reference in chapter 4 claimed ("the whole of chapter 8 rests on Theorem 1.1"), which was
corrected.

## Method

Spec first (`chapter-sessions-parallel-workers`), in the scratchpad
(`chapter8-spec.md`): module map, import graph, exact statement shapes, hypotheses, routes,
and the four deviations from the book's plan listed below. **No forks**: the seven modules form
a chain with a single fork (`DeBruijn` is independent of the whole Hermite-vocabulary branch —
it imports `Score/Transport.lean` directly, not `Equality/Hermite.lean`), which is not enough
disjoint work to be worth a worker, exactly as in the chapter-6 and chapter-7 sessions. Then the additions to the foundational modules, built and frozen; then the
seven modules in order; then `/code-review xhigh`; then the book.

## Four deviations from the book's plan (all mirrored in the book)

1. **`IsHermiteRoots` got its own module**, `Equality/Hermite.lean`, with a new milestone box
   `ms:hermite-vector`. The book had the predicate inside `Equality/WeightedScore.lean`; all six
   milestones use it and its calculus (dilation, convolution, heat flow, the four statistics),
   which is twenty-one declarations — too much to bury in the file about Proposition 4.1.

2. **`λ` is not a legal Lean identifier** (it is `fun`). The book's listings wrote `{λ : ℝ}`,
   which does not elaborate. Convex weights are `a b : ℝ` with `hab : a + b = 1`, Mathlib's
   idiom, which also removes every `1 - λ` from the algebra.

3. **Theorem 4.3 is proved along the heat flow, not along the book's `√t` interpolation.**
   This is the session's one real design decision. The book (following the paper) interpolates
   `p_t = √t ∗ p ⊞ √(1-t) ∗ Ȟₙ` on `[0,1]` and differentiates the entropy defect `F(t)`. In
   Lean that is bad: `Real.sqrt` is not differentiable at `0`, so `t ↦ p_t` is not smooth at
   either endpoint, and the book's own `leannote` identified the endpoint continuity as the
   delicate step. Substituting `t = 1/(1+σ)` and factoring the dilation `√t` out of each of the
   three polynomials — which the paper does anyway, in its eq. (60) — makes the three `log √t`
   terms cancel, because the weights sum to `1`, and turns `F` into

       G σ = χ[L_σ ρ] - a χ[L_σ α] - b χ[L_σ β],   ρ = Ω(√a α, √b β),   σ ∈ [0, ∞),

   with no square root of the variable anywhere. `G` is differentiable on `(0, ∞)` by de Bruijn,
   continuous at `0` by the smooth-roots theorem, antitone by eq. (53), and `G σ → 0` because
   `G σ = g(σ^{-1/2})` for a `g` continuous at `0` with `g 0 = 0` — the point being that
   `Ω(0, ȟ) = ȟ` is *simple*, so the smooth-roots theorem applies at the degenerate end too.
   `Polynomial/SmoothRoots.lean` has no `ContinuousAt`-only version (its `k ≠ 0` hypothesis
   rules out `k = 0`), so an argument that needed continuity at a non-differentiable point would
   have had to prove root continuity from scratch; this route never needs it.

4. **The equality case needs no limit `t ↑ 1`.** The paper recovers equality in (53) for `p, q`
   by letting `t ↑ 1` and appealing to continuity of the score. Here `G ≡ 0` gives `G' σ = 0` at
   *every* positive `σ`, so one value suffices (`σ = 1`), and the passage back from `L_1 α` to
   `α` is algebraic: the heat operator is invertible, with inverse `heatOp n (-1)`
   (`IsHermiteRoots.of_heatFlow`). Positivity of the recovered parameter is
   `IsHermiteRoots.pos`.

Two smaller ones: **de Bruijn is stated in heat time `σ`**, not the paper's `t = (n-1)σ` (the
`t`-form is a chain-rule corollary nothing downstream uses, so by
`check-necessity-before-milestone` it is not formalized); and **paper Theorem 1.5 is packaged
as an equivalence** `invFisher_eq_iff_entropyPower_eq`, not as the conjunction of the two `iff`s
already proved, which would have been a verbatim restatement.

## Numerical check of the paper's statements

Before the book was written, the chapter's statements were checked **numerically** in Python
(scratchpad `check8.py`): the coefficient formula for `⊞ₙ`, the heat operator by repeated
differentiation, and the four information quantities exactly as `Score/Information.lean` defines
them; 300 random trials in degrees 2–5. What was verified, to `1e-13` or finite-difference
accuracy:

* the Hermite statistics — radial score `s(h) = h/(2τ)`, `‖s‖² = n(n-1)/(4τ)`, `Var = (n-1)τ`,
  `Φ = 1/((n-1)τ)`, `𝒩(H_{n,τ}) = τ 𝒩(H_{n,1})`, and
  `sortedRoots(H_{n,τ}) = √τ · sortedRoots(H_{n,1})`;
* the four inequalities (3), (53), (56), (61) hold in the direction the Lean statements assert
  (no trial violated one by more than `1.5e-14`);
* de Bruijn **in heat time with the constant `(n-1)/2`**, by central differences;
* `heatFlow_rootMap_sqrt_smul` and paper eq. (63);
* the equality cases are *sharp*: Stam and the entropy-power inequality are equalities at
  Hermite inputs of arbitrary independent parameters, entropy concavity is an equality at
  equal-parameter Hermite inputs and has a gap of `2.7e-2` at `(τ, σ) = (1, 2)` and `1.6e-1` at
  `(0.5, 3)`. So the "same parameter" hypothesis in `entropy_concave_eq_iff` and its absence in
  `stam_eq_iff` and `entropyPower_eq_iff` are both exactly right, and not an artifact of the
  formalization.

## What was built

### New modules (all under `FiniteFreeCurves/Equality/`)

`Hermite.lean` (`ms:hermite-vector`, new box)
: `IsHermiteRoots α τ := ∃ m, rootPoly α = taylor m (heatPoly n τ)`;
  `rootPoly_sqrt_smul_sortedRoots_heatPoly`, `isHermiteRoots_sortedRoots_heatPoly`,
  `isHermiteRoots_iff_exists` (the explicit form `αᵢ = √τ hᵢ(e i) + m`),
  `injective_sortedRoots_heatPoly_one`, `IsHermiteRoots.injective`,
  `IsHermiteRoots.score_eq_smul` (paper eq. (27)), `eq_heatPoly_of_forall_eval`,
  `isHermiteRoots_of_score_eq_smul` (paper eq. (52)), `IsHermiteRoots.sum_sq_balance_eq`,
  `.pos`, `.variance_eq`, `.sum_sq_score_eq`, `.fisherInfo_eq`, `.entropy_eq`,
  `.entropyPower_eq`, `.smul`, `isHermiteRoots_smul_iff`, `isHermiteRoots_rootMap`,
  `isHermiteRoots_heatFlow`, `IsHermiteRoots.of_heatFlow`.

`WeightedScore.lean` (`ms:prop41`)
: `pos_of_smul_score_eq_smul_balance` (unconditional), `weighted_score_eq_iff`
  (paper Proposition 4.1).

`Stam.lean` (`ms:stam-eq`)
: `stam_eq_iff` (paper Theorem 1.5, Stam part). The optimal-weight arithmetic it needs is
  `inv_add_inv_eq_iff`, in `Curve/Stam.lean` — see the code review below.

`WeightedFisher.lean` (`ms:weighted-fisher`)
: `sum_sq_score_sqrt_smul`, `sum_sq_score_rootMap_sqrt_smul_le`,
  `fisherInfo_rootMap_sqrt_smul_le` (paper eq. (53)),
  `sum_sq_score_rootMap_sqrt_smul_eq_iff`, `fisherInfo_rootMap_sqrt_smul_eq_iff`
  (paper Corollary 4.2).

`DeBruijn.lean` (`ms:debruijn`)
: `sum_score_sub_div_sub`, `continuousAt_entropy_heatFlow`, `hasDerivAt_entropy_heatFlow`
  (paper eq. (55) in heat time). **Unconditional.**

`EntropyConcavity.lean` (`ms:thm43`)
: `rootPoly_sqrt_smul_heatFlow`, `heatFlow_rootMap_sqrt_smul`, `entropyDefect`,
  `entropyDefect_zero`, `hasDerivAt_entropyDefect`, `continuousAt_entropyDefect`,
  `deriv_entropyDefect_nonpos`, `rootMap_inv_sqrt_smul_sortedRoots_heatPoly`,
  `rootMap_zero_smul_sortedRoots_heatPoly_one`, `continuousAt_entropy_rootMap_smul`,
  `tendsto_entropyDefect_atTop`, `antitoneOn_entropyDefect`, `entropy_concave` (paper eq. (56)),
  `entropy_concave_eq_iff` (paper Theorem 4.3).

`EntropyPower.lean` (`ms:thm44`)
: `entropy_inv_sqrt_entropyPower_smul`,
  `rootMap_sqrt_smul_inv_sqrt_smul` (paper eq. (63)), `entropyPower_add_le` (paper eq. (61)),
  `entropyPower_eq_iff` (paper Theorem 4.4), `invFisher_eq_iff_entropyPower_eq`
  (paper Theorem 1.5).

### Additions to existing modules

`Polynomial/RootVector.lean`
: `exists_comp_perm_of_rootPoly_eq` — two root vectors with the same root polynomial differ by
  a permutation. Two lines from the existing `sortedRoots_rootPoly_comp_sort`, and the reason
  `isHermiteRoots_iff_exists` can transport every statistic from the sorted Hermite vector.

`Polynomial/Statistics.lean`
: `sum_sq_balance_pos` — the centered squared norm of a simple vector of degree at least two is
  positive, next to `balance_ne_zero_of_injective`.

`Score/Hermite.lean`
: `heatOp_taylor` (the heat operator commutes with a Taylor shift); **`heatPoly_sq_eq_scaleRoots`
  generalized to `scaleRoots_heatPoly : (heatPoly n τ).scaleRoots c = heatPoly n (c ^ 2 * τ)`**
  and the special case deleted — the same ODE proof, one extra `C τ` in the
  `linear_combination`.

`Score/HermiteRoots.lean`
: `sortedRoots_heatPoly_eq_smul` — the root vector of `H_{n,τ}` is `√τ` times that of `H_{n,1}`.
  Needed a new `Polynomial/Affine` import (for `scaleRoots_rootPoly`).

`Score/Information.lean`
: `entropy_of_le_one` (the analogue of `fisherInfo_of_le_one`, which is why `entropy_concave`
  needs no hypothesis on `n`), `continuousAt_entropy`, `entropyPower_pos`.

`Score/RootMap.lean`
: `rootMap_smul` (dilation covariance of `Ω`, for `c ≥ 0`),
  `injective_rootMap_of_injective_left` (Fujie in the form every consumer uses; the two uses
  in `Curve/Stam.lean` were turned over to it).

`Score/Transport.lean`
: `heatFlow_zero_eq_comp_sort`, `realRooted_heatOp_rootPoly`, `simpleRooted_heatOp_rootPoly`
  (the smoothing property of the flow: for `σ > 0` the flow of *any* root vector is simple),
  `rootPoly_heatFlow`, `monotone_heatFlow`, `strictMono_heatFlow`, `injective_heatFlow`,
  `heatFlow_heatFlow` (the flow property),
  **`hasDerivAt_heatFlow_of_simpleRooted`** — the heat-flow velocity at an *arbitrary* time,
  which the chapter-4 module only had at time `0`.

`Curve/Stam.lean`
: `inv_add_inv_le_iff` and `inv_add_inv_eq_iff` — the optimal weights `a = A⁻¹`, `b = B⁻¹`, at
  which (38) *is* the Stam statement — extracted from the thirteen-line inline `arith` of
  `stam` when `Equality/Stam.lean` turned out to need the `=` form. They are the only
  unconditional declarations of that file, which its docstring now says.

`Convolution/Covariance.lean`
: `rootPoly_zero_conv` — `P_0 = Xⁿ` is the unit of `⊞[n]`, the fact that makes `Ω(0, ȟ) = ȟ`
  and hence makes the limit at infinite heat time computable.

## Dead ends and things that cost time

* **The book's `√t` interpolation.** Abandoned before any Lean was written, for the reason in
  deviation 3. Recording it so that a later session does not try it: the obstruction is not the
  analysis but `Polynomial/SmoothRoots.lean`, whose hypothesis is `ContDiffAt ℝ k` with
  `k ≠ 0`; there is no `k = 0` version, so continuity of the ordered roots at a point where the
  family is merely continuous is not available and would have to be proved from scratch.

* **`IsHermiteRoots.pos` by real-rootedness.** The first plan was to weaken
  `sum_sq_sortedRoots_heatPoly` from `0 ≤ τ` to `RealRooted (heatPoly n τ)` and deduce `τ > 0`
  from `∑ hᵢ² = τ n(n-1) > 0`. Dropped: rewriting `IsHermiteRoots.score_eq_smul` to take
  `Function.Injective α` instead of `0 < τ` gives `τ > 0` from the radial pairing
  `⟨α°, s(α)⟩ = C(n,2)` directly, with no change to any chapter-4 signature.

* **`Real.pi` notation.** `π` is a legal identifier in a file that does not `open Real`, and is
  not in one that does; `Equality/Hermite.lean` opens `Real`, so the permutation is `e`. The
  error is `unexpected token 'π'; expected identifier`, which does not point at the `open`.

* **`\lean{}` inside display math.** `\lean` is `\path`, so a `\[ ... \lean{...} ... \]` breaks
  the math environment (`! Extra \endgroup`) and then every math character is typeset in the
  *text* font, which reports as `Missing character: There is no 𝛼 (U+1D6FC) in font "Latin
  Modern Roman"`. The missing-character messages are the symptom, not the cause — the cause is
  three lines earlier in the log. (This is a fourth silent-ish failure mode of the book to add
  to the three in `CLAUDE.md`; `make check-glyphs` does catch it, but only after the build has
  already failed.)

* `HasDerivAt.scomp_of_eq` takes the point `x` *explicitly*, before the two derivative
  hypotheses, so `h.scomp_of_eq hg hy` misparses; it is `h.scomp_of_eq σ hg hy`.

* `ContinuousAt.comp` unifies `g ∘ f` from `hg` first, and for a goal
  `ContinuousAt (fun c ↦ entropy (F c)) 0` it guesses `f := entropy (F 0)`'s head, i.e. the
  wrong split; `refine ContinuousAt.comp ?_ hf` (or rewriting the goal to `entropy ∘ F` first)
  fixes it. The same call *worked* in `DeBruijn.lean`, where `f` happened to be `heatFlow r`,
  an application whose head matched.

* `rw [hα]` where `hα : α = fun i ↦ …` rewrites `α` **everywhere**, including inside the
  intended right-hand side (`score (heatFlow r σ)` became `score (heatFlow (heatFlow r σ) 0)`);
  state the target as a `have` and finish with `HasDerivAt.congr_of_eventuallyEq`.

## Mathlib lemmas searched for

Found and used: `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`, `HasDerivAt.log`,
`Real.continuousAt_log`, `ContinuousAt.log`, `tendsto_finsetSum`, `antitoneOn_of_deriv_nonpos`,
`Real.exp_eq_one_iff`, `Real.log_sqrt`, `Real.sqrt_div`, `Real.sqrt_inv`,
`Real.tendsto_sqrt_atTop`, `tendsto_inv_atTop_zero`, `HasDerivAt.scomp_of_eq`,
`HasDerivAt.sub_const`, `Finset.sum_fn`, `hasDerivAt_pi`, `div_inv_eq_mul`,
`mul_div_cancel_left₀`, `div_eq_one_iff_eq`, `interior_Ici`, `Nat.cast_choose_two`.

Also found, after a first `grep` had missed it (the review caught the omission):
**`smul_right_injective M hc : Function.Injective ((c • ·) : M → M)`** for a module with no zero
smul divisors — a first grep over `Mathlib/Algebra/NoZeroSMulDivisors/` and
`Mathlib/Algebra/Module/` found only the torsor version `smul_right_injective'`, and a
project-level `injective_smul` was written; it is deleted. The lesson: grep the *use* sites
(`grep -rn smul_right_injective Mathlib/`), not the file the lemma "should" be in.

Missing: `Polynomial/SmoothRoots.lean` has no `k = 0` version — its hypothesis is
`ContDiffAt ℝ k` with `k ≠ 0` — so root continuity at a point where the family is merely
continuous is not available; see the dead ends.

## Code review

### First review

`/code-review xhigh` on the whole diff, after the Lean was finished and before the book was
written. **No correctness bug**; nine findings, all documentation-sync or code-quality, all
acted on:

1. the `ms:heatop` box in chapter 4 still displayed `heatPoly_sq_eq_scaleRoots`, which this
   session deleted — the box now shows `scaleRoots_heatPoly` and says when it was generalized;
2. four inline re-derivations of `Function.Injective (heatFlow x σ)` in
   `EntropyConcavity.lean` duplicated the `injective_heatFlow` this session had just added —
   replaced;
3. `Equality/Stam.lean`'s `public import FiniteFreeCurves.Curve.Stam` was unused — see 5, which
   makes it used;
4. two module docstrings miscounted their own declarations when reporting `#print axioms`
   ("either declaration" for three, "all of them" for fourteen of which ten are unconditional)
   — corrected, and the same mistake was found and fixed in `WeightedFisher.lean` and
   `EntropyPower.lean` independently, mid-session;
5. the thirteen-line inline `arith` in `Curve/Stam.lean`'s `stam` and `Equality/Stam.lean`'s
   `inv_add_inv_iff` were the `≤` and `=` halves of one fact — now `inv_add_inv_le_iff` and
   `inv_add_inv_eq_iff`, both in `Curve/Stam.lean`, the lower layer, which makes that file's
   "no unconditional declaration" claim false and it was amended;
6. **`injective_smul` restated Mathlib's `smul_right_injective`** — deleted, and every call site
   turned over to `(smul_right_injective ℝ hc).comp hρ`. The one cost: that term has the shape
   `Function.Injective ((fun x ↦ c • x) ∘ ρ)`, which is defeq to but not syntactically
   `Function.Injective (c • ρ)`, so two call sites in `WeightedFisher.lean` have to pin the
   implicit (`(α := Real.sqrt a • α)`) or the later `rw`s fail;
7. the three-line derivation of `0 < ∑ (α°ᵢ)²` appeared in two files — now
   `sum_sq_balance_pos` in `Polynomial/Statistics.lean`, next to
   `balance_ne_zero_of_injective`;
8. `entropyPower_pos` belonged beside `gapDisc_pos` and `fisherInfo_pos` in
   `Score/Information.lean`, not in a chapter-8 file — moved;
9. `deriv_entropyDefect_nonpos` assumed `2 ≤ n` for no reason; dropped there and in
   `antitoneOn_entropyDefect` (for `n ≤ 1` all three Fisher informations vanish, so the
   derivative is `0 ≤ 0`).

### Second review

Per `chapter-sessions-parallel-workers`, a second `/code-review xhigh` over the whole
uncommitted tree after the book was written. Again **no correctness bug**, and again eight
*different* findings, all acted on:

1. Appendix A.1.1 still named three *planned* Lean identifiers for chapter-8 statements
   (`entropyPower_conv_ge`, `weighted_fisher`, `weighted_fisher_eq_iff`), none of which exists;
   the chapter-6/7 rows of the same table had been updated but the chapter-8 rows missed. Fixed,
   and two rows added (eq. (56), Theorem 1.5);
2. eleven declarations added to existing `Convolution/` and `Score/` modules appeared nowhere in
   the book — `rootPoly_zero_conv`, `heatOp_taylor`, `sortedRoots_heatPoly_eq_smul`,
   `rootMap_smul`, `injective_rootMap_of_injective_left` and six from `Score/Transport.lean`.
   All six affected milestone boxes now name them;
3. Appendix A.1.2's stage-4 row started at `ms:prop41`, excluding the new first box, and was the
   only completed stage not marked "all done";
4. `EntropyPower.lean`'s docstring still counted `entropyPower_pos` among its own lemmas after
   the move — **the same "module docstring miscounts its own declarations" defect the first
   review found in two other files**, which suggests the defect is systematic and worth checking
   by hand whenever a declaration moves;
5. `sum_sq_score_pos` and `sum_sq_balance_pos` had the same two-line proof of a Mathlib-level
   fact — now `Fintype.sum_sq_pos_of_ne_zero` in the new
   `ToMathlib/Algebra/Order/BigOperators/Ring/Finset.lean` (the seventieth `ToMathlib/` module),
   and both project lemmas are one-liners;
6. `inv_add_inv_le_iff`/`inv_add_inv_eq_iff` mention no project vocabulary, which is the
   `ToMathlib/` trigger, but they are paper eq. (38) at the optimal weights and nothing else;
   they keep their home with the justification spelled out, in the shape
   `Curve/Collision.lean`'s `card_add_card_le_of_mul_ne_mul` uses;
7. the two theorems of `EntropyPower.lean` repeated an eight-line setup and re-derived the same
   entropy-power-of-a-dilation — now `entropyPower_div_add_div`,
   `entropyPower_inv_sqrt_smul_rootMap` and `injective_inv_sqrt_smul_rootMap`;
8. the constant `4/(n(n-1)²)` was spelled out nine times in `WeightedFisher.lean` — now
   `fisherInfo_const_pos` and `mul_fisherInfo_add_mul_fisherInfo` in `Score/Information.lean`,
   the `Φ` analogue of the existing `invFisher_of_injective_eq_mul_inv`, and both proofs of that
   file collapse to three lines each. `fisherInfo_pos` was turned over to them too.

### Third pass (`/code-review xhigh --fix`, whole tree)

Eight findings, again no correctness bug; the reviewer applied five and skipped three,
explicitly because each needs a new public declaration and therefore a book edit, which is
outside a reviewer's diff. The three were done afterwards by hand, together with the book.

Applied by the reviewer:

1. `ToMathlib/Algebra/Order/BigOperators/Ring/Finset.lean` had reached `ToMathlib.lean` and the
   chapter-2 census but not the Appendix A.1.3 file table, the one place the book claims to be a
   complete listing;
2. `Curve/Defect.lean`'s module docstring, and the sentence mirroring it in `CLAUDE.md`, said
   "all of `Curve/Stam.lean`" reaches `sorryAx` — false, and contradicted by `Stam.lean`'s own
   docstring and by chapter 14 §2.3, both of which are right;
3. `Represents.eq_rootMap_of_transpose_mul` was relying on `γ` being auto-bound, although the
   sibling `Curve/Pencil.lean` declares it on its `variable` line;
4. chapter 1's list of Fujie's direct consumers was missing `ms:debruijn` (whose `\deps` line
   this session changed) and `ms:roots-smooth`;
5. seven unused tactic imports across five `Equality/` modules.

Done afterwards, with the book:

6. the parallelogram law `∑(f+g)² + ∑(f-g)² = 2∑f² + 2∑g²` was expanded by hand inside
   `sum_sq_rootMap_second_difference` although `Polynomial/Statistics.lean` states the same
   second difference for the *variance* as a named lemma. It is now
   `Finset.sum_add_sq_add_sum_sub_sq` in the new, seventy-first `ToMathlib/` module
   `Algebra/BigOperators/Ring/Finset.lean`; the two `hadd`/`hsub` helpers become one `hpar` and
   a `linear_combination`. Merge cost: `Mathlib/Tactic/Ring`, and neither of the two Mathlib
   files imports the other, so no cycle — checked with a transitive-closure script, as
   `CLAUDE.md` requires;
7. `(smul_right_injective ℝ h).comp hα` appeared six times in `Equality/`. Its conclusion is
   *definitionally* but not syntactically `Function.Injective (c • α)`, which is why four call
   sites had to pin an implicit (`(α := Real.sqrt a • α)`). The pointwise form is now
   `Function.Injective.const_smul` in the seventy-second module,
   `ToMathlib/Algebra/Module/Torsion/Free.lean` (no axioms at all, not even `propext`), the six
   sites read `hα.const_smul hc`, and all four pinnings are gone;
8. `0 < 𝒩(α) + 𝒩(β)` was re-derived from two `entropyPower_pos` calls in four declarations of
   `EntropyPower.lean` — now `entropyPower_add_pos`, the file's sixth preparatory lemma.

One thing (6)–(8) taught, recorded in `CLAUDE.md`: **`positivity` reads `0 < atom` hypotheses
out of the local context**, even though it cannot use a `≠ 0` one. Deleting the
`have hA := entropyPower_pos hn hα` that looked dead after (8) broke four `by positivity` calls
below it, with the misleading message "failed to prove nonzeroness".

Found in passing and fixed: `CLAUDE.md`'s status line claimed chapters 2–8 use "twenty-two"
`ToMathlib/` modules; the actual number is twenty. The figure is now stated together with the
one-line `grep | sort -u | wc -l` that recomputes it, as the lemma count already was.

The pattern across the three passes: the diff-scoped first review finds duplication and stale
docstrings *inside* the new code; the tree-scoped second and third find the book, the appendix
tables and `CLAUDE.md` out of step with it. All three are worth running, none found a
mathematical error — and a reviewer will hand back any finding whose fix crosses into the book,
so those have to be picked up by hand afterwards.

## Open `sorry`s

One, unchanged: `HeltonVinnikov.classGroup_exists_pow_eq` (Hanselka's Theorem 4.1).

## Book

Chapter 8 rewritten: §8.1 now opens with a new subsection on Hermite root vectors
(`ssec:eq-hermite`, milestone `ms:hermite-vector`) which absorbs the old §8.1.2 on the Hermite
equation; §8.1.2 is Proposition 4.1, §8.1.3 Stam equality; §8.2 keeps its four subsections, with
§8.2.3 rewritten around the heat-time interpolation and its two eq. (59)/(60) displays. Every
milestone box has a status line naming the declarations and saying exactly what is
unconditional. Appendix A.1.3 gains `Equality/Hermite.lean` and marks the seven as done; A.2.1
counts seven chapters and seven `Equality/` modules; chapter 4 §4.2.3's forward reference was
corrected. The third review round added the two new `ToMathlib/` modules to the A.1.3 table and
to the chapter-2 census, moved A.2.1's totals to seventy-two modules and two hundred and
twenty-two lemmas, named the parallelogram law in chapter 6 §1.3 (where the matrix side of the
same argument already used the matrix form of that identity), and added the sixth preparatory
lemma to chapter 8 §2.4's status line. `make` passes `check-listings`, `check-glyphs` and
`check-overflow`; 183 pages.
