# Session 20260917_064020 — Chapter 4 (score, information, Hermite polynomials, root map) completed

## Prompt

> Now let's work on Chapter 4, taking the route you have suggested. Take care of the design, as
> the project is now getting large.

(As in `records/20260915_053916`, the conversation had been `/clear`ed, so "the route you have
suggested" is the book's own chapter 4: its milestone boxes, listings, proof-strategy remarks and
leannotes. They were followed, with the deviations listed under "Design decisions" and "Dead ends
and decisions".)

## Outcome

**Every milestone of the book's chapter 4 is done.** `lake build` clean (3221 jobs, no warnings,
no `sorry`; arithmetic census over all four libraries: lia 162 / omega 0 / grind 0, of which 33
`lia` in the new files). The main library now covers book chapters 2–4; the next chapter is 5
(`Curve/`: the ternary form `h_w`, hyperbolicity, determinantal pencils), which is where the
Helton–Vinnikov subproject first has to be declared.

| milestone (book label) | file | declarations |
|---|---|---|
| `ms:score` | **new** `Score/Def.lean` | `score`, `score_apply`, `sum_score`, `score_add_const`, `score_smul`, `score_comp_perm` |
| `ms:score-logderiv` | `Polynomial/RootVector.lean` (+), `Score/Def.lean` | `eval_derivative_rootPoly` (any comm. ring, no hypothesis), `eval_derivative_rootPoly_ne_zero`, `score_eq_derivative_ratio` |
| `ms:radial` | `Score/Def.lean` | `inner_score_self`, `inner_balance_score`, `score_ne_zero` |
| `ms:info` | **new** `Score/Information.lean` | `fisherInfo`, `invFisher`, `gapDisc`, `entropy`, `entropyPower`; `gapDisc_nonneg/_eq_zero_iff/_pos`, `entropy_eq_log_gapDisc`, `entropyPower_eq_exp/_nonneg/_eq_zero_iff`, `fisherInfo_nonneg/_pos`, `invFisher_of_injective/_of_not_injective/_nonneg` |
| `ms:info-scaling` | `Score/Information.lean` | `fisherInfo_smul/_add_const/_comp_perm`, `gapDisc_smul/_add_const/_comp_perm`, `entropy_smul/_add_const/_comp_perm`, `entropyPower_smul/_add_const/_comp_perm` |
| `ms:hermite-ode` | **new** `ToMathlib/RingTheory/Polynomial/Hermite/Basic.lean`, `Score/Hermite.lean`, `Score/HermiteRoots.lean` | `Polynomial.derivative_hermite_succ`, `Polynomial.hermite_ode`; `eq_zero_of_ode_of_degree_lt`, `eq_heatPoly_of_ode`, `heatPoly_one`; `simpleRooted_map_hermite` |
| `ms:heatop` | **new** `Score/Hermite.lean` (over any `[Field K] [CharZero K]`) | `heatOp`, `heatPoly`, `heatOp_apply`, `heatOp_zero`, `derivative_heatOp`, `iterate_derivative_heatOp`, `heatOp_frozen`, `heatOp_succ_apply`, `heatOp_eq_of_le`, `heatOp_X_mul`, `coeff_heatOp_of_natDegree_le`, `natDegree_heatOp`, `leadingCoeff_heatOp`, `heatOp_monic`, `heatPoly_zero_left/_right`, `heatPoly_monic`, `natDegree_heatPoly`, `heatPoly_succ`, `derivative_heatPoly`, `heatPoly_sq_eq_scaleRoots` (paper eq. (5)), `coeff_heatOp`, `coeff_heatPoly_succ`, `coeff_heatPoly_add_two`, `conv_heatPoly` (paper eq. (109)), `heatPoly_conv_heatPoly` (paper eq. (26)), `heatOp_heatOp` |
| `ms:heatpoly-props` | `Score/Hermite.lean`, **new** `Score/HermiteRoots.lean` | `heatPoly_ode`; `hasDerivAt_eval_heatPoly_mul_exp`, `eval_heatPoly_succ_eq_zero_of_hasDerivAt_eq_zero`, `simpleRooted_heatPoly_succ`, `simpleRooted_heatPoly`, `realRooted_heatPoly`, `rootPoly_sortedRoots_heatPoly`, `heatPoly_eq_scaleRoots_sqrt`, `sum_sortedRoots_heatPoly`, `sum_sq_sortedRoots_heatPoly`, `expect_sortedRoots_heatPoly`, `variance_sortedRoots_heatPoly`, `score_sortedRoots_heatPoly` (paper eq. (27)), `fisherInfo_sortedRoots_heatPoly` |
| `ms:roots-smooth` | **new** `Polynomial/SmoothRoots.lean`, **new** `Score/RootMap.lean` | `contDiffAt_eval_of_coeff`, `exists_sortedRoots_eventually_eq`, `eventually_simpleRooted`, `contDiffAt_sortedRoots`, `hasFDerivAt_sortedRoots`, `hasDerivAt_sortedRoots`; `contDiff_coeff_rootPoly`, `contDiff_coeff_conv`, `rootMap`, `rootPoly_rootMap`, `rootMap_comm`, `rootMap_comp_perm_left/_right`, `monotone_rootMap`, `strictMono_rootMap`, `simpleRooted_conv_of_injective_left/_right`, `jacobian`, `eventually_simpleRooted_conv`, `contDiffAt_rootMap`, `hasFDerivAt_rootMap`, `jacobian_swap`, `jacobian_comp_perm_left` |
| `ms:heat-velocity` | **new** `Score/Transport.lean` | `heatFlow`, `heatFlow_zero`, `contDiff_coeff_heatOp`, `natDegree_heatOp_rootPoly`, `hasDerivAt_eval_heatOp`, `eventually_simpleRooted_heatOp`, `hasDerivAt_heatFlow` |
| `ms:transport` | `Score/Transport.lean` | `separatelyCentered`, `mem_separatelyCentered`, `score_mem_separatelyCentered`, `balance_mem_separatelyCentered`, `rootMap_heatFlow_left`, `jacobian_score_left_of_strictMono`, `jacobian_score_left`, `jacobian_score_right`, `jacobian_score` (paper eq. (25)) |
| `ms:tomathlib` (addition) | **new** `ToMathlib/Analysis/Calculus/LocalExtr/Rolle.lean`, `ToMathlib/Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean`, `ToMathlib/RingTheory/Polynomial/ScaleRoots.lean` | `exists_hasDerivAt_eq_zero_of_tendsto_atTop/_atBot`, `Polynomial.tendsto_eval_mul_exp_neg_mul_sq_cocompact`, `Polynomial.scaleRoots_eq_smul_comp` |
| foundations (addition) | `Polynomial/RootVector.lean`, `Polynomial/RealRooted.lean` | `sortedRoots_eq_of_monotone` (now the proof of `sortedRoots_rootPoly`), `eval_derivative_rootPoly`, `simpleRooted_of_natDegree_le_card_roots_toFinset` |

## Design decisions (the prompt's "take care of the design")

The chapter was designed before any proof was written: a spec fixing the module map, the
statement shapes, the hypotheses and the conventions was written first (kept in the session
scratchpad, reproduced in the book boxes), and the modules were then implemented against it by
four parallel workers (forked from the main session, each confined to its own files and building
only its own modules) plus the main session; every file was reviewed afterwards. Decisions:

- **Seven modules, not five.** The book planned `Score/{Def,Information,Hermite,RootMap,Transport}`.
  Two were split on the field/analysis boundary that `Convolution/` already follows: the algebra
  of the heat operator and the Hermite equation (`Score/Hermite.lean`) is over an arbitrary field
  of characteristic zero, like `conv`, while the real roots and their statistics are in
  `Score/HermiteRoots.lean`; and the smooth-roots theorem is about `sortedRoots` of an arbitrary
  family of real polynomials, so it is `Polynomial/SmoothRoots.lean`, with `Score/RootMap.lean`
  holding only what is specific to `P_α ⊞ P_β`. The book's file table, boxes and file arguments
  were updated.
- **No `hermiteR`.** Mathlib's `Polynomial.hermite n` mapped to `ℝ` is `heatPoly n 1`
  (`heatPoly_one`); a third name would violate "use Mathlib's definition". The two facts about
  Mathlib's polynomial that Mathlib lacks (Appell, differential equation) are in `ToMathlib/`,
  over `ℤ`.
- **Uniqueness for the Hermite equation is stated for every parameter `τ`** (`eq_heatPoly_of_ode`),
  so it is the engine of three identities (`heatPoly_one`, the semigroup law, the dilation
  formula) and chapter 8 needs no "transport by dilation".
- **Smooth roots for an arbitrary family** `P : E → ℝ[X]` over a Banach space, with `C^k`
  coefficients for any `k ≠ 0` (`k : ℕ∞ω`), degree `n` everywhere, simple at `y₀`. No
  `ofCoeffs`, no coefficient vectors, no "monic" hypothesis. Applied with `k = ω`: the root map
  and the heat flow are analytic, which the paper's Section 6 will use.
- **The ordered-pairs form of the entropy.** `gapDisc α = ∏_{i≠j} |αᵢ - αⱼ|` and
  `entropy α = (n(n-1))⁻¹ ∑_{i≠j} log|αᵢ - αⱼ|`, with the same `∑ i, ∑ j ∈ univ.erase i` as the
  score, instead of the paper's `i < j` with `2/(n(n-1))`; no order on the index set is used.
- **Minimal hypotheses, found by trying to drop each one:** `score_smul`, `fisherInfo_smul`,
  `entropyPower_smul` hold for every scale factor (both sides vanish at `0`); `entropy_smul` for
  every `c ≠ 0` with Mathlib's even `log`; `entropyPower_eq_exp` and `entropy_eq_log_gapDisc`
  need no `2 ≤ n` (for `n ≤ 1` both sides are `1`, resp. `0`); `natDegree_heatOp` needs no
  monicity; `heatPoly_sq_eq_scaleRoots` holds for every `c`; `eval_derivative_rootPoly` for every
  `α`; `expect/variance_sortedRoots_heatPoly` for `0 ≤ τ`. Where a hypothesis is kept, the
  docstring or the book says which case fails without it.
- **Sorted vs injective.** `hasDerivAt_heatFlow` needs `StrictMono r`, not `Injective r` as the
  book planned: `heatFlow r 0 = sortedRoots n (rootPoly r)` is `r` only for sorted `r`. Score
  transport is proved for sorted `α` first (`jacobian_score_left_of_strictMono`) and transferred
  to injective `α` through the permutation covariance of `Ω` and `J` (`rootMap_comp_perm_left`,
  `jacobian_comp_perm_left`, chain rule along `w ↦ (w.1 ∘ σ, w.2)`), sorting with Mathlib's
  `Tuple.sort`; so the book's statements `jacobian_score_left`/`jacobian_score` keep their
  hypotheses.
- **`ToMathlib/` grew by four modules** (paths mirror the destinations): `RingTheory/Polynomial/
  Hermite/Basic.lean`, `RingTheory/Polynomial/ScaleRoots.lean`, `Analysis/Calculus/LocalExtr/
  Rolle.lean` (needs `Deriv/Comp.lean`, which Mathlib's Rolle file does not import — recorded in
  the docstring), `Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean`.
- **Import invariant kept.** `Score/RootMap.lean` imports `Convolution/RealRooted.lean` (Walsh)
  and `Convolution/Atoms.lean` (Fujie), never a `Statement.lean`. `Score/Transport.lean` does not
  need the real roots of `H_{n,σ}` (only the algebra of `heatOp`), so it does not import
  `HermiteRoots`.

## The routes

**Score (Def.lean).** All off-diagonal double sums `∑ i, ∑ j ∈ univ.erase i`; the swap
`(i, j) ↦ (j, i)` is `Finset.sum_comm'` with the side condition closed by `simp [eq_comm]`.
`sum_score`: the summand is antisymmetric, so `S = -S`. `inner_score_self`: `2⟨α, s(α)⟩ = ∑_{i≠j} 1`
by adding the sum to its swap and `field_simp` per pair; `Nat.cast_choose_two`.
`score_eq_derivative_ratio`: split `P_α = (X - αᵢ) Q` (`Finset.mul_prod_erase`), then
`P'(αᵢ) = Q(αᵢ)`, `P''(αᵢ) = 2Q'(αᵢ)`, and `Q'(αᵢ)/Q(αᵢ)` is the logarithmic derivative
(`derivative_prod_finset`).

**Information.** `entropyPower_eq_exp` is `Real.rpow_def_of_pos` + `Real.log_prod` (every factor
nonzero by injectivity); `entropyPower_eq_zero_iff` is `Real.rpow_eq_zero_iff_of_nonneg`;
`gapDisc_smul` is `Finset.prod_const` twice (exponent `(n-1)*n`); `entropyPower_smul` is
`Real.mul_rpow` + `Real.rpow_natCast` + `Real.rpow_mul`, with `|c|^(n(n-1))` since `n(n-1)` is
even only up to the sign bookkeeping.

**Heat operator (Hermite.lean).** Three operator identities carry the file: `derivative_heatOp`
(a polynomial in `∂` commutes with `∂`, hence with every `frozen m q`), the commutator
`heatOp_X_mul : heatOp (X p) = X heatOp p - σ ∂(heatOp p)` for `deg p ≤ 2n` (from Mathlib's
`iterate_derivative_mul_X` and `2k (-σ/2)^k/k! = -σ (-σ/2)^{k-1}/(k-1)!`), and
`coeff_heatOp_of_natDegree_le` (the operator does not touch coefficients in degrees
`≥ natDegree p`, so it preserves degree and leading coefficient). From the commutator:
`heatPoly_succ`, `derivative_heatPoly`, `heatPoly_ode`. Uniqueness `eq_heatPoly_of_ode`: a
solution of degree `< n` is zero by the triangular recursion `(m+2)(m+1) τ p_{m+2} = (m-n) p_m`,
formalized as `∀ j m, n ≤ m + j → coeff m = 0` by induction on `j`.
`conv_heatPoly` is `frozen_X_pow` + `heatOp_frozen` + `frozen_apply`: `p = 𝒟_p(∂) Xⁿ`, and
`heatOp` commutes with `𝒟_p(∂)`. **The semigroup law is proved by uniqueness, not through the
symbol** (the book planned a truncated-exponential product): `H_τ ⊞ H_σ = heatOp σ H_τ`, and
applying `heatOp σ` to the Hermite equation of `H_τ` with the commutator gives the equation
with parameter `τ + σ`. `heatOp_heatOp` (exponential law of the operator, for `deg ≤ 2n+1`) is
then deduced from the semigroup law and associativity, with `heatOp_eq_of_le` to move the
truncation index. `heatPoly_one`: Mathlib's `hermite n` mapped to `K` satisfies the equation
(`Polynomial.hermite_ode` over `ℤ`, transported by `derivative_map`), so it is `heatPoly n 1`.
`heatPoly_sq_eq_scaleRoots` (paper eq. (5)): `scaleRoots p c = c^n • p.comp (C c⁻¹ * X)`
(`ToMathlib`), the equation is carried along `X ↦ c⁻¹X` by `derivative_comp`, `mul_comp`,
`X_comp`, and `linear_combination (C c ^ n) * key + (…) * hC` with `hC : C c^2 C c⁻¹ C c⁻¹ = 1`
closes; `c = 0` by coefficients.

**Real roots (HermiteRoots.lean): the Gaussian–Rolle induction.** `heatPoly_succ` says
`d/dx (H_n(x) e^{-x²/2τ}) = -τ⁻¹ H_{n+1}(x) e^{-x²/2τ}`. Given `n ≥ 1` distinct real roots of
`H_n` (`s := roots.toFinset`, card `n`), Rolle between consecutive roots
(`exists_hasDerivAt_eq_zero`) and beyond the extreme ones (the half-line versions, with the
limits from `Polynomial.tendsto_eval_mul_exp_neg_mul_sq_cocompact` and
`atTop_le_cocompact`/`atBot_le_cocompact`) give roots of `H_{n+1}`;
`Finset.card_le_of_interleaved` on `t' = (t.erase c₋).erase c₊` gives `n ≤ #t' + 1 = #t - 1`,
so `#t ≥ n + 1 = natDegree`, and `simpleRooted_of_natDegree_le_card_roots_toFinset` (new, in
`Polynomial/RealRooted.lean`) closes. Base `H_1 = X` by hand. Mean and variance: Vieta
(`coeff_rootPoly_succ`, `two_mul_coeff_rootPoly`) against `coeff_heatPoly_succ/_add_two`.
Radial score: the equation at a root `hᵢ` gives `τ H''(hᵢ) = hᵢ H'(hᵢ)`, then
`score_eq_derivative_ratio`.

**Smooth roots (SmoothRoots.lean).** For each root `γᵢ` of `P y₀`, Mathlib's
`ContDiffAt.implicitFunction` (`Analysis/Calculus/ImplicitContDiff.lean`, for `f : E₁ × E₂ → F`)
at `(y₀, γᵢ)` for `f (y, x) = (P y).eval x`, which is `C^k` as the finite sum
`∑_{m ≤ n} (P y).coeff m · xᵐ` (`eval_eq_sum_range'`). The invertibility side condition:
`fderiv f (y₀,γᵢ) ∘L inr = smulRight 1 (P'(γᵢ))` by the chain rule with `hasFDerivAt_prodMk_right`
and uniqueness against `Polynomial.hasDerivAt`; `P'(γᵢ) ≠ 0` at a simple root
(`derivative_rootMultiplicity_of_root`, `rootMultiplicity_eq_zero_iff`); then
`ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h)` and `ContinuousLinearMap.isInvertible_equiv`.
The implicit functions `ψᵢ` are strictly increasing near `y₀` (`ContinuousAt.eventually_lt`,
`Filter.eventually_all` twice), are roots (`eventually_apply_implicitFunction`), hence exhaust
`(P y).roots` (`Multiset.le_iff_subset`, `Multiset.eq_of_le_of_card_le`, `card_roots'`), so `P y`
is simple-rooted and `sortedRoots n (P y) = ψ · y` by `sortedRoots_eq_of_monotone`. The derivative
`-(P'(γᵢ))⁻¹ • fderiv (fun y ↦ (P y).eval γᵢ) y₀` from `hasStrictFDerivAt_implicitFunction`,
`ContinuousLinearMap.inverse_equiv`, `unitsEquivAut_apply_symm`.

**Root map (RootMap.lean).** `contDiff_coeff_rootPoly` by induction on `n` through
`rootPoly_succ` (`coeff_X_mul`, `coeff_C_mul`, `contDiff_apply ℝ ℝ i`, `contDiff_pi`);
`contDiff_coeff_conv` from `coeff_conv` (`ContDiff.sum`, `.mul`, `.comp contDiff_fst/snd`);
`jacobian := fderiv ℝ (fun w ↦ rootMap w.1 w.2) (α, β)`; `hasFDerivAt_rootMap` from
`contDiffAt_sortedRoots` with `k = ω`; `jacobian_swap` and `jacobian_comp_perm_left` by the chain
rule along `ContinuousLinearEquiv.prodComm` and `(pi fun i ↦ proj (σ i)).prodMap id`, closed by
`HasFDerivAt.unique` and `rfl`.

**Transport (Transport.lean).** `hasDerivAt_eval_heatOp`: `∂_σ (heatOp (n+1) σ p)(x)|₀ = -p''(x)/2`
as the sum of the termwise derivatives (`HasDerivAt.sum`, which at this Mathlib version returns
a `Finset`-sum of functions — `Finset.sum_fn` converts), only the `k = 1` term surviving at
`σ = 0` (`Finset.sum_eq_single 1`). `hasDerivAt_heatFlow` is `hasDerivAt_sortedRoots` for the
family `σ ↦ heatOp n σ (rootPoly r)` (coefficients polynomial in `σ`, degree `n` always,
simple at `0` by `simpleRooted_rootPoly_iff`), combined with `score_eq_derivative_ratio`; the
case `n = 0` is `Subsingleton.elim`. `rootMap_heatFlow_left`: `Ω(heatFlow α σ, β) = heatFlow γ σ`
from `(P_α ⊞ H_σ) ⊞ P_β = (P_α ⊞ P_β) ⊞ H_σ` (`conv_heatPoly`, `conv_assoc`, `conv_comm`), valid
while `heatOp σ P_α` is simple-rooted (`eventually_simpleRooted_heatOp`). Then the chain rule
`HasFDerivAt.comp_hasDerivAt_of_eq` for `Ω ∘ (σ ↦ (heatFlow α σ, β))`, `congr_of_eventuallyEq`,
and `HasDerivAt.unique`.

## Dead ends and decisions

- **`heatPoly_eq_dilate` as planned (with `dilate` and `Real.sqrt`) was not written**: the
  dilation is Mathlib's `scaleRoots` (CLAUDE.md), and the parameter `c²` makes the identity
  hold for every `c` with no square root (`heatPoly_sq_eq_scaleRoots`); the paper's form with
  `√τ` is the one-line corollary `heatPoly_eq_scaleRoots_sqrt` over `ℝ`. Its proof needed
  `scaleRoots` as a composition, which Mathlib lacks (`Polynomial.scaleRoots_eq_smul_comp`,
  `ToMathlib`, via `comp_C_mul_X_coeff` and `coeff_scaleRoots`).
- **The semigroup law through the symbol** (book plan) was replaced by the uniqueness route
  before writing any Lean: the symbol of `H_{n,σ}` is a truncated `exp(-σz²/2)`, whose product
  formula needs either a parity-split of antidiagonal sums or `PowerSeries.exp` with `trunc`,
  `rescale` and `expand`; uniqueness needs only the commutator, which was already needed for the
  Hermite equation. The book's §4.3.2 now presents the route written and keeps the symbol route
  as a remark.
- **Real-rootedness of `Heₙ` from the Rodrigues formula** (book plan, via Mathlib's
  `hermite_eq_deriv_gaussian`) was replaced by the same Rolle argument run on `H_{n,τ}` for every
  `τ > 0` directly: `heatPoly_succ` is the recursion the argument needs, and no dilation of
  `Heₙ` is then required to reach `H_{n,τ}`.
- **Rolle at infinity is not in Mathlib** (`exists_hasDerivAt_eq_zero'` needs finite endpoints);
  proved by the extremum argument (`IsCompact.exists_isMaxOn`, `IsMaxOn.isLocalMax`,
  `IsLocalMax.hasDerivAt_eq_zero`, a `wlog` on the sign), the `-∞` version by `x ↦ -x`.
  Attempted first with `.comp` dot notation, which resolved to `HasFDerivAtFilter.comp` because
  `Deriv/Comp.lean` is not imported by Mathlib's Rolle file; `HasDerivAt.comp` takes the point
  explicitly.
- **The velocity of the heat flow for unsorted `r`** is false as the book stated it
  (`heatFlow r 0 ≠ r`); the hypothesis became `StrictMono r`, and the transport theorem absorbs
  the sorting through the permutation covariance of `J`, which the book had not planned and
  which cost one chain-rule lemma each for the swap and the permutation.
- **`convert … using 1` on `HasDerivAt` goals** with `Pi`- or product-valued functions leaves an
  unprovable instance goal (`Real.instAddCommGroup = …`); `HasDerivAt.congr_deriv` +
  `funext` is the robust form (met by three of the four workers independently).
- **Concurrency.** The four workers built only their own modules by name (never plain
  `lake build`), never edited shared files (the three `Polynomial/` lemmas they all needed were
  added and built by the main session before they started, and the library roots were wired
  afterwards); no build conflicts occurred.

## Mathlib names confirmed (pinned v4.33.1)

Analysis: `ContDiffAt.implicitFunction` with `implicitFunction_apply_self`,
`eventually_apply_implicitFunction`, `contDiffAt_implicitFunction`,
`hasStrictFDerivAt_implicitFunction` (`ImplicitContDiff.lean`; `n : ℕ∞ω`, hypothesis `n ≠ 0`);
`ContDiffAt.hasStrictFDerivAt`/`.differentiableAt` (both now take `n ≠ 0`, not `1 ≤ n`);
`ContDiffAt.sum`, `ContDiff.sum`, `ContDiff.div_const`, `contDiffAt_pi`, `contDiff_pi`,
`contDiff_apply 𝕜 E i` (explicit `𝕜 E`), `contDiffAt_fst/snd`, `ContDiffAt.comp x`,
`ContDiffAt.congr_of_eventuallyEq`, `HasFDerivAt.congr_of_eventuallyEq`, `HasFDerivAt.congr_fderiv`,
`HasDerivAt.congr_deriv`, `hasFDerivAt_pi`, `hasFDerivAt_prodMk_left/right`,
`HasFDerivAt.hasDerivAt`, `HasFDerivAt.comp_hasDerivAt_of_eq` (explicit point),
`HasDerivAt.prodMk`, `HasDerivAt.sum` (returns `HasDerivAt (∑ i ∈ u, A i) …`, a sum of
functions; `Finset.sum_fn`), `HasDerivAt.pow/.mul_const/.div_const/.neg/.exp/.const_mul`,
`HasDerivAt.comp x` (explicit point; in `Deriv/Comp.lean`), `HasDerivAt.unique`,
`Polynomial.hasDerivAt`, `fderiv_eq_smul_deriv` (no `fderiv_deriv`),
`ContinuousLinearEquiv.unitsEquivAut_apply/_apply_symm`, `ContinuousLinearMap.isInvertible_equiv`,
`ContinuousLinearMap.inverse_equiv`, `ContinuousLinearEquiv.prodComm`,
`ContinuousLinearMap.prodMap/pi/proj`, `ContinuousAt.eventually_lt`, `Filter.eventually_all`,
`IsCompact.exists_isMaxOn`, `IsMaxOn.isLocalMax`, `IsLocalMax.hasDerivAt_eq_zero`,
`exists_hasDerivAt_eq_zero`, `tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact`,
`tendsto_zero_iff_abs_tendsto_zero`, `tendsto_finsetSum` (not `tendsto_finset_sum`),
`atTop_le_cocompact`, `atBot_le_cocompact`, `Tendsto.mono_left`, `Real.rpow_def_of_pos`,
`Real.rpow_eq_zero_iff_of_nonneg`, `Real.mul_rpow`, `Real.rpow_natCast`, `Real.rpow_mul`,
`Real.log_prod`, `Real.log_abs`, `Real.sq_sqrt`, `WithTop.top_ne_zero` (`ω ≠ 0` closes by `simp`),
`Tuple.sort`, `Tuple.monotone_sort`, `Monotone.strictMono_of_injective`.
Algebra: `Finset.sum_comm'`, `Finset.sum_equiv`/`prod_equiv`, `Fintype.sum_equiv`,
`Finset.mul_prod_erase`, `derivative_prod_finset`, `Nat.cast_choose_two`, `Nat.choose_pos`,
`iterate_derivative_mul_X` (all `n`; so `iterate_derivative_X_mul_succ` of `ToMathlib` was not
needed here), `coeff_iterate_derivative` (nsmul/`descFactorial` form), `derivative_map`,
`natDegree_map_eq_of_injective`, `RingHom.injective_int`, `Polynomial.Monic.map` (needs
`import Mathlib.Algebra.Polynomial.Monic`), `degree_sub_lt_left`,
`natDegree_eq_of_le_of_coeff_ne_zero`, `Nat.le_induction`, `Nat.cast_smul_eq_nsmul`,
`comp_C_mul_X_coeff`, `coeff_scaleRoots`, `natDegree_scaleRoots`, `monic_scaleRoots_iff`,
`derivative_comp`, `derivative_C_mul`, `C_comp`, `Finset.card_le_of_interleaved`,
`Finset.card_pair`, `Multiset.toFinset_card_eq_card_iff_nodup`, `Multiset.le_iff_subset`,
`Multiset.eq_of_le_of_card_le`, `mem_roots'`, `derivative_rootMultiplicity_of_root`,
`rootMultiplicity_eq_zero_iff`, `derivative_eq_zero` (`natDegree_eq_zero_of_derivative_eq_zero`
is deprecated), `Splits.of_natDegree_le_one`, `Splits.X_pow`.

Missing: `Polynomial.contDiff` for a *family* (joint smoothness in coefficients and point) —
built by hand; Rolle on a half-line; polynomial × Gaussian → 0; `scaleRoots` as a composition;
Appell/ODE for `hermite`; an off-diagonal sum-swap lemma (one line from `Finset.sum_comm'`, not
worth a name).

## Lean pitfalls met

- `by_cases! h : ∀ x ∈ s, …` (Mathlib) pushes the negation of the hypothesis.
- `rintro rfl` on `c ≠ b` with `b` a `set` variable substituted the wrong way; `intro h; rw [h] at`.
- `∑ i, ∑ j ∈ univ.erase i, (1 : ℝ)` leaves a stuck `Fintype ?m`: annotate the outer binder.
- `simp [score]` on `score (fun x ↦ α x + a) i` makes no progress; `simp only [score_apply, …]`.
- `simp` with `score` in a `calc` step silently turned `∑ j ∈ univ.erase i` into `∑ j` (the
  diagonal term is `0`); `rw [two_mul]; simp only [score_apply, mul_sum]` instead.
- `positivity` cannot see `(n : ℝ) - 1 ≠ 0` from `2 ≤ n`; give `(by linarith : (0:ℝ) < n - 1).ne'`
  and both `(n:ℝ) ≠ 0`, `(n:ℝ) - 1 ≠ 0` to `field_simp` separately.
- `Finset.sum_const` over `univ.erase i` produces `n • (n - 1) • c` with a `ℕ` subtraction:
  `nsmul_eq_mul`, `Nat.cast_sub`.
- `push Not` on `¬ Function.Injective α` needs `rw [Function.Injective]` first.
- `ext p : 1` on a `LinearMap` equality goes through `monomial`; use `LinearMap.ext fun p ↦ _`.
- `hermite_monic n` elaborates with type `leadingCoeff = 1`, so `(hermite_monic n).map` does not
  resolve; `Monic.map f (hermite_monic n)` does.
- `heatOp_eq_of_le` must be used with `←` to enlarge the truncation index.
- `HasFDerivAt.comp` cannot unify `?g ∘ ?f` with a beta-reduced lambda given as expected type:
  state the composition syntactically (`(fun w ↦ …) ∘ fun σ ↦ …`) — otherwise a `whnf` timeout
  (`Score/Transport.lean`, `jacobian_score_left_of_strictMono`).
- After `HasDerivAt.pow` the function contains `(id ^ 2) x`; `simp only [Pi.pow_apply, id_eq]`
  before `field_simp`, and `generalize` the `exp` factor first or `field_simp; ring` fails.
- `open Set` and `open Finset` together make `mem_Iio`, `mem_Ioi`, `card_le_card` ambiguous.
- Subscripts `₊`/`₋` are not identifier characters.
- `𝔼` needs `open scoped BigOperators`.
- The automatic `[CompleteSpace E]`/`[CharZero K]` section variables trigger the
  unused-variable linter: `omit … in`.
- A `1` whose type is only fixed through an implicit `K` elaborates as `ℕ`
  (`heatPoly_monic (K := K) i 1`).

## Book

Chapter 4: every box (`ms:score` … `ms:transport`, eleven boxes) updated to the Lean statements
as written and marked done with this record; prose updated where the route changed (§4.1.2,
§4.1.3, §4.2.1 leannote, §4.2.2, §4.3.1, §4.3.2, §4.3.3, §4.4.1 leannote, §4.4.2). Box files:
`ms:hermite-ode`, `ms:heatpoly-props`, `ms:roots-smooth` now name two files. `\deps` lines
changed: `ms:score` (imports), `ms:hermite-ode` (now depends on `ms:heatop`, `ms:heatpoly-props`),
`ms:heatop` (no longer on `ms:hermite-ode`), `ms:roots-smooth` (adds `ms:conv-realrooted`,
`ms:conv-atoms`), `ms:heatpoly-props` (drops `ms:hermite-ode`), `ms:transport` (adds
`ms:heatop`, `ms:conv-atoms`; drops `ms:heatpoly-props`). Figure 1.1 groups the chapter in three
nodes whose arrows are unchanged. Chapter 2 §2.1.4: `ms:tomathlib` listing and status extended
with the five new lemmas. Chapter 8 §8.1.2: `eq_hermiteR_of_ode` → `eq_heatPoly_of_ode`.
Appendix A.1.2 (stage 2 done), A.1.3 (file tables: seven new rows), A.2.1 (status). `make`
succeeds; `check-listings` and `check-glyphs` pass.

## CLAUDE.md

Status line (chapters 2–4 done, next chapter 5 and the Helton–Vinnikov wiring), the non-obvious
routes of this session, lia census (162), new pitfalls, ToMathlib's eight modules.

## Files changed (uncommitted, per CLAUDE.md)

New: `FiniteFreeCurves/Polynomial/SmoothRoots.lean`, `FiniteFreeCurves/Score/{Def,Information,
Hermite,HermiteRoots,RootMap,Transport}.lean`, `ToMathlib/Analysis/Calculus/LocalExtr/Rolle.lean`,
`ToMathlib/Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean`,
`ToMathlib/RingTheory/Polynomial/{Hermite/Basic,ScaleRoots}.lean`, this record.
Edited: `FiniteFreeCurves.lean`, `ToMathlib.lean`, `FiniteFreeCurves/Polynomial/{RootVector,
RealRooted}.lean`, `CLAUDE.md`, 16 files under `papers/`. No open `sorry`. No commits.

## Follow-up prompt — code review of the session's changes

> /code-review xhigh --fix Please run the usual code review.

A review pass (effort `xhigh`, fixes applied to the working tree) over everything this session
had changed: the six `Score/` modules, `Polynomial/SmoothRoots.lean`, the three new `ToMathlib/`
modules, the two edited foundation files, both library roots, and the 16 `papers/` files.
Twelve findings, of which five were mechanical enough to fix in place.

### Fixed

- `ToMathlib.lean` was missing `public import ToMathlib.RingTheory.Polynomial.ScaleRoots`, so
  that module was outside its own library target and only elaborated as a side effect of
  `Score/Hermite.lean` importing it — exactly the silent failure the root-module rule exists to
  prevent. Import added.
- Appendix A.1.3's `ToMathlib/` file table was missing the `ScaleRoots.lean` row (seven rows
  against the eight modules the prose claims). Row added.
- The lemma counts in `ms:tomathlib` (§2.1.4) and in the A.2.1 status table were stale: the
  library now holds **thirteen** lemmas in eight modules, of which **six** were added this
  session (the sixth, `Polynomial.tendsto_eval_mul_exp_neg_mul_sq_cocompact`, was listed but not
  counted). Both places corrected, and the `ms:tomathlib` prose now says "the first seven
  lemmas … in the first four modules".
- `ms:hermite-ode` (§4.3.1) named only two files although its own listing and status line place
  `simpleRooted_map_hermite` in `Score/HermiteRoots.lean`; the file argument now names all three,
  matching the sibling `ms:heatpoly-props` box.
- `ToMathlib/Analysis/Calculus/LocalExtr/Rolle.lean`: the hand-built
  `hneg : ∀ x, HasDerivAt (fun x ↦ -x) (-1) x` was Mathlib's `hasDerivAt_neg'`
  (`Mathlib/Analysis/Calculus/Deriv/Add.lean:302`), already in scope — dead weight in a module
  destined for upstreaming. Dropped.
- `Score/Def.lean`: `score_eq_derivative_ratio`'s `hQa0` repeated, verbatim, the proof term of
  `eval_derivative_rootPoly_ne_zero` ten lines above it; it now applies the named lemma.
- `Polynomial/SmoothRoots.lean`: `hne0` was a four-line ad-hoc contradiction typed as the
  confusing `Fin n → P y ≠ 0`; replaced by `Polynomial.ne_zero_of_natDegree_gt`.

### Left open (findings, not fixed — they need a design decision)

- `contDiffAt_eval_of_coeff` (`Polynomial/SmoothRoots.lean`) mentions only Mathlib objects
  (`Polynomial`, `ContDiffAt`) and by the `ToMathlib/` rule belongs there, in Mathlib's namespace.
  Not moved: there is no obvious existing Mathlib module for joint smoothness of polynomial
  evaluation, and the move needs a destination path, a decision on how far to generalize the base
  field, a book table row and a milestone-listing edit.
- The "a permutation reindexes `univ.erase i`" argument
  (`Finset.{sum,prod}_equiv σ (by simp [σ.injective.eq_iff]) fun _ _ ↦ rfl`) is copied three
  times: `Score/Def.lean:89`, `Score/Information.lean:207`, `:240`. One shared
  `ToMathlib/Algebra/BigOperators/` lemma about `Finset.erase` and `Equiv.Perm` would serve all
  of them and every off-diagonal quantity chapters 4 and 8 add later.
- `jacobian_swap` and `jacobian_comp_perm_left` (`Score/RootMap.lean`) are two copies of one
  seven-line skeleton; the underlying fact is "if a continuous linear `T` satisfies `Ω ∘ T = Ω`
  then `J(T w₀) ∘ T = J w₀`", which would also give `jacobian_comp_perm_right` (needed to mirror
  `jacobian_score_right`) for free.
  Both of these add exported declarations to a chapter the book already marks done, so they would
  have to move the milestone boxes in the same session.
- `Score/Def.lean:117`: `hP''` feeds a bare non-terminal `simp` into `ring` — the only
  non-terminal `simp` in the new code. A Mathlib bump that changes the default simp set would
  break it at `ring` rather than at the step that moved.
- `ms:tomathlib`'s `\statusdone` record argument still names only `records/20260917_053415`
  although the box now describes two sessions; `\statusdone` takes a single `\file{}` (a `\path`)
  and no other box passes two records, so the shape is the user's call. The A.2.1 status table
  already lists both records, so the two disagree.

### Verification after the fixes

`lake build` clean (3221 jobs, no warnings, no `sorry`); the thirteen new or changed modules
re-checked individually with `lake env lean`; arithmetic census unchanged (lia 162, omega 0,
grind 0); `make` in `papers/` produces the 138-page PDF with `check-listings` and `check-glyphs`
both passing and no undefined references. No new or removed files, so the list above still holds.
No commits.

## Follow-up prompt — the five findings left open by the review

> Please fix the remaining five findings too.

All five are now done; nothing from the review is left open.

### `contDiffAt_eval_of_coeff` moved to `ToMathlib/`

Destination `ToMathlib/Analysis/Calculus/ContDiff/Polynomial.lean`, mirroring
`Mathlib/Analysis/Calculus/ContDiff/Polynomial.lean` ("Higher smoothness of polynomials", whose
only inhabitant is `contDiff_aeval` — a single polynomial with fixed coefficients, of which this
is the parametrised version). Generalized from `ℝ` to the weakest typeclass the proof supports:
a nontrivially normed field `𝕜`, a normed space `E` over it, and a normed ring `𝔸` that is a
normed algebra over `𝕜`, since `Polynomial.eval_eq_sum_range'` only wants a semiring and
`ContDiffAt.mul`/`.pow` are stated over `[NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]`. The degree bound
is now `d` and the smoothness index `n`, Mathlib's convention in those files.
Checked, and recorded in the module docstring: the destination already reaches everything the
proof uses — `eval_eq_sum_range'` through `Mathlib.Algebra.Polynomial.Eval.Degree`, and
`ContDiffAt.sum`/`.mul`/`.pow` and `contDiffAt_fst`/`contDiffAt_snd` through
`Mathlib.Analysis.Calculus.ContDiff.Operations` — so unlike the Rolle module this one would cost
the merge no new import.

### One reindexing lemma instead of three copies

`ToMathlib/Algebra/BigOperators/Group/Finset/Basic.lean`:

```lean
@[to_additive]
theorem Equiv.prod_comp_erase {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [CommMonoid M] (e : ι ≃ κ) (i : ι) (g : κ → M) :
    ∏ j ∈ univ.erase i, g (e j) = ∏ j ∈ univ.erase (e i), g j :=
  Finset.prod_equiv e (by simp [e.injective.eq_iff]) fun _ _ ↦ rfl
```

It is the `erase` analogue of Mathlib's `Equiv.prod_comp` (`Finset/Defs.lean:750`), and the
destination is the file that holds the `erase` product lemmas (`Finset.mul_prod_erase`,
`Finset/Basic.lean:741`) and imports `Defs`, so again no new import. `to_additive` gives
`Equiv.sum_comp_erase`. The three call sites — `score_comp_perm` (`Score/Def.lean`),
`gapDisc_comp_perm` and `entropy_comp_perm` (`Score/Information.lean`) — are each now one
`exact` naming the summand, e.g. `Equiv.sum_comp_erase σ i fun j ↦ (α (σ i) - α j)⁻¹`. Both
modules import the new one explicitly rather than through `Score/Def.lean`, so neither depends
on a side-effect import (the failure this session's review found in `ToMathlib.lean`).

### One chain-rule argument instead of two copies, and the third symmetry for free

`Score/RootMap.lean` now has the fact itself, stated once:

```lean
theorem jacobian_comp_of_rootMap_comp {α β : Fin n → ℝ}
    (T : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ))
    (hT : ∀ w : (Fin n → ℝ) × (Fin n → ℝ), rootMap (T w).1 (T w).2 = rootMap w.1 w.2)
    (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β))
    (h' : SimpleRooted (rootPoly (T (α, β)).1 ⊞[n] rootPoly (T (α, β)).2))
    (w : (Fin n → ℝ) × (Fin n → ℝ)) :
    jacobian (T (α, β)).1 (T (α, β)).2 (T w) = jacobian α β w
```

`h'` cannot be derived from `h` and `hT`: `hT` is about the root *map*, `SimpleRooted` about the
polynomial, so the caller supplies it (one `rwa` in each case). `jacobian_swap` (`T` =
`ContinuousLinearEquiv.prodComm`, `.symm` at the end since `prodComm (α, β) = (β, α)`),
`jacobian_comp_perm_left` and the new `jacobian_comp_perm_right` are one application each. The
permutation `T` is named: `compPerm σ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)` with
`compPerm_apply : compPerm σ u = u ∘ σ` (`rfl`), used by both perm corollaries. Each `h'` is
passed as a `show … by rwa [...]`, which keeps the `rw` on the readable form of the goal rather
than on `T (α, β)`. Signatures of the two existing lemmas are unchanged, so `Score/Transport.lean`
needed no edit.

### The non-terminal `simp`

`Score/Def.lean`, `score_eq_derivative_ratio`, the `hP''` step: `simp?` gave the set, so it is now
`simp only [derivative_sub, derivative_X, derivative_C, sub_zero, derivative_one, zero_mul,
one_mul, zero_add, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, add_zero]` before the
`ring`. Every `simp` in the chapter-4 modules is again either terminal or explicit.

### The `\statusdone` record field

`papers/preamble.tex` gains a sibling macro, since `\statusdone`'s second argument is a `\file`
(a `\path`) and cannot hold a list:

```tex
\newcommand{\statusdonesessions}[2]{\textcolor{leangreen}{\textbf{Status:} done --- #1; sessions #2}}
```

The caller writes the records out (`\file{...}, \file{...}`), the same shape the A.2.1 status
table already uses. `ms:tomathlib` is the one box that uses it, with both of its sessions.

## Book (follow-up)

`ms:tomathlib` (§2.1.4): the two new lemmas added to the listing (the `Equiv` one after
`end Polynomial`, so "the first seven lemmas … the first four modules" of the status line stays
true), the status line extended with what the review pass added and switched to
`\statusdonesessions`. `ms:roots-smooth` (§4.4.1): `jacobian_comp_of_rootMap_comp` added to the
listing above `jacobian_comp_perm_left`; status line extended with `compPerm`,
`jacobian_comp_perm_right` and the move of the evaluation lemma to `ToMathlib/`. Appendix A.1.3:
two new rows in the `ToMathlib/` table. A.2.1: "ten modules, fifteen lemmas". The A.1.3 table
already overflows the text block (it is set `ll` and its widest row is the
`PoissonSummation.lean` one); the new rows were measured against it — a first draft of the
`ContDiff/Polynomial.lean` row made the overfull box 57pt worse, so its content column was
shortened until the overfull was back to the previous 204.01pt exactly.

## Verification (follow-up)

`lake build` clean, 3224 jobs, no warnings, no `sorry`; `ToMathlib/` is ten modules and fifteen
lemmas; census unchanged (lia 162, omega 0, grind 0). `make` in `papers/`: 139 pages (the
ms:tomathlib listing grew by one page), `check-listings` (174 files) and `check-glyphs` both
pass, no undefined references, no missing characters. The `𝕜`/`𝔸` of the new listing are in a
Unicode block `\lstuniRanges` already covers.

New files beyond the list above: `ToMathlib/Algebra/BigOperators/Group/Finset/Basic.lean`,
`ToMathlib/Analysis/Calculus/ContDiff/Polynomial.lean`. Also edited: `papers/preamble.tex`.
CLAUDE.md's two `ToMathlib/` counts (eight modules) updated to ten. No commits.
