# Session `records/20260921_033602` — Chapter 10 (paper Section 6, the tangent convolution)

## Prompt

> Now let's work on Chapter 10. Please take special care of the correctness of definitions and
> theorems along with code quality as the codebase is getting large.

## Result

Book chapter 10 — paper Section 6 — is fully formalized, in six new modules of
`FiniteFreeCurves/Tangent/` plus one new module of `FiniteFreeCurves/Convolution/`, and
**the whole chapter is unconditional**: `#print axioms` reports no `sorryAx` for any of its
declarations (it consumes Walsh and Fujie, both proved, and does not touch Helton–Vinnikov).
The package still has exactly one `sorry`, `HeltonVinnikov.classGroup_exists_pow_eq`.

New modules:

| file | content |
|---|---|
| `Convolution/Smooth.lean` | the coefficients of `rootPoly` and of `⊞[n]` are analytic in the data |
| `Tangent/Convolution.lean` | eq. (70)–(72): `block`, `blockPoly`, `tangentDegree`, `tangentPoly`, `tangentConst`, `outerPoly`, `rescaledPoly`, the identity |
| `Tangent/Simplicity.lean` | Lemma 6.2 |
| `Tangent/Branches.lean` | eq. (73): `IsBranchData`, `exists_isBranchData` |
| `Tangent/Discriminant.lean` | Proposition 6.3 |
| `Tangent/Information.lean` | Corollary 6.4 |
| `Tangent/Example.lean` | Example 6.5 |

Modules changed: `Convolution/Derivative.lean` (+`normIterDeriv` and the degree-reduction
identity), `Convolution/Covariance.lean` (+`comp_C_mul_X_conv`), `Polynomial/RootVector.lean`
(+2 lemmas), `Polynomial/SmoothRoots.lean` (refactored onto the new `ToMathlib` lemma),
`Score/RootMap.lean` and `Equality/EntropyConcavity.lean` (two smoothness lemmas moved out),
`ToMathlib/Analysis/Calculus/ContDiff/Polynomial.lean` (+2),
`ToMathlib/Algebra/Polynomial/RingDivision.lean` (+1), new
`ToMathlib/Analysis/Calculus/ImplicitFunction/Polynomial.lean`.

## The route, and how far it is from the paper's

### Theorem 6.1 is proved without the permutation formula

The paper proves eq. (72) by a double counting over the permutations of its Lemma 2.1 with
exactly `r` internal matches, with an averaging formula for `(r!/m!)U^{(m-r)}` over the
`r`-subsets of `I`. **None of that is formalized, and none of it is needed.** Two identities do
the whole job:

1. *Degree reduction.* `conv_succ` (paper eq. (65)) applied from degree `n` down to degree `m`,
   then — after `conv_comm` — from degree `m` down to degree `r`, gives
   `p ⊞[n] q = (m!k!)/(n!r!) • (normIterDeriv m r p ⊞[r] normIterDeriv k r q)` for `p`, `q` of
   degrees `≤ m`, `≤ k` with `m, k ≤ n ≤ m + k`
   (`conv_eq_smul_normIterDeriv_conv`, `Convolution/Derivative.lean`). This *is* paper eq. (70):
   `U ⊞[n] V = (m!k!)/(n!r!) Q`.
2. *Covariance under `x ↦ εx`.* Substituting `C ε * X` in both inputs multiplies the
   substitution in the output by `εⁿ` (`comp_C_mul_X_conv`, `Convolution/Covariance.lean`),
   straight from the coefficient formula, because `(n-i) + (n-j) = n + (n-i-j)`. Together with
   translation covariance (`taylor_conv_taylor`) and the splitting of each input into its block
   factor (which contributes one explicit `ε` per index of the block) and its outer factor, this
   gives `h_ε(a+b+εz) = ε^r (rescaledPoly ε)(z)` for `ε ≠ 0`, with
   `rescaledPoly ε = (U · Ǎ_ε) ⊞[n] (V · B̌_ε)` a polynomial family in `ε` defined at `ε = 0`
   as well, where the outer factors become constants and step 1 applies.

There is no `R(z, ε)` in the Lean statement: the remainder is
`(rescaledPoly ε - rescaledPoly 0)/ε`, and every use the paper makes of it is a statement about
the family at small `ε`, which the family provides. `rescaledPoly` is also the object the
implicit function theorem is applied to.

The book's planned `rescaled : MvPolynomial (Fin 2) ℝ` was dropped: a bivariate polynomial would
have to be evaluated back to a univariate one at every use.

The book's planned consistency check "Fujie (i) from eq. (72) at `u = v = 0`" was dropped as
well (it is a second proof of `rootMultiplicity_conv_add`, which is already proved directly).

### Lemma 6.2 needs no discriminant and no limit

The paper's hypothesis is that `Disc_x(h_ε)` is not identically zero in `ε`, and its last step is
"the discriminant vanishes on a punctured interval, hence identically". Blocks can only *grow*
with `ε`, never shrink, so the argument gives a repeated output root at
`a + b + ε(u₀+v₀)` at **every** parameter, not only at small ones
(`le_rootMultiplicity_conv_of_two_le_rootMultiplicity_tangentPoly`). The Lean hypothesis is
therefore a single simple fiber — what every application supplies — and no discriminant appears.
This also removes the book's worry about needing `Disc` as a polynomial in `ε`.

### Branches: one root at a time, because the degree drops

`rescaledPoly ε` has degree `n` for `ε ≠ 0` and degree `r` at `ε = 0`. So
`Polynomial/SmoothRoots.lean`, which asks for a *constant* degree precisely so that `n` continued
roots can be seen to exhaust the roots, does not apply. The single-root continuation was
extracted from the middle of its proof into
`ToMathlib/Analysis/Calculus/ImplicitFunction/Polynomial.lean`
(`Polynomial.exists_contDiffAt_isRoot`), and `SmoothRoots.lean` now uses it too (the file got
shorter).

The conclusion is a `structure IsBranchData α β u v x lam` with five fields: each `x i` is
`ContDiffAt ℝ ω` at `0`, starts at `sortedRoots n (P_α ⊞[n] P_β) i`, has derivative `lam i`, two
branches leaving the same root have different `lam`, and `∀ᶠ ε in 𝓝[≠] 0,
rootPoly (x · ε) = h_ε`. Design points:

* **no `z i` with `x i ε = γ i + ε z i ε`.** The consumers only need the limit of
  `(x i ε - x j ε)/ε` inside a cluster, which is the difference quotient of `x i - x j` at `0`
  and comes from `hasDerivAt` (`hasDerivAt_iff_tendsto_slope`). Producing such a `z i` for a
  *singleton* cluster would need Hadamard's lemma; a singleton cluster has no pair of branches to
  compare, so the question never arises.
* **the atom pair is chosen as a function of the root value, not of the index.** Two indices of
  one cluster then get the same tangent polynomial by construction, and **the paper's uniqueness
  argument for the atom pair (first paragraph of its §6.2) is needed nowhere.**
* **indexing inside a cluster** is by rank, `t i = #{j : j < i ∧ γ j = γ i}`, which is `< ρ` and
  injective on each cluster because `γ = sortedRoots` is sorted; the branch of `i` leaves along
  the `t i`-th root of `Q`. `sortedRoots_mk_eq` (new, `rfl`) says the entry does not depend on the
  declared length, which is what lets clusters of different sizes be indexed uniformly.

### Proposition 6.3 and Corollary 6.4: no `CollisionData`, and limits rather than germs

`M` and `D_*` are written as *single* products over the ordered pairs `(i, j)`, `i ≠ j`, of
output roots:

```
collisionPairs γ = ∑ i, #{j ∈ univ.erase i | γ i = γ j}
collisionConst γ lam = ∏ i, ∏ j ∈ univ.erase i, |if γ i = γ j then lam i - lam j else γ i - γ j|
```

That is the same number as the paper's `∑_ℓ r_ℓ(r_ℓ-1)` and
`∏_ℓ Disc(Q_ℓ) ∏_{ℓ<j}|c_ℓ-c_j|^{2r_ℓr_j}`, and it needs neither an enumeration of the clusters
nor the uniqueness of their atom pairs — so the book's planned `structure CollisionData` was
dropped. Likewise `collisionScore γ lam i = ∑_{j ≠ i, γ j = γ i} (lam i - lam j)⁻¹` and
`collisionFisher = 4/(n(n-1)²) ∑ (collisionScore i)²`.

The statements are `Tendsto … (𝓝[≠] 0) (𝓝 …)` rather than the paper's "extends real analytically
through zero". That is what the branch data supplies and what every consumer uses; the analytic
extension would need the same limits plus Hadamard-type smoothness of the quotients, and buys
nothing. `Even (collisionPairs γ)` is proved (swapping the ordered pairs) so that both the
`|ε|^M` form (which the logarithm wants) and the paper's `ε^M` form are available.

Paper eq. (80)'s second expression for `K`, weighted by `r_ℓ(r_ℓ-1)²/(n(n-1)²)`, is the first one
rewritten cluster by cluster; it is *not* a separate Lean statement, because it would need the
clusters enumerated and each reindexed by a `Fin r`, which is exactly the bookkeeping the
definitions above avoid. `K > 0` is the radial identity of paper eq. (51) restricted to the
clusters: pairing `(i,j)` with `(j,i)` gives `∑ᵢ λᵢ s_loc(λ)ᵢ = M/2` (`sum_mul_collisionScore`).
That is not a corollary of `inner_score_self` — a cluster is a subset of `Fin n`, not a `Fin r` —
but the same three-line pairing.

## Code quality work done in passing

* `Polynomial.exists_contDiffAt_isRoot` extracted from `Polynomial/SmoothRoots.lean` into
  `ToMathlib/`; `SmoothRoots.lean` now calls it (and its "a simple root is not a root of the
  derivative" step is now Mathlib's `one_lt_rootMultiplicity_iff_isRoot` read backwards, four
  lines instead of nine).
* `contDiff_coeff_rootPoly` and `contDiff_coeff_conv` moved out of `Score/RootMap.lean` into the
  new `Convolution/Smooth.lean`, and `contDiff_coeff_conv` **generalized** to an arbitrary pair of
  families over an arbitrary parameter space (the root-map version is now the corollary
  `contDiff_coeff_rootPoly_conv`). `Tangent/Convolution.lean` needs the general form.
* `Polynomial.contDiff_coeff_mul` / `contDiff_coeff_prod` and `Polynomial.rootMultiplicity_smul`
  added to `ToMathlib/`: all three are about Mathlib's objects only.
* `rootPoly_eq_of_injective_isRoot` added to `Polynomial/RootVector.lean` (a monic degree-`n`
  polynomial with `n` distinct roots is `P_α`), which is the only place the branch count is made.
* `IsBranchData.eventually_injective`, `.eventually_sortedRoots_eq`,
  `.eventually_injective_sortedRoots`, `.tendsto_sub_div` and `.tendsto_sub` factored out of the
  three consumers that needed them; the separation argument is a standalone lemma
  (`eventually_injective_of_hasDerivAt`) used both inside the construction and as the projection,
  so the construction no longer proves it inline.

Every declaration added is used, except `exists_isBranchData_of_simpleRooted`, which is the
interface chapter 11 will consume.

## Open `sorry`s

None in this chapter. The package's only `sorry` is unchanged:
`HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean`, Hanselka's
Theorem 4.1).

## Dead ends and things that cost time

* **`ring` cannot see a fraction under `Polynomial.C`.** Example 6.5's eq. (81) has the constant
  `C (14/3 * ε^2)`; `map_ofNat` handles `C 2`, `C 4`, `C 5`, but `C (14/3)` stays an atom, and
  `linear_combination` would need division by numerals inside `ℝ[X]`. Four attempts failed
  (`ring` with `map_mul`/`map_pow`; `module` after converting every `C a * p` to `a • p`;
  `norm_num`; a `linear_combination` with `6 * C (1/6) = 1`). What works is
  **`Polynomial.funext`**: check the identity pointwise, where `C (14/3)` becomes the real number
  `14/3`. Recorded in the book as a `leannote`.
* **`map_pow` fires before `derivative_C`.** A full `simp` turns `C (ε^2)` into `C ε ^ 2`, after
  which `derivative_C` and `coeff_C` no longer apply and the goal fills with
  `derivative (C ε ^ 2)` and `(C ε ^ 2).coeff 2`. The derivative and coefficient lemmas have to be
  applied in a `simp only` *first*, and only then `Polynomial.funext` and the full `simp`.
* **`λ` is not a legal Lean identifier** (CLAUDE.md warned; it still cost a compile round:
  `hλsimple` etc. give "unexpected token 'λ'").
* `set` folds only what is in the context *at the time*. Terms created later — by `obtain`, by
  `refine` from a structure's fields — are not folded, so `lia` sees two atoms for the same thing.
  Fixed by doing the `set`s after the `obtain`s, by `have hx0 : ∀ k, x k 0 = γ k := hb.apply_zero`
  (accepted by defeq), and by `tangentPoly_eq : … = … := rfl` to fold a `def` back.
* `rw [show (0 : ℝ) = 0 * c from …]` rewrote the `0` of `𝓝[≠] 0` as well; state the `Tendsto` with
  the un-normalized limit in a `have` and `simpa` instead.
* `Tendsto (f i j)` is eta-reduced, so `simp only [hf]` with `hf : ∀ i j ε, f i j ε = …` does not
  fire on it; use `Tendsto.congr (fun ε ↦ (hf i j ε).symm)`.
* `Finset.sum_comm'` needs its target fixed (a `calc` step), not just a `rw`.
* `{k | γ k = γ i}` in a `show … ⊆ …` position elaborates as a **`Set`** (CLAUDE.md's known trap);
  `Finset.one_lt_card.2 ⟨i, _, j, _, hij⟩` avoids needing the subset at all.
* A name clash: `FiniteFree.conv_example` already existed in `Contraction/Mixing.lean`, so
  Example 6.5's declarations are `…_doubleCollision`.
* **A sixth silent failure mode of the book**: `\ref{…}` inside an `lstlisting` is typeset
  literally (`/-- Eq. (\ref{eq:conv-reduce}) … -/` appears verbatim in the PDF). Neither
  `make check-listings`, `make check-glyphs` nor `make check-overflow` sees it; it was found by
  rendering the page. The book's first draft had the same in the milestone this session rewrote.

## Mathlib lemmas searched for

Found and used: `Polynomial.one_lt_rootMultiplicity_iff_isRoot`, `Polynomial.rootMultiplicity_mul`,
`Polynomial.rootMultiplicity_C`, `Polynomial.natDegree_iterate_derivative`,
`Polynomial.coeff_iterate_derivative`, `Nat.factorial_mul_descFactorial`,
`Polynomial.comp_C_mul_X_coeff`, `Polynomial.funext`, `Polynomial.Splits.prod`,
`Polynomial.Splits.X_sub_C`, `Polynomial.Splits.C_mul`, `Polynomial.iterate_derivative_smul`,
`ContDiffAt.implicitFunction` and friends, `hasDerivAt_iff_tendsto_slope`, `slope_def_field`,
`tendsto_finsetProd`, `tendsto_finsetSum`, `Filter.Tendsto.inv₀`, `Filter.Tendsto.eventually_ne`,
`Finset.prod_mul_prod_compl`, `Finset.prod_filter`, `Finset.prod_pow_eq_pow_sum`,
`Finset.one_lt_card`, `Finset.ssubset_iff_of_subset`, `Finset.card_filter`,
`Finset.sum_eq_zero_iff`, `Even.pow_abs`, `Real.log_div`, `Real.log_pow`,
`Real.rpow_def_of_pos`, `Fintype.one_lt_card_iff_nontrivial`, `Polynomial.funext`,
`compute_degree`, `fin_cases`.

Searched for and **not** found (so written by hand): a single-root implicit function theorem for
polynomials (now `ToMathlib`), "the coefficients of a product of polynomial families are `C^k`"
(now `ToMathlib`), "a nonzero scalar does not move a root multiplicity" (now `ToMathlib`),
`Finset.sum_pos_iff_exists_pos` (does not exist; `Nat.pos_iff_ne_zero` + `Finset.sum_eq_zero_iff`),
and any form of the discriminant of a polynomial as a polynomial in its coefficients (still the
`discr` bridge the book defers).

## Book

Chapter 10 was rewritten to describe what was actually formalized: the section preamble now says
that the permutation proof is not the one used, §10.1.1 states the degree-reduction identity as
eq. (10.1) and drops the averaging formula, §10.1.2 gives the two-identity proof, §10.1.3 gets
the `IsBranchData` interface and the three paragraphs on the construction, §10.1.4 records that
Lemma 6.2 needs no discriminant, and §10.2.1–10.2.3 replace `CollisionData` by the two
pair-products and the paper's germs by limits. All six milestone boxes are green. Appendix A.1.1
(statement map), A.1.3 (file tables, with the three new files and `Convolution/Smooth.lean`) and
A.2.1 (status), and the `ToMathlib` census of chapter 2, are updated. `make` passes all three
guards and the changed pages were rendered and read.
