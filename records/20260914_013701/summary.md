# Session 2026-09-14 01:37:01 UTC — Chapter 2 of the book (foundations on polynomials)

## Prompt

> Let's work on Chapter 2.

(The session started with `/clear`; this is the first and only prompt.)

## State at start

- No Lean code beyond the template placeholder `FiniteFreeCurves/Basic.lean`.
- Book chapter 2 ("Polynomials and root vectors", `papers/chapter-2/`) with seven planned
  milestone boxes, all `\statusplanned`, across five planned files under
  `FiniteFreeCurves/Polynomial/`.
- Uncommitted changes from the previous session (`records/20260914_003817`, Unicode in
  listings) still in the working tree; left untouched.

## What was done

All seven milestones of Chapter 2 are proved. Five new modules, `lake build` completes with
**no errors, no warnings, no `sorry`**:

| File | Milestone(s) | Declarations |
|---|---|---|
| `Polynomial/RealRooted.lean` | 2.1 (`ms:realrooted`) | `RealRooted` (abbrev for `Splits`), `realRooted_iff_card_roots`, `SimpleRooted`, `RealRooted.card_roots`, `.mul`, `.of_mul_left`, `.of_mul_right` |
| `Polynomial/RootVector.lean` | 2.2 (`ms:rootpoly`), 2.3 (`ms:sortedroots`) | `rootPoly`, `rootPoly_monic`, `natDegree_rootPoly`, `roots_rootPoly`, `realRooted_rootPoly`, `simpleRooted_rootPoly_iff`, `eval_rootPoly`, `rootPoly_comp_perm`; `sortedRoots`, `sortedRoots_monotone`, `univ_val_map_sortedRoots`, `rootPoly_sortedRoots`, `sortedRoots_rootPoly`, `strictMono_sortedRoots_iff` |
| `Polynomial/Statistics.lean` | 2.4 (`ms:statistics`) | `mean`, `center`, `variance`, `card_mul_mean`, `sum_center`, `sum_sq_eq_sum_sq_center_add`, `variance_nonneg`, `variance_eq_zero_iff`, `mean_comp_perm`, `variance_comp_perm` |
| `Polynomial/Affine.lean` | 2.5 (`ms:affine`) | `translate`, `dilate`, `translate_rootPoly`, `dilate_rootPoly`, `dilate_dilate`, `dilate_one`, `translate_zero`, `mean_smul`, `variance_smul`, `mean_add_const`, `variance_add_const` |
| `Polynomial/Rolle.lean` | 2.6 (`ms:rolle`), 2.7 (`ms:deriv-roots`) | `RealRooted.derivative`, `RealRooted.iterate_derivative`, `RealRooted.rootMultiplicity_derivative_le_one`, `SimpleRooted.derivative`, `RealRooted.rootMultiplicity_iterate_derivative` |

Everything is in namespace `FiniteFree`. `FiniteFreeCurves.lean` now imports the five modules;
`FiniteFreeCurves/Basic.lean` is deleted (deleted in the working tree only, not staged).

### Statement changes relative to the book's plan (all mirrored in the book this session)

1. **`sortedRoots_monotone`** gained the hypothesis `n ≤ p.roots.card`. Without it the statement
   is false: roots `{1, 2}` with `n = 3` give the vector `(1, 2, 0)`, because of the zero
   padding.
2. **`strictMono_sortedRoots_iff`** lost the `p.Monic` hypothesis (unused; only the root count
   matters). `rootPoly_sortedRoots` keeps it (it is needed for the leading coefficient).
3. **`rootMultiplicity_derivative_of_not_root`** (planned: `= 1` under the extra hypothesis
   `(derivative p).IsRoot t`) became **`rootMultiplicity_derivative_le_one`** with conclusion
   `≤ 1` and no hypothesis on `t`. The planned version is false for a nonzero constant `p`:
   `derivative p = 0`, every `t` is a root of `0`, and `rootMultiplicity t 0 = 0 ≠ 1`.
4. **`dilate_dilate`** needs no `b ≠ 0`, `c ≠ 0`: `(b * c)⁻¹ = b⁻¹ * c⁻¹` holds unconditionally
   in Lean's `ℝ` (`mul_inv`, with `0⁻¹ = 0`).
5. `rootPoly_eq_of_perm` renamed **`rootPoly_comp_perm`**, matching `mean_comp_perm` and
   `variance_comp_perm`; `α` made explicit in the three `comp_perm` lemmas.
6. New helper lemmas not in the plan: `RealRooted.card_roots`, `RealRooted.of_mul_right`,
   `univ_val_map_sortedRoots` (the multiset of coordinates of the sorted vector is `p.roots`;
   the workhorse for the other sorted-roots lemmas), `card_mul_mean` (`n * mean ρ = ∑ ρ i`,
   valid for `n = 0` too), `dilate_one`, `translate_zero`, `mean_add_const [NeZero n]`.
7. **`SimpleRooted.derivative`** was planned via the strict Rolle theorem
   (`exists_deriv_eq_zero` on each gap). It is instead a two-line consequence of item 3 plus
   Mathlib's `derivative_rootMultiplicity_of_root`: a root of `p'` that is a simple root of `p`
   has multiplicity `1 - 1 = 0` in `p'`, and one that is not a root of `p` has multiplicity
   `≤ 1`. So milestone 2.6 now depends on 2.7 (same file, 2.7's lemma comes first); the
   `\deps` lines were adjusted. No change to the dependency figure (same theme).

### Proof of the counting lemma (`rootMultiplicity_derivative_le_one`)

The book's counting argument, formalized literally. With `S` = distinct roots of `p`,
`D` = distinct roots of `p'`, `n = card p.roots = natDegree p`, `k = #S`:

- `card p'.roots = ∑_{a ∈ D} count a` (`Multiset.toFinset_sum_count_eq`), split by
  `Finset.sum_filter_add_sum_filter_not` into `∑_{a ∈ S} + ∑_{a ∈ D \ S}` (the first sum
  extended from `D ∩ S` to `S` by `Finset.sum_subset`, extra terms being zero counts);
- inherited part `= n - k` via `derivative_rootMultiplicity_of_root` and
  `Finset.sum_tsub_distrib`;
- new part `≥ count t + #(D \ S) - 1` via `Finset.add_sum_erase` and
  `Finset.card_nsmul_le_sum`;
- Rolle: `k ≤ #(D \ S) + 1` is exactly Mathlib's
  `card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ`;
- `card p'.roots ≤ natDegree p' ≤ n - 1`, `k ≤ n`, `0 < n`, `0 < #(D \ S)`; `omega` closes.

`omega` initially failed because `set p' := derivative p` had been used and two later
hypotheses were introduced with `derivative p` spelled out, so the two were different atoms;
stating those hypotheses with `p'` fixed it.

### Book (`papers/`)

- `preamble.tex`: new `\statusdone{declarations}{records/...}` macro (green).
- Chapter 2: all seven boxes updated with the final signatures and `\statusdone`; prose added
  for items 1, 3, 4, 7 above; a `leannote` on the `RealRooted.derivative` namespace pitfall and
  one on the current `Multiset.sort` / `List.SortedLE` API; the Rolle subsection's paragraph
  about the planned strict-Rolle proof rewritten.
- Chapter 1 §0 status paragraph, Appendix A.1.3 (placeholder sentence), A.2.1 (status text and
  table) updated.
- `make`: 118 pages, 0 errors, 0 undefined references; `make check-listings` clean. Page with
  Milestone 2.7 rendered and inspected.

### Project configuration

- `lakefile.toml`: added `weak.linter.style.header = false`. The Mathlib standard linter set
  demands a Mathlib copyright/licence header on every file; the repository has no `LICENSE`
  file, so writing "Released under Apache 2.0 license as described in the file LICENSE" would
  be false. The user may prefer to add a licence and headers instead; then delete the line.
- `CLAUDE.md`: placeholder bullet replaced, pitfalls list and progress note extended.

## Mathlib facts found (pinned v4.33.1)

Confirmed by `#check` in a scratch file and by grep:

- `Multiset.sort (s : Multiset α) (r := (· ≤ ·)) [DecidableRel r] [IsTrans α r] [Std.Antisymm r]
  [Std.Total r]`: the relation is now an auto-param *after* the multiset. `Multiset.sort_eq`,
  `Multiset.length_sort`, `Multiset.pairwise_sort` (no `sort_sorted`), `Multiset.coe_sort`.
- `List.Sorted` **does not exist**; `List.SortedLE l := Monotone l.get`, with
  `List.sortedLE_iff_pairwise`, `List.Pairwise.sortedLE`, `Monotone.sortedLE_ofFn`,
  `List.Perm.eq_of_sortedLE`. `List.eq_of_perm_of_sorted`, `List.Sorted.rel_get_of_le`,
  `List.monotone_iff_ofFn_sorted` are gone.
- `Fin.univ_val_map : Finset.univ.val.map f = ↑(List.ofFn f)` (in
  `Mathlib/Data/Finset/BooleanAlgebra.lean`), `List.nodup_ofFn`, `List.ext_getElem`,
  `List.getElem_ofFn`, `List.getD_eq_getElem` (in `Mathlib/Data/List/GetD.lean`, must be
  imported), `List.getD_eq_getElem?_getD` (core), `List.getElem?_eq_getElem`.
- `Polynomial.Splits.mul`, `Splits.zero`, `splits_mul (hf₀ hg₀) : Splits (f*g) ↔ _ ∧ _`,
  `Splits.of_dvd`; **no** `Splits.of_mul_left/right` (defined in-project on `RealRooted`).
- `Polynomial.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ` (the `_diff_`
  name in older Mathlib is a deprecated alias), `card_roots_le_derivative`,
  `natDegree_derivative_le`, `derivative_of_natDegree_zero`,
  `derivative_rootMultiplicity_of_root [CharZero R]`, `rootMultiplicity_eq_zero`,
  `count_roots`, `C_leadingCoeff_mul_prod_multiset_X_sub_C`, `roots_multiset_prod_X_sub_C`,
  `Polynomial.prod_comp` (ambiguous with `Finset.prod_comp` under `open Polynomial Finset`,
  must be qualified), `natDegree_prod_of_monic`, `monic_prod_of_monic`, `eval_prod`.
- `Polynomial.natDegree_eq_zero_of_derivative_eq_zero` is deprecated in favour of
  `Polynomial.derivative_eq_zero : derivative p = 0 ↔ p.natDegree = 0`.
- `Multiset.toFinset_sum_count_eq`, `Multiset.toFinset_card_le`,
  `Multiset.one_le_count_iff_mem`, `Multiset.nodup_iff_count_le_one`, `Multiset.count_eq_zero`,
  `Multiset.coe_eq_coe`, `Multiset.coe_nodup`; `Finset.sum_tsub_distrib`,
  `Finset.card_nsmul_le_sum`, `Finset.add_sum_erase`, `Finset.sum_filter_add_sum_filter_not`,
  `Finset.sum_subset`, `Finset.sdiff_eq_filter`, `Finset.card_erase_of_mem`;
  `Equiv.sum_comp`, `Equiv.prod_comp`; `Monotone.strictMono_of_injective`.

## Dead ends

- Mathlib-style copyright headers: the header linter fires without them; disabled instead (see
  above).
- `import Mathlib.Algebra.Polynomial.Splits` alone does not know `ℝ` ("failed to synthesize
  Semiring ℝ"); `Mathlib.Data.Real.Basic` added.
- Bare `derivative` inside `theorem RealRooted.iterate_derivative` etc. resolved to the
  just-proved `RealRooted.derivative` (namespace of the declaration beats `open Polynomial`),
  giving "argument `p` has type `ℝ[X]` but is expected to have type `RealRooted ?m`". Fixed by
  writing `Polynomial.derivative` throughout `Rolle.lean`. A regex attempt to do this
  mechanically also rewrote docstrings and broke line lengths; the file was rewritten by hand.
- `set p' := derivative p` plus later `have h := lemma p` produced two different `omega` atoms
  (see above).

## Open `sorry`s

None anywhere in the repository.

## Files touched

- New: `FiniteFreeCurves/Polynomial/{RealRooted,RootVector,Statistics,Affine,Rolle}.lean`.
- Modified: `FiniteFreeCurves.lean` (root module), `lakefile.toml` (header linter),
  `CLAUDE.md`, `papers/preamble.tex`, `papers/chapter-1/section-0.tex`,
  `papers/chapter-2/section-{1,2,3}/subsection-*.tex` (7 boxes),
  `papers/chapter-A/section-1/subsection-3.tex`, `papers/chapter-A/section-2/subsection-1.tex`.
- Deleted (working tree, unstaged): `FiniteFreeCurves/Basic.lean`.
- Nothing committed (the user makes every commit).

## Suggested next step

Chapter 3 (the convolution): `Convolution/Def.lean` with the coefficient formula, notation
`⊞[n]`, bilinearity and commutativity (Milestone `ms:conv-def`), which everything downstream
uses. The pitfalls for it (antidiagonal name, notation precedences) are already recorded in
`records/20260912_082729`.
