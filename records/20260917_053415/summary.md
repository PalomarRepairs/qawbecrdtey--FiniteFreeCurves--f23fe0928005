# Session 20260917_053415 — code review of the working tree, Mathlib-standards pass

## Prompts

> `/code-review xhigh --fix` Please run the usual code review. Especially, check if the current
> state of proofs follow well the mathlib standards.

No new mathematics. The session reviews the same uncommitted working tree as
`records/20260915_053916` and `records/20260915_145524` (book chapter 3 / `Convolution/`), with
the emphasis the prompt asked for: whether the statements and proofs meet Mathlib's conventions.
The review ran at effort `xhigh` in a subagent; the findings below are its output, the fixes were
applied to the working tree, and the last two items were added by the main session on checking the
subagent's work.

## Outcome

`lake build` clean (2917 jobs, no warnings, no `sorry`). Arithmetic census unchanged:
lia 127 / omega 0 / grind 0, matching CLAUDE.md. `make` in `papers/` rebuilds `main.pdf`
with `check-listings` and `check-glyphs` passing and no undefined references. No new
declarations, no declarations removed, no new files, no commits.

## Correctness: nothing found

The reviewer re-derived every statement added by the two previous sessions rather than only
reading the proofs: the coefficient-formula weights (`convWeight_one_one = (n+1)/(n+2)`), the two
top-coefficient identities, the algebra `∑γ² = ∑α² + ∑β² + 2(∑α)(∑β)/n` behind
`sum_sq_sortedRoots_conv` including its `linear_combination` certificate, the Leibniz bookkeeping
of `X_mul_conv`, `conv_succ`, `coeff_sub_X_mul_normDeriv` and `normDeriv_conv`, the coefficient
chase in `scaleRoots_conv`, the `n = 0` and `n = 1` edge cases, and `X_sub_C_mul_conv_rootPoly` by
hand at `n = 0`. No false statement, no vacuous statement, no missing hypothesis, no unsound edge
case. Every finding is a Mathlib-standards, layering or documentation issue.

## Applied

| file | change |
|---|---|
| `Convolution/Covariance.lean` | `import Mathlib.Tactic.FieldSimp` restored: it had been dropped while `field_simp` is used five times, so the file compiled only through a transitive import |
| `Convolution/Covariance.lean` | `import Mathlib.Tactic.Ring` added for the same reason (`ring` seven times, reached only through `Mathlib.Tactic.LinearCombination`) — the half of the finding the review's own fix had missed |
| `Convolution/Covariance.lean` | `pow_X_sub_C_conv`: the non-terminal `simp +arith [...]` before `ring` is back to the explicit `rw [eq_div_iff h5, h1]` it had displaced |
| `Convolution/Covariance.lean` | module docstring claimed the `RealRooted` hypothesis "is discharged by Walsh's theorem in `Convolution/RealRooted.lean`"; that file exports no `hr`-free form of the six theorems that carry it (the finding `records/20260915_145524` had reported and left), so the docstring now says what is actually there |
| `Convolution/Covariance.lean` | `monic_rootPoly_conv` and `natDegree_rootPoly_conv` sat under `### Dilation covariance` although neither mentions `scaleRoots`; they get their own heading `### Monicity and degree of P_α ⊞[n] P_β` and `rootPoly_smul_conv` moves up into the dilation section |
| `Convolution/Derivative.lean` | module docstring covered only the derivative formula, though the file also holds `normDeriv`, paper eq. (65) (`conv_succ`), `iterate_derivative_X_mul_succ`, `coeff_sub_X_mul_normDeriv`, `X_mul_conv` and `normDeriv_conv`; extended to all of them |
| `Convolution/Derivative.lean` | section heading `### The frozen operator in lower degree` renamed to `### The normalized derivative and lowering the degree: paper eq. (65)` — `frozen` is defined in `Convolution/Symbol.lean`, which imports this file, not the other way round |
| `Convolution/Derivative.lean` | `Polynomial.iterate_derivative_X_mul_succ` required `[CommRing R]` although its proof is Mathlib's `iterate_derivative_mul_X`, stated for `[CommSemiring R]`; weakened |
| `Convolution/Symbol.lean` | `coeff_mul_eq_of_coeff_eq` is a general fact about `Polynomial.coeff` of a product; moved to `_root_.Polynomial` over `[Semiring R]`, which also removes the `omit [CharZero K]` workaround it needed inside the section |
| `Convolution/RealRooted.lean` | docstring said "the two forms" for three declarations |
| `papers/chapter-A/section-2/subsection-1.tex` | "Current status" still said "as of `records/20260915_053916`" and the "Where recorded" row omitted `20260915_145524`, though that session changed the library; both fixed, then updated again for this session |

The two typeclass generalizations (`[CommRing R] → [CommSemiring R]`,
`K[X]` over a `CharZero` field `→ [Semiring R]`) are the only changes that alter a statement.
Both are weakenings of hypotheses on lemmas contributed into Mathlib's own `Polynomial`
namespace, so no consumer needed touching and the book displays neither with its typeclass.

## Reported and not applied

- **`symbol_injOn` should be `eq_of_symbol_eq`** (or a genuine `Set.InjOn (symbol n)`): it is
  `p = q` from `symbol n p = symbol n q` under degree bounds, so `injOn` misleads — a reader
  expects `Set.InjOn.eq_iff`, `Set.InjOn.mono` to apply. Declined, as in
  `records/20260915_145524`: the name is printed twice in the book, and renaming is the user's
  call.
- **`coeff_symbol_of_lt` should be `coeff_symbol_eq_zero_of_lt`** (it concludes `= 0`, while its
  sibling `coeff_symbol_of_le` gives a formula; Mathlib's analogue is
  `coeff_eq_zero_of_natDegree_lt`). Same reason.
- **Split `Convolution/Covariance.lean`.** Its `### Additivity of mean and variance` section makes
  the file depend on `Polynomial/Affine.lean → Polynomial/Statistics.lean`, so `Convolution/`
  modules above it — including `Multiplicity.lean`, a statement over an arbitrary field about
  trailing degrees — carry `variance`/`Fintype.balance`/`Finset.expect` in their import closure
  for nothing. Four paper concepts in 277 lines; `Covariance.lean` + a new
  `Convolution/Moments.lean` would match "one paper concept per file". Not applied: it retargets
  the book's `ms:conv-additivity` box and the Appendix A file table, which is a design decision.
- **`convWeight_one_one` belongs in `Convolution/Def.lean`** with its four siblings
  (`convWeight_comm`, `convWeight_zero_left/right`, `map_convWeight`); the `convWeight` API is now
  spread over `Def.lean`, `Multiplicity.lean` (`convWeight_ne_zero`) and `Covariance.lean`. Not
  applied: the book's `ms:conv-additivity` status line places it in `Covariance.lean`.
- **`derivative_frozen` and `derivative_conv_left` end with the identical `rw`** (constant-
  coefficient operators commute with `∂`). Not applied: a shared lemma has no common home, since
  `Symbol.lean` imports `Derivative.lean`.
- **`conv_sub_right` and `sum_conv` are never consumed** (only their mirrors `conv_sub_left`,
  `conv_sum` are). Left as deliberate left/right API symmetry — the same call as in
  `records/20260915_145524`; neither the module docstring nor `ms:conv-algebra` says so, which is
  why it keeps being re-reported.
- **`convWeight_one_one (n : ℕ)`, `frozen_eq_sum_coeff_symbol (n : ℕ)`, `coeff_normDeriv (n : ℕ)`
  shadow their section's implicit `{n : ℕ}`.** Reported for the second time (first in
  `records/20260915_145524`), declined for the second time.

## Notes for later sessions

- Four of the seven declined findings have now been raised twice by independent review passes
  (`symbol_injOn`, the explicit-`n` shadowing, the unused `conv_sub_right`/`sum_conv`, the
  duplicated `rw`). They are cheap to silence permanently: a line in the module docstring saying
  the left/right pair is deliberate, and a decision recorded in the book on the two names.
- The `Covariance.lean` import regression is the second time a needed tactic import was dropped
  and hidden by a transitive one. `lake build` cannot catch this; only reading the import block
  against the tactics used can.
- Counting the arithmetic census: `grep -c` counts *lines*, and several lines carry two `lia`s.
  The 127 in CLAUDE.md is a count of occurrences (`grep -o … | wc -l`).

## Follow-up prompt

> Please apply the two renaming and split out `Convolution/Moments.lean`.

Three of the findings the review had reported and left alone, applied.

### The two renames (`Convolution/Symbol.lean`)

| was | is | why |
|---|---|---|
| `symbol_injOn` | `eq_of_symbol_eq` | the statement is `p = q` from `symbol n p = symbol n q` under degree bounds, an implication, not a `Set.InjOn`; `injOn` promised `Set.InjOn.eq_iff`, `Set.InjOn.mono` and so on, none of which apply |
| `coeff_symbol_of_lt` | `coeff_symbol_eq_zero_of_lt` | it concludes `= 0`, while its sibling `coeff_symbol_of_le` gives a formula; after Mathlib's `coeff_eq_zero_of_natDegree_lt` |

Both are used only inside `Symbol.lean` (in `conv_assoc`), so nothing else moved. The docstring
of `eq_of_symbol_eq` now states the implication and reads the injectivity off it, and the module
docstring names the lemma where it describes the injectivity.

### The split: `Convolution/Moments.lean`

`Convolution/Covariance.lean` held four paper concepts in 277 lines. It now holds three — point
mass, translation covariance, dilation covariance, plus `monic_rootPoly_conv` and
`natDegree_rootPoly_conv` — in 164 lines, all of it identities of polynomials over an arbitrary
field of characteristic zero. The new `Convolution/Moments.lean` (163 lines) holds the fourth:

* `### The two top coefficients`: `convWeight_one_one`, `coeff_conv_succ`, `coeff_conv_add_two`;
* `### Additivity of mean and variance`: `sum_sortedRoots_conv`, `sum_sq_sortedRoots_conv`,
  `sum_roots_conv`, `sum_sq_roots_conv`, `expect_sortedRoots_conv`, `variance_sortedRoots_conv`.

No statement changed and no proof changed; the declarations were moved verbatim. `Moments.lean`
imports `Covariance.lean` for `monic_rootPoly_conv` and `natDegree_rootPoly_conv`, which stay
below because `Convolution/RealRooted.lean` needs them too and `Covariance.lean` is the lowest
module that has both `⊞[n]` and `rootPoly` in scope. Imports were re-derived from the tactics
each half actually uses: `Covariance.lean` drops `Mathlib.Tactic.LinearCombination` (its only
`linear_combination` was in the moved half), `Moments.lean` takes `FieldSimp`, `Linarith`,
`LinearCombination` and `Ring` — `linarith`, used in `sum_sortedRoots_conv`, had never been
imported explicitly in `Covariance.lean` and was reaching the file transitively.
`FiniteFreeCurves.lean` gains the new module.

**How much of the layering problem this fixes, measured rather than assumed.** In a scratch file
importing only `Convolution/Multiplicity.lean` (the module the finding was about: Fujie (i), a
statement over an arbitrary field about trailing degrees):

* `#check @FiniteFree.sum_sortedRoots_conv` — now *unknown identifier*. The six real-valued
  moment theorems have left its import closure, as intended.
* `#check @FiniteFree.variance` — still resolves. `variance` itself is **not** gone, because
  `Covariance.lean` imports `Polynomial/Affine.lean`, which publicly imports
  `Polynomial/Statistics.lean` for its own last four lemmas — `balance_smul`,
  `balance_add_const`, `variance_smul`, `variance_add_const`.

Cutting that last edge is a separate, small change, and the cleanest form of it is not a third
convolution file: those four lemmas mention no polynomial at all (they are statements about
`Fintype.balance` and `variance` of a vector under scaling and translation), so they belong in
`Polynomial/Statistics.lean`, and `Polynomial/Affine.lean` — "affine changes of the *roots*" —
would then need only `RootVector` and Mathlib's `ScaleRoots`. That would remove the statistics
API from every purely algebraic module of `Convolution/`. It is left undone here because it
restructures `Polynomial/` and the book's §2.3, which is the user's call.

### Book

| file | change |
|---|---|
| `chapter-3/section-1/subsection-3.tex` | `ms:conv-symbol` listing: `symbol_injOn` → `eq_of_symbol_eq`, and `coeff_symbol_eq_zero_of_lt` added (it was not displayed before); the `leannote` prose follows; the status line records both old names |
| `chapter-3/section-3/subsection-2.tex` | `ms:conv-additivity` retargeted to `FiniteFreeCurves/Convolution/Moments.lean`; status line records the move and why |
| `chapter-3/section-3/subsection-1.tex` | `ms:conv-covariance` status line now names `monic_rootPoly_conv`/`natDegree_rootPoly_conv` as part of that file and points at `ms:conv-additivity` for what left it |
| `chapter-A/section-1/subsection-3.tex` | file table: the `Covariance.lean` row loses additivity, a `Moments.lean` row is added |
| `chapter-A/section-2/subsection-1.tex` | "eight modules of ch. 3" → nine, in the paragraph and in the status table |
| `CLAUDE.md` | same count, and the status date |

The section §3.3 keeps its title "Covariance and additivity" and its three subsections: the
split is a file boundary, not a change to the exposition.

### Verification

`lake build` clean (2918 jobs, one more than before, no warnings, no `sorry`); `lake env lean`
silent on `Symbol.lean`, `Covariance.lean`, `Moments.lean`, `Multiplicity.lean`,
`RealRooted.lean`; no line over 100 columns; arithmetic census unchanged (lia 127 / omega 0 /
grind 0). `make` in `papers/` rebuilds `main.pdf` (131 pages) with `check-listings` and
`check-glyphs` passing and no undefined references. No commits.

## Second follow-up prompt

> Please do that too; please move the four lemmas into `Polynomial/Statistics.lean`. Also, if
> there are lemmas which can be reused, then please separate them also.

### The four statistics lemmas

`balance_smul`, `balance_add_const`, `variance_smul`, `variance_add_const` moved from
`Polynomial/Affine.lean` to `Polynomial/Statistics.lean` (verbatim; they mention no polynomial),
and `Polynomial/Affine.lean` dropped `public import FiniteFreeCurves.Polynomial.Statistics`. It
now mentions `ℝ` nowhere: all three of its lemmas are over a commutative ring.

The build then failed in exactly one place — `Convolution/Moments.lean`, which really does use
`variance` and `𝔼` and had been getting them through `Covariance → Affine → Statistics`. It now
imports `Polynomial/Statistics.lean` itself, and says in its docstring that it is the one module
of `Convolution/` that does.

**The layering finding is now discharged**, measured the same way as before, in a scratch file
importing one module and asking for `FiniteFree.variance`:

| importing | before the split | after `Moments.lean` | now |
|---|---|---|---|
| `Convolution/Multiplicity.lean` | `variance`, six moment theorems | `variance` | *unknown identifier* |
| `Convolution/Symbol.lean`, `Convolution/Permutation.lean` | `variance` | `variance` | *unknown identifier* |

### Reusable lemmas: the new `Polynomial/ForMathlib.lean`

Six declarations in the library were already in **Mathlib's own `Polynomial` namespace** — their
authors had declared them general — while sitting in five different files about specific paper
concepts, where nothing could reach them without importing the concept. They are now one module
at the bottom of the import graph, in `namespace Polynomial`, each over the weakest typeclass its
proof supports:

| lemma | was in | typeclass |
|---|---|---|
| `coeff_mul_eq_of_coeff_eq` | `Convolution/Symbol.lean` | `Semiring` |
| `iterate_derivative_X_mul_succ` | `Convolution/Derivative.lean` | `CommSemiring` |
| `derivative_taylor`, `iterate_derivative_taylor` | `Convolution/Covariance.lean` | `CommRing` |
| `rootMultiplicity_taylor` | `Convolution/Multiplicity.lean` | `CommRing` |
| `rootMultiplicity_le_natDegree` | `Fujie/Span.lean` | `CommRing` + `NoZeroDivisors` + `Nontrivial` (was `ℝ`) |

A seventh was added, `derivative_iterate_derivative` (`∂` commutes with `∂^[k]`, `Semiring`),
which discharges the duplication the review had reported and called unfixable: `derivative_frozen`
(`Symbol.lean`) and `derivative_conv_left` (`Derivative.lean`) both ended with the same two-step
`rw [← Function.iterate_succ_apply' derivative, Function.iterate_succ_apply]`, and the two files
could not share a lemma because one imports the other. Both now `rw
[derivative_iterate_derivative]`. The lemma itself is one line: Mathlib's
`Function.Commute.self_iterate` at `derivative` and a point — the general fact existed, only the
`Polynomial` instance of it in rewritable shape did not.

Each of the seven was searched for in Mathlib first (`grep` over the pinned revision for the name
and for the statement shape); none exists at `v4.33.1`. The two nearest misses —
`iterate_derivative_mul_X` and `Function.Commute.self_iterate` — are named in the docstrings of
the lemmas that use them.

### Reusable lemmas: two more, and what was deliberately left

- `card_roots_toFinset_eq_natDegree` (a real-rooted polynomial with only simple roots has as many
  distinct roots as its degree) moved from `Fujie/Span.lean` to `Polynomial/RealRooted.lean`: it
  is a fact about `RealRooted`, the main library's own notion, and `Geometry/` and `Tangent/`
  will want it.
- `Fujie.isRoot_X_sub_C_mul` deleted: Mathlib has it as
  `root_mul_right_of_isRoot Q (root_X_sub_C.2 rfl)`, and there was one call site. This is the
  standing rule ("use Mathlib's whenever one exists") rather than a new judgment.

Left where they are, with the reason:

- `realRooted_X_sub_C_mul`, `natDegree_X_sub_C_mul_eq` (`Fujie/Pencil.lean`),
  `isRoot_cofactor_of_two_le`, `isRoot_cofactor_of_ne`, `ne_zero_of_two_le_rootMultiplicity`
  (`Fujie/DoubleRoot.lean`) — general in their vocabulary, but their *hypothesis shapes*
  (`p = (X - C γ) * P`, `2 ≤ rootMultiplicity`) are the shape of Fujie's descent and of nothing
  else; in a file called "facts Mathlib does not have" they would be noise.
- `roots_eq_replicate_add_erase`, `natDegree_eq_rootMultiplicity_add_card`,
  `eq_smul_pow_mul_nodal`, `eq_X_sub_C_mul_of_mem_erase` (`Fujie/Span.lean`) — all carry "every
  root other than `α` is simple", which is Fujie's configuration.
- Everything in `Walsh/`: `polar`, `pair`, `shiftPoly`, `HalfPlaneStable` and their lemmas are
  the objects of Walsh's proof, general in the coefficient ring but not otherwise reusable.
- The `Polynomial/` modules themselves: `rootPoly`, `sortedRoots`, `variance`, Rolle are already
  the project's foundational layer.

### Book and CLAUDE.md

- **New subsection §2.1.4, "Lemmas Mathlib does not have"** (`chapter-2/section-1/subsection-4.tex`,
  wired into `chapter-2/section-1.tex`), with Milestone `ms:formathlib` listing all seven
  declarations, where each came from, and a `leannote` on writing into Mathlib's namespace from
  outside it and on `Function.Commute.self_iterate`. §2.1 was already the right home: its own
  opening line is "Nothing here is specific to the paper; it is the vocabulary."
- `ms:statistics` gains the four vector lemmas and the `[NeZero n]` paragraph that explained
  them; `ms:affine` loses both, its `\deps` line loses `ms:statistics`, and its prose now sends
  the reader to `ms:statistics` for the mean and the variance. (The dependency figure, Figure 1.1,
  is drawn per chapter, and both boxes are in chapter 2, so no arrow changes.)
- `ms:realrooted` gains `card_roots_toFinset_eq_natDegree`; `ms:fujie-span` records what left it
  and why what is left stays; `ms:conv-covariance`, `ms:conv-derivative`, `ms:conv-symbol` and
  the multiplicity box of chapter 13 point at `ms:formathlib` for the lemma each used to own.
- Appendix A.1.3 gains a `Polynomial/ForMathlib.lean` row and a fuller `Statistics.lean` row;
  Appendix A.2.1 counts six modules in chapter 2 instead of five.
- `CLAUDE.md` gains the rule this session was working from, under the structural rules: *a lemma
  that is not about the paper does not live in a file about the paper*, with the address of each
  kind of general lemma (`Polynomial/ForMathlib.lean` for Mathlib-shaped ones,
  `Polynomial/RealRooted.lean`, `RootVector.lean`, `Statistics.lean` for the project's own
  notions) and the reminder that subprojects may import `Polynomial/…`.

### Verification

`lake build` clean (2919 jobs, no warnings, no `sorry`); every module reachable from
`FiniteFreeCurves.lean` and `Fujie.lean` (checked mechanically); no line over 100 columns;
arithmetic census unchanged (lia 127 / omega 0 / grind 0); the closure checks above.
`make` in `papers/` rebuilds `main.pdf` (133 pages, two more than before) with `check-listings`
(174 files) and `check-glyphs` passing and no undefined references in the final pass. No commits.

## Third follow-up prompt

> For lemmas which may be placed in Mathlib, I just created a file `ToMathlib.lean` and its
> corresponding directory `ToMathlib`, and both are currently empty. Let's place such lemmas
> under `ToMathlib`, with proper files/directories.

The two sections above describe an intermediate state: the seven general lemmas were gathered
into `FiniteFreeCurves/Polynomial/ForMathlib.lean`, one file inside the main library. The user's
decision moves them out of the main library entirely, into a fifth Lake library of their own.
That file no longer exists; `ms:formathlib` was renamed `ms:tomathlib` and
`ssec:poly-formathlib` renamed `ssec:poly-tomathlib`, so nothing in the book still spells the
old name except as history.

### The layout

`ToMathlib/` mirrors Mathlib's own directories, so that a module's *path* records the Mathlib
module its contents are destined for. No lemma changed; the split is by destination.

| module | lemmas | destined for |
|---|---|---|
| `ToMathlib/Algebra/Polynomial/Coeff.lean` | `coeff_mul_eq_of_coeff_eq` | `Mathlib/Algebra/Polynomial/Coeff.lean`, next to `coeff_mul` |
| `ToMathlib/Algebra/Polynomial/Derivative.lean` | `derivative_iterate_derivative`, `iterate_derivative_X_mul_succ` | `Mathlib/Algebra/Polynomial/Derivative.lean`, next to `iterate_derivative_mul_X` |
| `ToMathlib/Algebra/Polynomial/Taylor.lean` | `derivative_taylor`, `iterate_derivative_taylor` | `Mathlib/Algebra/Polynomial/Taylor.lean` |
| `ToMathlib/Algebra/Polynomial/RingDivision.lean` | `rootMultiplicity_taylor`, `rootMultiplicity_le_natDegree` | `Mathlib/Algebra/Polynomial/RingDivision.lean` |

The destinations were checked against the pinned revision rather than guessed: `coeff_mul` is in
`Algebra/Polynomial/Coeff.lean`, `iterate_derivative_mul_X` in `Algebra/Polynomial/Derivative.lean`,
`taylor_apply` in `Algebra/Polynomial/Taylor.lean`, `rootMultiplicity_eq_rootMultiplicity` in
`Algebra/Polynomial/RingDivision.lean`, `pow_rootMultiplicity_dvd` in `Algebra/Polynomial/Div.lean`,
`natDegree_le_of_dvd` in `Algebra/Polynomial/Degree/Domain.lean`.

One home is not settled, and the module docstring and the `leannote` of §2.1.4 both say so:
`rootMultiplicity_taylor` is filed under `RingDivision.lean`, with the rest of the
`rootMultiplicity` theory and with the `rootMultiplicity_eq_rootMultiplicity` its proof turns on,
but upstreaming it there would make `Mathlib/Algebra/Polynomial/RingDivision.lean` import
`Mathlib/Algebra/Polynomial/Taylor.lean`, which at present it does not (the only file under
`Mathlib/Algebra/Polynomial/` that imports `Taylor.lean` is `Splits.lean`, which is not a home
for it). Mirroring the directories is a plan, not a proof: the path says where the lemma should
go, the docstring says what the merge would cost.

### Lake wiring

`lakefile.toml` gains `[[lean_lib]] name = "ToMathlib"` and `"ToMathlib"` at the head of
`defaultTargets`, so plain `lake build` builds it. `ToMathlib.lean` imports the four modules;
the reachability check below covers it like the other three roots. The library imports Mathlib
and nothing else — verified by listing every `import` line under `ToMathlib/`.

### Imports rewired

`FiniteFreeCurves/Polynomial/ForMathlib.lean` was deleted and its import removed from
`FiniteFreeCurves.lean`. The five files that had imported it now import the specific `ToMathlib`
module they use, exactly as they would import the corresponding Mathlib module:

- `Convolution/Symbol.lean` → `…Polynomial.Coeff` and `…Polynomial.Derivative`;
- `Convolution/Derivative.lean` → `…Polynomial.Derivative`;
- `Convolution/Covariance.lean` → `…Polynomial.Taylor`;
- `Convolution/Multiplicity.lean` → **nothing**: it uses none of the seven directly (it lost
  `rootMultiplicity_taylor` earlier in this session), and its import had only been re-exporting
  them to its dependents;
- `Fujie/Span.lean` → **nothing**, for the same reason.

The five files that *do* use `rootMultiplicity_le_natDegree` or `rootMultiplicity_taylor` in a
proof — `Convolution/Atoms.lean`, `Fujie/Pencil.lean`, `Fujie/DoubleRoot.lean`,
`Fujie/Derivative.lean`, `Fujie/Statement.lean` — each gained a direct
`public import ToMathlib.Algebra.Polynomial.RingDivision`. Before this they were all reaching the
lemma through a `public import` chain that passed through `Fujie/Span.lean`, a file about
Lagrange interpolation. Trading two implicit re-exports for five explicit imports is the point of
the exercise: the file that uses a lemma names where it comes from.

Two module docstrings that cited `Polynomial/ForMathlib.lean` by path
(`Convolution/Covariance.lean`, `Convolution/Derivative.lean`) now cite the ToMathlib module.

### Not moved, and why

`FiniteFree.card_roots_toFinset_eq_natDegree` (moved into `Polynomial/RealRooted.lean` earlier in
this session) was reconsidered for `ToMathlib/` and left where it is. It is stated in the
project's own vocabulary — `RealRooted`, the `abbrev` for `Polynomial.Splits` — and its
hypothesis `∀ β, p.rootMultiplicity β ≤ 1` is the shape Fujie's descent produces, not the shape
Mathlib would state (Mathlib would say `p.roots.Nodup`, which is what the proof immediately
converts it to via `Multiset.nodup_iff_count_le_one`). Written for Mathlib it would be a
two-line composition of `Splits.natDegree_eq_card_roots` and `Multiset.toFinset_card_of_nodup`
with a different hypothesis; that is a convenience for this project, not a gap in Mathlib. The
line drawn earlier in this session holds: `ToMathlib/` is for lemmas about *Mathlib's* objects,
`Polynomial/RealRooted.lean` for general lemmas about *this project's* notions.

A grep for `namespace Polynomial`, `namespace Multiset`, `namespace Finset`, … and for `_root_.`
over `FiniteFreeCurves/`, `Walsh/` and `Fujie/` confirms that after the move no declaration in
any Mathlib namespace is left outside `ToMathlib/`.

### Book and CLAUDE.md

- §2.1.4 rewritten: same milestone, now `ms:tomathlib`, box file `ToMathlib/Algebra/Polynomial/`,
  the seven lemmas grouped by module with the module named in a comment, and a `leannote`
  paragraph on the mirroring and on the one unsettled home.
- §2.1's opening paragraph warns that its last subsection describes a library of its own.
- §1.2.4 retitled "The libraries of the package" (the label `ssec:intro-subprojects` is
  unchanged, so every `\cref` to it still resolves): five libraries in the table, a paragraph on
  why `ToMathlib/` is a library but not a subproject, and the session that declared it.
- Appendix A.1.3: the `Polynomial/ForMathlib.lean` row is gone from the main-library table and a
  `ToMathlib/` table takes its place before the subproject table. Appendix A.2.1 now counts five
  modules in chapter 2 (`Polynomial/`) plus the four of `ToMathlib/`, and has a `ToMathlib/` row.
- `CLAUDE.md`: the layout tree gains `ToMathlib.lean, ToMathlib/`; the section heading becomes
  "one main library, three subprojects, and `ToMathlib/`"; the Lake-wiring bullet records the
  new library; the root-module rule covers `ToMathlib.lean`; and the structural rule written
  earlier in this session is rewritten around the new address — *a lemma about Mathlib's own
  objects and nothing else goes in `ToMathlib/`, whose directories mirror Mathlib's so the path
  says where it is to be upstreamed*, with the project's own general lemmas still in
  `Polynomial/RealRooted.lean`, `RootVector.lean`, `Statistics.lean`.

### Verification

`lake build` clean (2924 jobs, no warnings, no `sorry`); all four library roots import every
module under their directory and nothing stale (checked mechanically: ToMathlib 4,
FiniteFreeCurves 14, Walsh 4, Fujie 7); no line over 100 columns; arithmetic census unchanged
(lia 127 / omega 0 / grind 0), as expected for a move. `make` in `papers/` rebuilds `main.pdf`
(135 pages) with `check-listings` (174 files) and `check-glyphs` passing and 0 undefined
references in `main.log`. No commits.
