# Session 2026-09-14 03:02:24 UTC — `/code-review xhigh --fix` on the Chapter 2 work

## Prompt

> /code-review xhigh --fix

(The session started with `/clear`; this is the first and only prompt. The review ran as a
background subagent at effort level `xhigh` with `--fix`, so it applied the fixes it was
confident in and reported the rest.)

## State at start

The working tree carried the uncommitted output of the two previous sessions on top of commit
`5ac50bf` ("Worked on Chapter 2."):

- five Lean modules under `FiniteFreeCurves/Polynomial/` (`records/20260914_013701`),
- the listings Unicode fix in `papers/preamble.tex` + `papers/tools/check-listings.py`
  (`records/20260914_003817`),
- the matching book edits and `CLAUDE.md` updates.

The review target was therefore that whole body of work, not a diff against `HEAD~1`.

## Verdict on the mathematics

The five Lean proofs were re-derived by hand and found sound; no correctness finding was raised
against any Lean proof. `lake build` is clean (2107 jobs, no errors, no warnings, no `sorry`),
re-verified at the end of this session. The findings were concentrated in the tooling and the
doc-sync layers, which is where nothing typechecks anything.

## The 14 findings

### Fixed (9)

| # | File | Finding |
|---|---|---|
| 1 | `papers/tools/check-listings.py` | The globs were relative to the working directory, so running the script from the repo root scanned nothing and printed *"0 files, every listing character is covered"* with exit 0. **A guard against a silent corruption that itself failed silently.** |
| 2 | `papers/tools/check-listings.py` | The source set omitted `main.tex` and `preamble.tex`, which the Makefile's `SOURCES` includes (171 → 173 files). |
| 3 | `papers/tools/check-listings.py` | `line_offset` from `enumerate(...)` was computed and never used — the tool reported only *"in `<file>`"* for a character that may occur once in a 3000-line chapter. Now reports `file:line`. |
| 4 | `papers/tools/check-listings.py` | `bad.setdefault(char, []).append(path)` accumulated one repeated path string per occurrence, then `set()`-ed them away; now a set from the start. Also exits 2 if no sources are found. |
| 5 | `papers/Makefile` | `check-listings` was a standalone target never invoked by `all`, so the guard depended on a human remembering a sentence in `CLAUDE.md`. The check now runs as the first step of the `main.pdf` recipe. **Behaviour change: `make` in `papers/` now fails on an uncovered character instead of quietly producing a corrupted PDF.** One-line revert if unwanted. |
| 6 | `FiniteFreeCurves.lean` | The library root was a legacy (non-`module`) file while all five modules it imports use the new module system, so **no `module` file could import the root**: `error: cannot import non-'module' FiniteFreeCurves from 'module'`. Since `CLAUDE.md` requires `Walsh/`, `Fujie/`, `HeltonVinnikov/` to import the main library's foundational modules, they would each have had to hand-enumerate `FiniteFreeCurves.Polynomial.*`. Root is now `module` + `public import`. |
| 7 | `FiniteFreeCurves/Polynomial/Statistics.lean` | `public import` on `Mathlib.Tactic.FieldSimp` and `Mathlib.Tactic.Ring.RingNF` put two tactic-only modules into this module's public interface; both are used only inside proofs. Made private; the library still builds. |
| 8 | `FiniteFreeCurves/Polynomial/RealRooted.lean` | `RealRooted.of_mul_left` and `.of_mul_right` carried byte-identical docstrings (*"A factor of a real-rooted polynomial is real-rooted."*), so nothing documented which was which. Now distinct. |
| 9 | `papers/chapter-2/section-3/subsection-2.tex` | `\lean{RealRooted.\dots}` printed the seven literal characters `\dots` on page 26 of the PDF — `\lean` is `\path`, i.e. verbatim, so `\dots` is never expanded. Reworded to avoid the ellipsis. |

Plus three doc-sync corrections made at the same time:

- `CLAUDE.md` still described `FiniteFreeCurves/Basic.lean` as the live template placeholder to
  replace, but the previous session deleted it. Now says it is gone and not to recreate it.
- `CLAUDE.md`'s "Lean conventions enforced by `lakefile.toml`" list did not mention
  `weak.linter.style.header = false`, so a reader could not tell that one linter of the
  Mathlib standard set is off. Added, with the reason (no copyright header on a non-Mathlib file).
- `CLAUDE.md`, `papers/chapter-A/section-2/subsection-2.tex` and the comment in
  `papers/preamble.tex` all described `make check-listings` as a manual step to remember; updated
  to say `make` runs it.

### Reported, not fixed (2 — both would change a Lean statement the book displays)

`CLAUDE.md` makes the book's design decisions binding and requires a statement change to be
mirrored in the book and recorded in the same session, so these are left for a decision:

- **`FiniteFreeCurves/Polynomial/Affine.lean:27` — `translate` duplicates `Polynomial.taylor`.**
  `translate a p := p.comp (X - C a)` and `taylor_apply : taylor r f = f.comp (X + C r)`, so
  `translate a = taylor (-a)` exactly. Mathlib's version is bundled as an `R[X] →ₗ[R] R[X]` and
  ships `natDegree_taylor`, `taylor_taylor`, `taylor_coeff`, and leadingCoeff/`Monic` lemmas —
  every one of which must otherwise be re-proved here. The book's own `leannote` argues that the
  linear-map structure is what the bilinearity arguments in the convolution/collision chapters
  need, which is an argument *for* switching.
- **`FiniteFreeCurves/Polynomial/Statistics.lean:66` — `variance_eq_zero_iff` carries an
  unnecessary `[NeZero n]`.** For `n = 0` both sides hold (variance is `0/0 = 0` by Lean's
  convention, and `∀ i j : Fin 0, ρ i = ρ j` is vacuous), so the iff is true without the
  instance; it is needed only by the chosen `or_iff_left hn` proof. Every downstream caller
  currently has to supply or discharge it.

### Reported, deliberately not fixed (1)

- **`papers/preamble.tex:83` — the `SelectCharTable` hook re-runs the full 5088-codepoint loop
  for every listing.** 82 `lstlisting` blocks × 5088 iterations ≈ 417k iterations per LuaLaTeX
  pass; measured A/B 11.2 s vs 10.4 s, i.e. ~2.4 s over a 3-pass build, plus ~10k save-stack
  entries per listing group. Not changed: the generous ranges are deliberate future-proofing
  (U+2900–2BFF is currently unused but holds `⨅`, `⨆`, `⦃⦄`), and trimming them would weaken the
  guard for about 15% of a 2.4 s cost.

## Verification done this session (independently of the review subagent)

- `lake build` → *Build completed successfully (2107 jobs)*, no warnings.
- `grep -rn sorry FiniteFreeCurves.lean FiniteFreeCurves/` → none.
- `python3 papers/tools/check-listings.py` from the **repo root** and from **`papers/`** both
  report `173 files, every listing character is covered.` (before the fix, the repo-root run
  reported 0 files and exited 0).
- Finding 6 re-tested: a scratch file
  `module` / `public import FiniteFreeCurves` / `example : True := trivial` now elaborates with
  `lake env lean`, exit 0.
- The review subagent additionally ran a full `make` in `papers/`: 0 errors, 0 missing
  characters, 13 overfull boxes — identical to the pre-change build, so no regression — and a
  negative test with an injected U+2801 correctly reported
  `chapter-2/section-2/subsection-2.tex:22` and exited 1.

## Open `sorry`s

None. No subproject code exists yet (`Walsh/`, `Fujie/`, `HeltonVinnikov/` are still empty and
`lakefile.toml` still declares only the `FiniteFreeCurves` library).

## Dead ends / notes for later

- No Mathlib search was needed for the fixes themselves. The one Mathlib name surfaced by the
  review and **confirmed to exist at the pinned version** is `Polynomial.taylor` with
  `taylor_apply`, `natDegree_taylor`, `taylor_taylor`, `taylor_coeff` — relevant to the
  `translate` decision above.
- The module system's `public import` / `import` distinction is a real interface boundary in this
  project: two of the fixes above were about it. Rule of thumb confirmed here — a Mathlib
  `Mathlib.Tactic.*` module is almost always a private `import`.
- `\lean{}` is `\path`, so **no LaTeX macro survives inside it**. Anything needing an ellipsis,
  emphasis or a line break has to be written outside the macro.

## Files changed in the working tree (not committed, per the standing rule)

```
CLAUDE.md
FiniteFreeCurves.lean
FiniteFreeCurves/Polynomial/RealRooted.lean
FiniteFreeCurves/Polynomial/Statistics.lean
papers/Makefile
papers/chapter-2/section-3/subsection-2.tex
papers/chapter-A/section-2/subsection-2.tex
papers/preamble.tex
papers/tools/check-listings.py
```

(The first four were already modified by the previous two sessions; this session added to them.
`FiniteFreeCurves/Basic.lean` remains deleted in the working tree.)

---

## Follow-up prompt

> If there exist definitions in Mathlib, then please use the one in Mathlib. Also, please keep
> hypotheses minimal whenever possible.

This accepted both of the findings the review had deferred, and generalised them into a standing
rule. Recorded in `CLAUDE.md` as binding, outranking a book design decision.

### What was replaced by Mathlib

| was | is | found via |
|---|---|---|
| `translate a p := p.comp (X - C a)` | `Polynomial.taylor (-a) p` | the review; `Mathlib/Algebra/Polynomial/Taylor.lean` |
| `dilate n c p := C (c^n) * p.comp (C c⁻¹ * X)` | `Polynomial.scaleRoots p c` | `grep "def scaleRoots"`; `Mathlib/RingTheory/Polynomial/ScaleRoots.lean` |
| `mean ρ := (∑ i, ρ i) / n` | `Finset.expect`, i.e. `𝔼 i, ρ i` | `Mathlib/Algebra/BigOperators/Expect.lean` |
| `center ρ := fun i => ρ i - mean ρ` | `Fintype.balance ρ` | `Mathlib/Algebra/BigOperators/Balance.lean` |
| `card_mul_mean` | `Fintype.card_mul_expect` | same file |
| `sum_center` | `Fintype.sum_balance` | same file |
| `mean_smul` | `Finset.smul_expect` | same file |
| `mean_add_const [NeZero n]` | `Finset.expect_add_distrib` + `Finset.expect_const` | same file |
| `mean_comp_perm` | `Fintype.expect_equiv` (inlined) | same file |
| `dilate_dilate` | `Polynomial.scaleRoots_mul` | ScaleRoots.lean |
| `dilate_one` | `Polynomial.scaleRoots_one` | ScaleRoots.lean |
| `translate_zero` | `Polynomial.taylor_zero` | Taylor.lean |
| `realRooted_iff_card_roots` | `Polynomial.splits_iff_card_roots` (it *was* this, verbatim) | Splits.lean |
| `RealRooted.card_roots` | `Polynomial.Splits.natDegree_eq_card_roots` (reversed orientation) | Splits.lean |
| `RealRooted.mul` | `Polynomial.Splits.mul` (it *was* this, verbatim) | Splits.lean |

Net: two definitions and eleven lemmas deleted; `FiniteFreeCurves/Polynomial/` went from 509 to
fewer lines while gaining the whole `expect`/`balance`/`taylor`/`scaleRoots` APIs.

### Hypotheses dropped

1. **`variance_eq_zero_iff`** lost `[NeZero n]`. For `n = 0` the variance is `0` and
   `∀ i j : Fin 0, ρ i = ρ j` is vacuous, so the iff is true; the instance was an artifact of the
   old proof, which divided by `n` (`or_iff_left hn`). With `Finset.expect_eq_zero_iff_of_nonneg`,
   which itself needs no nonemptiness, the proof no longer wants it. The backward direction gets
   `Nonempty (Fin n)` for free from the `i` it is handed (`have : Nonempty (Fin n) := ⟨i⟩`).
2. **`scaleRoots_rootPoly`** lost `c ≠ 0`, which `dilate_rootPoly` had carried because of the
   `c⁻¹` in `dilate`. `scaleRoots` never divides: at `c = 0` it returns
   `p.leadingCoeff • X ^ p.natDegree`, which for a monic degree-`n` `p` is `Xⁿ`, and
   `rootPoly (0 • α) = ∏ (X - C 0) = Xⁿ`. Both sides agree, so the lemma holds for every `c`.
3. **`balance_add_const`** replaces `mean_add_const [NeZero n]`. The mean statement genuinely needs
   the instance (`n = 0` gives `0 = 0 + a`), but the *centered* statement does not: at `n = 0` both
   sides are functions out of an empty type. `variance_add_const` is now one `rw` from it, instead
   of a case split on `n`.

Hypotheses checked and **kept** because they are needed: `RealRooted.of_mul_left`'s `q ≠ 0`
(`p * 0 = 0` splits for every `p`), `sortedRoots_monotone`'s `n ≤ p.roots.card`,
`rootPoly_sortedRoots`'s `Monic`, `rootMultiplicity_derivative_le_one`'s `¬ p.IsRoot t`.

### The one real cost: `rw` does not see through the `abbrev`

`RealRooted` is an `abbrev` for `Polynomial.Splits`, and the file's docstring has always claimed
that "every Mathlib lemma about `Splits` applies directly". That is true for `exact`, `apply` and
`refine`, which unify at default transparency, but **not for `rw`**, which matches syntactically:
`rw [splits_iff_card_roots]` fails on a goal displayed as `RealRooted p` with
`Did not find an occurrence of the pattern Splits ?m`. This is the reason the project had its own
`realRooted_iff_card_roots` in the first place. Two call sites were affected and both rephrase
cleanly as `refine splits_iff_card_roots.2 ?_` (`realRooted_rootPoly`, `RealRooted.derivative`).
Written into the book's `ms:realrooted` leannote so the next session does not rediscover it.

### Lean files after the change

* `Polynomial/RealRooted.lean` — `RealRooted`, `SimpleRooted`, `of_mul_left`, `of_mul_right`
  (the last two now one `(splits_mul'.1 h).1.resolve_right hq` each, instead of a case split).
* `Polynomial/RootVector.lean` — unchanged except the two `card_roots` call sites.
* `Polynomial/Statistics.lean` — `variance` (defined as `𝔼 i, Fintype.balance ρ i ^ 2`),
  `variance_eq_sum_div_card`, `sum_sq_eq_sum_sq_balance_add`, `variance_nonneg`,
  `variance_eq_zero_iff`, `variance_comp_perm`.
* `Polynomial/Affine.lean` — `taylor_rootPoly`, `scaleRoots_prod_X_sub_C`, `scaleRoots_rootPoly`,
  `balance_smul`, `balance_add_const`, `variance_smul`, `variance_add_const`.
* `Polynomial/Rolle.lean` — unchanged except the two call sites.

`lake build` clean (2111 jobs), every file silent under `lake env lean`, no `sorry`.

### Book changes (all in the same session, as `CLAUDE.md` requires)

Three milestone boxes rewritten (`ms:realrooted`, `ms:statistics` — retitled "Variance of a root
vector" — and `ms:affine`) with new leannotes explaining the `abbrev`/`rw` caveat, the `expect`
conventions at `n = 0`, and why `scaleRoots` needs no hypothesis. Eight *planned* listings in
chapters 3–8 and appendix A.1.3 that named the deleted definitions were renamed:

| file | change |
|---|---|
| `chapter-3/section-3/subsection-1.tex` | `translate_conv`/`dilate_conv` → `taylor_conv`/`scaleRoots_conv`, the latter with no `c ≠ 0` |
| `chapter-4/section-1/subsection-3.tex` | `inner_center_score` → `inner_balance_score` |
| `chapter-4/section-3/subsection-3.tex` | `mean_sortedRoots_heatPoly` → `expect_sortedRoots_heatPoly` |
| `chapter-6/section-1/subsection-3.tex` | `defect`: `2 * n * mean u * mean v` → `2 * n * (𝔼 i, u i) * (𝔼 i, v i)` |
| `chapter-7/section-3.tex` | `sum_sq_center_rootMap` → `sum_sq_balance_rootMap`; `center` → `Fintype.balance` |
| `chapter-7/section-2/subsection-1.tex` | `curvePoly_center_velocity` → `curvePoly_balance_velocity`, `translate` → `taylor` |
| `chapter-8/section-1/subsection-1.tex` | `IsHermiteRoots` via `taylor`; `center α` → `Fintype.balance α` |
| `chapter-5/section-1/subsection-1.tex`, `chapter-A/section-1/subsection-3.tex` | cross-reference and file table |

All 17 new or changed book statements were checked in a scratch file outside the repo
(`BookShapes.lean`, stubs for `conv`, `score`, `rootMap`, `jacobian`, `curvePoly`, `heatPoly`) and
elaborate against the pinned Mathlib. The `𝔼` binder parses as expected in
`(𝔼 i, u i) + 𝔼 i, v i`.

### A second silent-typesetting failure, found and guarded

Adding `𝔼` to the book exposed a bug that has nothing to do with `listings`. The mono font is
DejaVu Sans Mono, which has no `𝔼` (U+1D53C); `papers/preamble.tex` gives it a luaotfload fallback
to `latinmodern-math.otf`, which does. The fallback works in normal text and inside `lstlisting`
— but **not inside `\lean{}` and `\file{}`, which are `\path`**. There the character is dropped
from the PDF and LuaTeX only writes `Missing character:` into `main.log`, as a warning, so the
build succeeds with the character simply missing. Reproduced in a three-line LuaLaTeX file:
`\texttt{𝒟 𝔼 ℓ}` typesets, `\path{𝒟 𝔼 ℓ}` silently loses all three.

`check-listings.py` cannot catch this — the character *is* in `\lstuniRanges`; it is the font, not
the char table. The guard added instead is `make check-glyphs`, which greps `main.log` for
`^Missing character:` after LuaLaTeX and fails the build. It needs no font parsing and no range
table to keep in step, and it catches every dropped glyph from any cause. `make` now runs it as
the last step of the `main.pdf` recipe. It earned its place immediately: it failed the very next
build, on the sentence in the appendix where I had written the three example characters inside
`\lean{}`. Negative test with an injected log line also fails as expected.

The two prose uses of `𝔼` inside `\lean{}` were rewritten (the notation is shown in the listings
just below, where it renders correctly); the examples in the appendix rule use `\texttt{}`.

### Verification

* `lake build` — 2111 jobs, no errors, no warnings; every file silent under `lake env lean`; no `sorry`.
* `make` in `papers/` — `check-listings` 173 files clean, LuaLaTeX 0 errors, 0 undefined
  references, `check-glyphs` clean, 119 pages, **13 overfull boxes, the same count as before this
  session's changes** (a 14th appeared when the new appendix file-table row overflowed the page
  by 173pt and was removed by shortening the row).
* Page 25 of the rebuilt PDF rendered and inspected: `𝔼 i, Fintype.balance ρ i ^ 2` typesets in
  the right order with the glyph present.

### `CLAUDE.md`

Added the standing "use Mathlib's definition, keep hypotheses minimal" rule with the was/is table
above, a note that Lean's `x/0 = 0`, `0⁻¹ = 0` and empty-`Finset` conventions usually make `n = 0`
come out right so `[NeZero n]` is more often a proof artifact than a statement, the `\path` glyph
trap, and `make check-glyphs`. The book's maintenance rules (Appendix A.2.2) gained the matching
two entries.

### Open `sorry`s

None.
