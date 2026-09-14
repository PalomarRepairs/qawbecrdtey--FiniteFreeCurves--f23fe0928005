# Session 20260914_082611 — code review of the Walsh session's output

## Prompt

One prompt, a slash command:

```
/code-review xhigh --fix
```

No target argument, so the review target was the working tree as it stood after session
`records/20260914_055709` (which is itself still uncommitted): the Walsh subproject, the two new
`FiniteFreeCurves/Convolution/` modules, and the book edits that went with them. `xhigh` effort,
`--fix` to apply the findings afterwards. The review ran as a background subagent; this record is
written by the parent session.

## What the review covered

592 lines of new Lean across five new modules (`Convolution/Def.lean`,
`Convolution/Covariance.lean`, `Walsh/{Laguerre,Polarization,Coincidence,Statement}.lean`) plus
the ~30 modified book files. The mathematical content was hand-checked against the book and the
paper — the coefficient formula and its `n - k` truncated-subtraction guards, the
differential-operator form `conv_eq_sum_iterate_derivative`, the three pairing identities,
Laguerre's theorem and the disk-convexity inequality, and the two-half-plane argument that closes
`Walsh.realRooted_conv`.

**No mis-stated theorem was found.** Every finding is a documentation, book-sync or cleanup
defect. This is the expected outcome for a `sorry`-free build, but it is worth recording as a data
point for the autoformalization experiment: the previous session's *mathematics* survived an
adversarial re-reading, while its *bookkeeping* did not.

## Findings and what was done about them

Fourteen findings. Seven were fixed, seven deliberately skipped.

### Fixed

1. **Figure 1.1 still showed Walsh as an assumption**
   (`papers/chapter-1/section-3/subsection-1.tex`). The `walsh` node was `\node[ext]` (orange =
   external theorem taken as an assumption) while §1.2.3, §1.2.4, §3.4.1, §3.4.3, ch. 5, ch. 12
   and Appendix A.2.1 all already said it was proved. This is exactly the failure the CLAUDE.md
   rule "when an assumption is discharged its orange box becomes blue" exists to prevent, and the
   figure is the one place in the book drawn by hand rather than generated, so nothing caught it.
   Fixed: node `ext` → `box`, and both the §1.3 intro paragraph and the caption rewritten so that
   orange now reads "still an assumption" and Walsh is called out as the external theorem that has
   been proved. Fujie and Helton–Vinnikov stay orange. Verified by rendering page 7 with `gs`.
2. **False claim in `Convolution/Covariance.lean`'s module docstring**: it said the identity "is
   the identity the Walsh subproject uses". Nothing under `Walsh/` imports `Convolution.Covariance`
   and nothing references `pow_X_sub_C_conv`; the diagonal restriction Walsh actually uses is
   `Walsh.pair_X_sub_C_pow`, proved directly from `Polynomial.coeff_X_add_C_pow`. The docstring now
   says so explicitly, including that the module is currently unconsumed.
3. **`Nat.cast_choose` re-derived by hand, twice** — as `hc` in `Walsh/Coincidence.lean` and as
   `hc2` (with a helper `h3` existing only to support it) in `Convolution/Covariance.lean`. Mathlib
   has it (`Mathlib/Data/Nat/Choose/Cast.lean`), and the previous session's own record already
   lists it at line 123 as found-and-used — so this was a lemma the project had already indexed and
   then re-proved anyway. Both sites now call `Nat.cast_choose K (show k ≤ n by …)`; 10 lines → 2.
4. **13 declarations with no docstring** (10 in `Def.lean`, `coeff_polar` in `Laguerre.lean`,
   `coeff_shiftPoly` / `natDegree_shiftPoly_le` in `Coincidence.lean`). The five pre-existing
   `Polynomial/` modules were at 39/39; the new modules dropped to 39/52. Docstrings added.
5. **Trailing whitespace** at `Walsh/Laguerre.lean:62` and `Convolution/Covariance.lean:65` —
   `lake exe lint-style` fails a file on this, and Appendix A.2.1 now claims the library is
   linter-clean. Stripped.
6. **The `ms:conv-def` listing did not elaborate** (`papers/chapter-3/section-1/subsection-1.tex`):
   it omitted the `variable {K}` line the file has between `convWeight` and `conv`, so as displayed
   `conv` takes `K` explicitly and the `⊞[n]` notation would fail to elaborate (`n : Type*`); it
   also showed `noncomputable def convWeight` where the file has `def`. Both fixed.
7. **The `ms:rootpoly` listing had the wrong implicit-argument order**
   (`papers/chapter-2/section-2/subsection-1.tex`): the book put `{R} [CommRing R] {n}`, the file
   has `{n} {R} [CommRing R]`. Listing now matches the file exactly.

Two corrections were also made to the *previous* session's record,
`records/20260914_055709/summary.md`, since it is the project's index of what happened:

- its follow-up section claimed `#min_imports` and `#lint` "were left in place" in
  `Convolution/Def.lean`; no file in the tree contains either command. The note now says they were
  run and removed, which is what the tree shows and what CLAUDE.md requires ("never leave
  `import Loogle...` in a committed module — it is a search tool, not a dependency").
- its line counts were wrong (614 → 593 for the subproject; Laguerre 230 → 224, Polarization
  197 → 184, Coincidence 107 → 105). Corrected, and re-checked after this session's own edits, so
  they are accurate as of now.

### Skipped, with reasons

- **Three tactics for one class of goal**: `grind` ×14 in `Def.lean`, `lia` ×14 in
  `Laguerre`/`Polarization`/`Covariance`, `omega` ×5 in `Coincidence`, all discharging `Nat`
  linear-arithmetic side conditions. Real inconsistency, but normalising it means editing 33 sites
  in four proved files for no behavioural gain, and there is no CLAUDE.md rule naming a house
  tactic. **Left for the user to decide**: if a house tactic is wanted, that decision should be
  recorded in CLAUDE.md and applied once, not drifted into.
- **Redundant `public import`s in `Walsh/Statement.lean`** (`Polynomial.RootVector` and
  `Convolution.Def` are already re-exported by `Walsh.Coincidence` on the line above). Importing
  what a file directly uses is defensible style.
- **`(-1 : ℂ)^k * (-1)^k = 1` proved twice** (`Polarization.lean:53`, `Coincidence.lean:80`),
  **`pair_ne_zero`'s `∀ n g` inside the proposition** rather than as binders with
  `induction n generalizing g`, and **`open scoped BigOperators`** (a no-op at this Mathlib
  version) in all four new files. Each edits a working proof for ~2 lines of gain.
- **Replacing `shiftPoly` with `q.comp (C x - X)`**: considered and rejected. The previous
  session's record already documents that Mathlib has no coefficient lemma for `p.comp (-X)`,
  which is precisely why the explicit Hasse-derivative sum was written.

## Verification

- `lake build` → 2899 jobs, completed successfully. No `sorry`, no warnings.
  `grep -rn sorry` over `FiniteFreeCurves/`, `Walsh/` and the two roots: nothing.
- `make -C papers` → `check-listings: 173 files, every listing character is covered`;
  `check-glyphs: every character reached the PDF`; 0 undefined references; 13 overfull boxes
  (unchanged from before the session); 123 pages. Figure 1.1 and the changed listing page
  rendered with `gs` and inspected.
- Re-verified independently by the parent session after the subagent finished: build clean,
  both book guards clean, no trailing whitespace anywhere under `FiniteFreeCurves/` or `Walsh/`,
  both `Nat.cast_choose` call sites present.

## Open `sorry`s

None in the Lean that exists. The two undischarged subproject statements are still *unwritten*
rather than stubbed: `Fujie/` and `HeltonVinnikov/` remain empty directories with no
`[[lean_lib]]` entry, as before this session.

## Mathlib lemmas

- **Found and used:** `Nat.cast_choose` (`Mathlib/Data/Nat/Choose/Cast.lean`),
  `(K) (h : a ≤ b) : (b.choose a : K) = b ! / (a ! * (b - a)!)`, for `[DivisionSemiring K]
  [CharZero K]`. Added to the previous session's found-and-used index as well, so a third session
  does not re-derive it.
- **Confirmed absent:** nothing new. The previous session's "missing" list stands.
- `open scoped BigOperators` confirmed to be a no-op at the pinned version — the `∑`/`∏` notation
  is in the root namespace. Worth remembering before copying the line into a new file.

## Process notes

- This session changed files in the working tree only: Lean (`Convolution/Def.lean`,
  `Convolution/Covariance.lean`, `Walsh/Laguerre.lean`, `Walsh/Coincidence.lean`), book
  (`chapter-1/section-3/subsection-1.tex`, `chapter-2/section-2/subsection-1.tex`,
  `chapter-3/section-1/subsection-1.tex`) and the prior session's record. **No commits**, per
  CLAUDE.md. The tree therefore now carries two uncommitted sessions' worth of work
  (20260914_055709 and this one).
- The one finding that mattered — Figure 1.1 — was a hand-drawn TikZ figure that no guard covers.
  `make`'s two guards catch Unicode failures, not staleness. When an assumption is discharged, the
  figure has to be checked by eye; that is now stated in the §1.3 prose itself, which should make
  the next discharge (Fujie or Helton–Vinnikov) harder to miss.

---

## Follow-up prompt

> I'd like to avoid using `omega` everywhere. Place `lia` and `grind` in proper places.

This settles the one finding the review had deliberately left open (see "Skipped", first item).

### The rule, and where it comes from

`lia` is not a Mathlib tactic — it is Lean core's, and its own docstring
(`Init/Grind/Tactics.lean:327`) states the convention exactly:

> `lia` solves linear integer arithmetic goals. It is a implemented as a thin wrapper around the
> `grind` tactic, enabling only the `lia` solver. Please use `grind` instead if you need
> additional capabilities.

So the split is not a matter of taste: `lia` *is* `grind` with every solver but linear integer
arithmetic switched off. The house rule adopted, and now written into CLAUDE.md under "Lean
conventions":

- **`lia`** for every `ℕ`/`ℤ` side goal, truncated subtraction included. This is the `omega` niche.
- **`grind`** only for a goal that needs a solver `lia` does not have — case splitting, congruence
  closure, ematching — with a comment saying which.
- **`omega`** not at all.

The narrow tactic is preferred because it documents the step as *only* arithmetic, and because an
edit that later changes the goal's character then fails loudly instead of succeeding slowly.

### What was done

Every candidate site was converted and the result checked by the build, rather than judged by
reading. All 20 of the session's flagged sites took `lia` on the first attempt:

- `Walsh/Coincidence.lean` — 5 `omega` → `lia` (lines 55, 60, 67, 83, 86).
- `FiniteFreeCurves/Convolution/Def.lean` — 14 `grind` → `lia` (the `n - k` truncated-subtraction
  side conditions of `coeff_conv`, `X_pow_conv` and `conv_eq_sum_iterate_derivative`).
- `FiniteFreeCurves/Polynomial/RootVector.lean:101` — the one `grind`, whose twin on the same line
  was already `lia`.

The 8 `grind`s in `FiniteFreeCurves/Polynomial/Rolle.lean` were then tested as a separate stage,
since that file is committed and was not part of the review's target. All 8 also take `lia`,
including the `grind only` at the old line 111. Those proofs follow the pattern "gather four or
five facts with `have :=`, then finish"; the facts have non-arithmetic shape (`Multiset.card`,
`natDegree`, `Finset.card`) but the *goal* is a linear consequence of them, and `lia` treats the
non-arithmetic subterms as atoms. They were converted too, so the convention is uniform across the
library rather than holding only in the new files.

**Result: `omega` 0, `grind` 0, `lia` 47.** `grind` currently has no proper place in this library —
no goal in it needs a solver `lia` lacks. That is the honest outcome of the rule and is recorded as
such; `grind` is not to be reintroduced for uniformity's sake, only when a goal actually requires
it.

### Documentation kept in sync

- **CLAUDE.md**: new paragraph "Arithmetic side goals: `lia`, never `omega`" in the "Lean
  conventions" section, stating the rule, quoting the core docstring, and giving the current
  census. The pitfall note further down ("a `(by omega)` passed to a lemma whose index is still a
  metavariable sees no goal") now reads `(by lia)`; the trap is unchanged — it is a property of
  passing a tactic block to a lemma with an unresolved implicit, not of `omega`.
- **`papers/chapter-2/section-3/subsection-3.tex:20`**: the prose walking through the Rolle proof
  ended "\lean{omega} finishes"; now "\lean{lia} finishes", matching the file.
- **`papers/preamble.tex:91`**: the `lstdefinelanguage{Lean}` keyword list had `omega` and neither
  `lia` nor `grind`, so a future listing showing either would not have highlighted it. `omega`
  replaced by `lia,grind`.

No book listing displays a proof body, so no `lstlisting` needed changing.

### Verification

- `lake build` → 2899 jobs, completed successfully. No `sorry`, no warnings.
- Census re-run over `FiniteFreeCurves/` and `Walsh/`: `omega` 0, `grind` 0, `decide` 0, `lia` 47.
- `make -C papers` → `check-listings: 173 files, every listing character is covered`;
  `check-glyphs: every character reached the PDF`; 0 undefined references; 13 overfull boxes
  (unchanged); 123 pages.
- Backups of the four Lean files taken before the edit, in the session scratchpad, in case a
  conversion had to be reverted. None had to be.

### Files changed by this follow-up

`CLAUDE.md`, `FiniteFreeCurves/Convolution/Def.lean`, `FiniteFreeCurves/Polynomial/Rolle.lean`,
`FiniteFreeCurves/Polynomial/RootVector.lean`, `Walsh/Coincidence.lean`,
`papers/chapter-2/section-3/subsection-3.tex`, `papers/preamble.tex`. Still no commits.
`Rolle.lean`, `RootVector.lean` and the two book files are the first files touched this session
that were not already modified by session `20260914_055709`.
