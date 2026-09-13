# Session 2026-09-13 ~07:01 UTC — `/init` revisited: three subprojects

(Timestamp approximate: the first command of the session ran at 07:02:19 UTC, the prompt was sent
about a minute earlier.)

## Prompt

`/init` with the note:

> I also created two new directories `Walsh/` and `Fujie/`. These two will work similarly as
> `HeltonVinnikov/`, so that they will become separate projects from `FiniteFreeCurves`.

## State at start

- One commit (`e0beb40`, the `/init` session's output). `papers/` and
  `records/20260912_082729/` untracked (the book session's output).
- Empty directories `HeltonVinnikov/` (created 2026-09-12 by the user), `Walsh/` and `Fujie/`
  (created 2026-09-13 06:59 by the user), all at the repository root, all outside
  `FiniteFreeCurves/`. None is mentioned in `lakefile.toml`.
- The previous `CLAUDE.md` and the whole book place Helton–Vinnikov under
  `FiniteFreeCurves/HeltonVinnikov/` and plan Walsh and Fujie as single files
  `FiniteFreeCurves/Convolution/Walsh.lean` and `Fujie.lean`.

## What was done

Rewrote `CLAUDE.md` (no Lean code touched). Changes relative to the previous version:

1. **Layout section replaces the Helton–Vinnikov section.** The three external theorems
   (Walsh, Fujie, Helton–Vinnikov) are each a separate subproject in its own top-level directory
   with its own Lean library and book chapter. The single-named-assumption policy, the
   "leave the statement unchanged unless recorded" rule and the no-`axiom` rule now apply to
   all three uniformly.
2. **Import direction spelled out.** The subproject statements are phrased with the main
   library's foundational definitions (`RealRooted`, `⊞[n]`, `IsMonicTernaryForm`), so the
   subprojects import the foundational modules of `FiniteFreeCurves/` and the downstream
   modules import the subprojects' statement modules; the graph must stay acyclic. This is a
   consequence of the user's decision plus the book's statement shapes, not a new decision.
3. **Lake wiring flagged as pending.** `lakefile.toml` still has one `[[lean_lib]]`; the first
   session that adds code to a subproject must add its library, root module and default
   target. Not done in this session because the directories are empty and an empty library
   with no root module would break `lake build`.
4. **Book flagged as stale** on the file paths of the three assumptions (§1.2.3, §3.4.1,
   §3.4.2, §12.2.1, Appendix A.1.3, Chapter 12) and on Walsh/Fujie lacking their own chapters.
   Not fixed in this session: the prompt was `/init`, and the book edit touches a dozen files
   and a chapter reorganisation, which is a task of its own.
5. Added: `make` / `make clean` for the book, the scratch-file trick for elaboration-checking
   statements, the Mathlib pitfalls found in the book session (antidiagonal name, notation
   precedence, `Splits` signature), a "Book" column in the results table, pointers to the book's
   dependency graph / correspondence tables / maintenance rules, and a note that the book's
   representation decisions are binding unless a session records a reason to change them.
6. Kept unchanged: commands, loogle usage, PDF extraction, lakefile conventions, git rule
   (never commit; branch `master`), records rule.

Checked for Cursor / Copilot / Codex / Gemini configuration files: none present.

## Lean code written

None. No `sorry`s in the repository.

## Open items for the next sessions

- Add `[[lean_lib]]` entries and root modules for `Walsh`, `Fujie`, `HeltonVinnikov` when the
  first file is created in each; add them to `defaultTargets`.
- Update the book to the root-level subproject layout and give Walsh and Fujie their own
  chapters (currently they are §3.4.1–3.4.2 of the convolution chapter).
- Decide whether the subproject statement files should be named `Statement.lean` uniformly
  (CLAUDE.md says "planned", following the Helton–Vinnikov plan in the book).

## Follow-up prompt (same session)

> Please update the book to the new subproject layout.

### What was done

**Restructured Part VI** into "The three subprojects" with one chapter per external theorem,
each with the same three-section shape as the existing Helton–Vinnikov chapter (the theorem and
what the project needs / the interface, consumers, easy cases / proof strategies and plan):

- `chapter-12/` **Walsh's theorem** (new, 12 files). Coincidence theorem and its derivation from
  Grace–Walsh–Szegő written out; the assumption box (`RealRooted.conv`, `Walsh/Statement.lean`);
  consumers; easy cases (point mass, degree two via discriminant additivity
  `Disc(p ⊞₂ q) = Disc p + Disc q`); routes: GWS restricted to half-planes (recommended) vs.
  Borcea–Brändén real stability; file plan.
- `chapter-13/` **Fujie's atom theorem** (new, 12 files). Free-probability motivation
  (Bercovici–Voiculescu atoms), the eigenspace-intersection heuristic for the lower bound; the
  assumption box (part (ii) only, `Fujie/Statement.lean`); part (i) is proved in the main library
  via Theorem 6.1; consumers; easy cases; proof strategies marked explicitly provisional (the
  source `Fuj26` has not been read; the derivative-induction reduces (ii) to the double-root case).
- `chapter-14/` Helton–Vinnikov: moved from `chapter-12/` (`\input` paths updated), file paths
  changed from `FiniteFreeCurves/HeltonVinnikov/` to `HeltonVinnikov/`, hard-coded "Chapter 12" in
  the `sorry` comment replaced by words.
- `chapter-15/` Outlook: moved from `chapter-13/`.

**Chapter 3 §3.4** keeps the theorem statements (`thm:walsh`, `thm:fujie`, `cor:fujie-simple`,
used everywhere) and replaces the two assumption boxes by two *main-library* milestone boxes:
`Convolution/RealRooted.lean` (root-vector form of Walsh; Milestone 3.8) and
`Convolution/Atoms.lean` (the corollary in its two forms; Milestone 3.9). These are the single
importers of the subprojects' statements, mirroring `Curve/Defect.lean` for Helton–Vinnikov.

**Chapter 1**: policy box rewritten for three subprojects; new §1.2.4 "The three subprojects"
(four Lake libraries table, one-statement/one-file/one-importer rule, import direction, note that
the lakefile entries are not yet written); dependency graph nodes cite chapters by `\ref`;
stage list has Stages W, F, H with recommended order W → F → H; namespaces note in §1.4.3.

**Appendix A**: statement table rows for Walsh / Fujie (i) / Fujie (ii) / HV; milestone table
rewritten with label references; file table split into main library and subprojects; status table
gets a row for the empty subproject directories; maintenance rules mention the four root modules
and the label rule.

### Milestone numbering bug found and fixed

The book referred to milestones by hard-coded numbers (`Milestone~4.12`), and these were out of
sync with the rendered counters: chapter 3 counted the Walsh/Fujie assumption boxes as milestones
(references to 3.8, 3.9 with 7 boxes rendered), chapter 4 referred to 4.12/4.13 with 11 boxes
rendered (two phantom boxes: one after "Information quantities", one in the merged
"Properties of H" box), chapter 7 referred to 7.7 with 6 boxes rendered (one phantom before
Corollary 1.3). The mapping mental → rendered was reconstructed from the dependency lists
(script in this session; per-chapter piecewise shift, phantoms mapped to the box they were merged
into) and every one of the 68 boxes got a `label=ms:slug`; all 70 numeric references were
replaced by `\ms{ms:slug}` (`\ref`), so the numbers are now generated. `preamble.tex`: the
`milestone` environment takes an optional tcolorbox argument, steps the counter in `code=`
(a `\refstepcounter` inside `title=` does not survive its group), `\crefname{milestone}` added,
`\ms` defined. The mapping was verified box by box against the dependency semantics
(e.g. Milestone "score transport" no longer cites itself). Residual risk: a reference whose
intended target was a phantom box was mapped to the box it was merged into; those are
`ms:perm`, `ms:info`, `ms:heatpoly-props`, `ms:splitlocus`.

### Results

- `make` from clean: 0 errors, 0 undefined references, 116 pages (was 103). Overfull boxes: max
  7.5pt (one wide status-table row fixed with `p{}` columns).
- Rendered numbers checked from the PDF text: 3.8/3.9 are the new consumer boxes, 12.1/13.1/14.1
  the easy-case boxes, 15.1 the conjecture; no `??`.
- **Lean elaboration check**: the 13 new statements (Walsh interface + easy cases, Fujie
  interface + easy cases, the two consumer files) typecheck against Mathlib v4.33.1 in a scratch
  file with stubbed `RealRooted`, `SimpleRooted`, `conv`, `rootPoly` (scratchpad
  `NewStatementsCheck.lean`, not in the repo); Mathlib's `discrim` (root namespace,
  `Mathlib/Algebra/QuadraticDiscriminant.lean`) with `quadratic_eq_zero_iff`,
  `exists_quadratic_eq_zero`, `discrim_eq_zero_iff` confirmed by grep.
- `refs.bib`: added `BB09` (Borcea–Brändén, Invent. Math. 177, 2009).
- `CLAUDE.md`: book section replaced (chapters 12–15, label rule, consumer files).

### Claims from memory, flagged in the book as "verify against the sources"

The proof descriptions in §12.3 (GWS induction, MSS's use of Borcea–Brändén) and all of §13.3
(Fujie's argument is unknown to this draft). The MSS matrix-expectation formula and the
Bercovici–Voiculescu atom rule are stated as facts; the latter is standard, the former is
Theorem 1.2-ish of MSS22 and should be cited precisely when the Walsh chapter is next edited.

### Not done

- `lakefile.toml` still declares one library (deliberate; see the first part of this record).
- Statements in chapters 9–11 remain unchecked shapes, as before.

## Follow-up prompt 2 (same session): Figure 1.1

Prompt: check that Figure 1.1 (milestone dependency graph) is correct, and redraw it so that
arrows no longer pass through nodes.

### Check

The graph was recomputed from the `\deps{...}` lines of all 68 milestone boxes (grep over
`begin{milestone}` / `\deps{`), grouping milestones into the figure's nodes and taking the
transitive reduction. Findings:

- Every arrow in the old figure was supported by some `\deps` line.
- Five dependencies were missing and not implied by transitivity: score → Hermite
  (`ms:heatpoly-props` needs `ms:score-logderiv`, `ms:info`); root map → pencil
  (`ms:eigvelocity` needs `ms:roots-smooth`); curve → incidence lemmas (`ms:lemma33` needs
  `ms:curvepoly`); root map → strict contraction (`ms:thm51`, `ms:thm52`); root map → tangent
  convolution (`ms:thm61-branches` needs `ms:roots-smooth`).
- Two boxes cited themselves, a leftover of the numbering repair: `ms:thm43` listed
  `\ms{ms:thm43}` (now `ms:weighted-fisher`, which its proof uses via
  `cor:weighted-fisher-eq`), and `ms:thm44` listed `\ms{ms:thm44}` (now `ms:thm43`, entropy
  concavity, which the proof of Theorem 4.4 invokes). Both are in `chapter-8/section-2/`.

### Redraw

`chapter-1/section-3/subsection-1.tex` rewritten. Design choices:

- The figure is now the **transitive reduction** of the theme-level graph (stated in the
  caption and text). Walsh and Fujie point at the convolution node, because they enter the main
  library only through `ms:conv-realrooted` / `ms:conv-atoms` (Ch. 3); the direct consumers of
  each external theorem are listed in the prose next to the figure instead.
- Two node merges to make a planar drawing possible: "Pencil calculus" merged into the curve
  node (Ch. 5), "Lemmas 3.3, 3.4" merged into the split-classification node (Ch. 7). The
  chapter 7 passage that said Theorem 1.2 "hangs below the incidence node" now says it hangs
  below the curves node, next to the defect node (`chapter-7/section-2/subsection-2.tex`).
- Nodes placed on an explicit 5×7 grid (`x=31.5mm, y=-21mm`) chosen so that no straight arrow
  crosses another arrow or touches a node; verified by rendering the page with Ghostscript
  (`gs -sDEVICE=png16m`) and inspecting it. Chapter numbers in the nodes are `\ref{ch:...}`.
- Hyphenation inside nodes disabled via
  `font={\footnotesize\hyphenpenalty=10000\relax\exhyphenpenalty=10000\relax}`; the `\relax`
  is required, otherwise TeX's number scanner runs into TikZ's following tokens and the text
  "0pt plus2em" appears in every node. `hyphenpenalty` is not a TikZ key (pgfkeys error).

Also added: maintenance rule 7 in Appendix A.2.2 (figure derived from `\deps` lines) and a
matching note plus the `gs` rendering command in `CLAUDE.md`.

### Results

`make` from clean: 0 errors, 0 undefined references, 117 pages; figure on page 15 of the PDF
(book page 7) checked visually. No commit made.
