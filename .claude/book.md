# The book (`papers/`)

An exposition of the paper **as formalized**, for undergraduates and early graduates reading
front to back. Three requirements (the user's) govern every page:

1. **Fresh writing about what exists**: the mathematics and the library as they stand, present
   tense. Never the project's history — no sessions, plans, milestones, decisions, "was dropped",
   the previous edition, `records/`. A design choice is justified mathematically or technically,
   never by who chose it. `papers/tools/check-voice.py` flags the vocabulary (`% voice-ok` marks a
   genuine use, e.g. Lean's "the user writes the argument").
2. **Follow the formalization, and mark every difference from the literature**: another route,
   dropped/added hypotheses, conventions, parts not formalized → blue `departure` box
   ("Formalization note"); anything the literature gets wrong or states incompletely → red
   `erratum` box ("Correction"), worded with exact measure (what the source says, why it is
   incomplete, the correct statement, where the library proves it). The audit behind them found
   no false theorem in any source, only imprecisions (paper: Fujie's recalled statement omits
   real-rootedness, eq. (4) without hypotheses, dilation at `c = 0`, undefined "trivial root";
   Hanselka: Lemma 3.4's extension classification, §5 positivity step, §7 Hermitian square,
   Theorem 4.1's field case). Mistakes of the formalization's own drafts are never reported.
3. **Readable by the target reader**: every term defined before use, background boxes for
   standard prerequisites (with textbook citations), worked examples in small degree, every Lean
   excerpt explained in prose.

**Layout.** `main.tex` holds the `\part`/`\chapter{…}\label{ch:…}` lines and includes
`chapter-N/section-0.tex` (the chapter overview) and `chapter-N/section-M.tex`, which include
`chapter-N/section-M/subsection-K.tex`; `frontmatter/preface.tex`. Parts: I orientation (1
introduction, 2 reading Lean); II convolution (3 real roots, 4 `⊞`, 5 Walsh, 6 Fujie); III
information (7 score, 8 Hermite/heat flow, 9 root map); IV the curve (10 forms and pencils, 11
defect, 12 split); V (13 equality, 14 contraction, 15 collisions, 16 real geometry); VI (17
outlook, App. A–C of the paper); VII Helton–Vinnikov (18 reduction, 19 trace forms, 20 Laurent
series, 21 assembly, 22 Riemann–Roch, 23 the curve and its powers, 24 divisibility). Appendices:
A statement map, B notes and corrections (automatic lists of the boxes), C module tables.
**The previous edition** (the formalization plan, with milestone boxes) is frozen in
`papers/old/` (`old/main_old.tex`, `make old`): never edit it, never cite it from the book.

**Mechanics** (`preamble.tex`).
- Lean code only as `\begin{leanexcerpt}{Path.lean}` — **verbatim** from that file, checked
  whitespace-insensitively; a line `-- ⋯` elides — or `leanexample` (compiled with `import
  Mathlib`, the five libraries, `open FiniteFree`). A bare `lstlisting` fails the build.
- `\decl{Name}` (checked to resolve with `FiniteFree Walsh Fujie HeltonVinnikov` open; else the
  full name; indexed), `\lean{code}` (unchecked), `\file{path}` (checked to exist), `\term{…}`
  (index of terms), `\paper{Theorem 1.2}` (cites `HH26`). Never `\decl/\lean/\file` in math or
  in a section/box title.
- Boxes: `\begin{departure}[label=dep:slug]{Title}`, `\begin{erratum}[label=err:slug]{Title}`,
  `\begin{background}{Title}`; titles short (a title bar clips). Theorem-like environments share
  one counter; the preamble aliases it so `\cref` names each correctly.
- Labels: `ch:` in `main.tex`; every other label carries its chapter's slug (`thm:conv-assoc`);
  cross-chapter references go to a chapter's main results and sections.

**Generated parts** — regenerate, never edit by hand (`make` fails when one is stale):
- Appendix A (`chapter-A/section-{1,2}/subsection-1.tex`) from `formalization.yaml`'s
  `alignment` by `papers/tools/gen-statement-map.py`; its table `BOOK` maps each alignment
  `source` to book labels, so a new or reworded entry needs a line there.
  `tools/check-formalization-yaml.py` checks every name in both tables against `alignment`.
- Appendix C (`chapter-C/section-1/subsection-*.tex`) from the module docstrings' title lines by
  `papers/tools/gen-library-tables.py`: rerun after adding, renaming or retitling a module.

**Keeping it in sync with the code.** A renamed, moved or reshaped declaration that the book
quotes fails `make` (excerpts, `\file`) or `make check-lean` (`\decl`, examples): fix the excerpt
and the prose around it. A new result the book should present goes in the chapter of its
subject, with an excerpt; a new difference from the literature gets its box there.

**Building and checking.** `make` in `papers/` always runs `check-static` and `check-generated`;
when `main.pdf` is stale it then runs `check-listings`, `check-static`, `check-voice`, LuaLaTeX
(latexmk, biber, makeindex for the two indexes), `check-glyphs`, `check-overflow`, `check-hbox`;
`make check-lean` (after `lake build`) resolves every `\decl` and compiles every `leanexample`
(no `sorry`). The silent failure modes are in `.claude/rules/book-guards.md`.
Render the pages a change touches and look at them.
