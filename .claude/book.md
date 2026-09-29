# The book (`papers/`)

The formalization's plan and explanation, for undergraduates and early graduates: for each
milestone its definitions, the lemmas it needs, why the Lean statement has its shape, and the
paper's numbering. Layout (fixed by the user): `papers/main.tex` includes
`chapter-X/section-Y.tex`, which includes `chapter-X/section-Y/subsection-Z.tex`; chapters `1`–`15`
plus `A`; 12–14 are Walsh, Fujie, Helton–Vinnikov, 15 the outlook. `preamble.tex` defines the
`milestone`, `assumption`, `leannote` boxes and `\lean{}`/`\file{}` (both `\path`). LuaLaTeX only;
the silent failure modes and the `make` guards are in `.claude/rules/book-guards.md`.

- Milestone boxes: `\begin{milestone}[label=ms:slug]{Title}{File.lean}`, cited as
  `Milestone~\ms{ms:slug}` or `\cref{ms:slug}`; never write a milestone number by hand; every box
  has a label and a `\deps{…}` line. Figure 1.1 (`chapter-1/section-3/subsection-1.tex`, TikZ by
  hand) is the transitive reduction of the `\deps` lines, so a changed `\deps` means rechecking
  its arrows.
- Every displayed Lean statement must elaborate at the pin: check new ones in a scratch file with
  stubbed definitions first.
- Keep the book in sync (its own rules, Appendix A.2.2): a finished milestone gets a status line
  naming the declaration and the record; a statement that changes shape changes its box in the
  same session; a discharged assumption's orange box turns blue; new files go into the file table
  (A.1.3) and the library root.
- The statement map, A.1.1 (`chapter-A/section-1/subsection-1.tex`), is reproduced under
  `alignment` in `formalization.yaml`; the checker fails when a `\lean{}` there is missing from it,
  so a change to that table changes the yaml in the same session.
