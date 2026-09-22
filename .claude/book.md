# The book (`papers/`)

Layout the user has fixed: `papers/main.tex` includes `papers/chapter-X/section-Y.tex`, which
includes `papers/chapter-X/section-Y/subsection-Z.tex`. Chapters are numbered `chapter-1` …
`chapter-15` plus `chapter-A` (appendix); chapters 12–14 are the three subprojects (Walsh,
Fujie, Helton–Vinnikov) and 15 is the outlook. `preamble.tex` defines the `milestone`,
`assumption` and `leannote` boxes and the `\lean{}` / `\file{}` macros. LuaLaTeX is required
(Unicode in Lean listings); build with `make`.

Milestone boxes are `\begin{milestone}[label=ms:slug]{Title}{planned/File.lean}` and are referred
to as `Milestone~\ms{ms:slug}` (number only) or `\cref{ms:slug}`. Never write a milestone number
by hand: the numbers are per-chapter counters and were badly out of sync before labels were
introduced (session `records/20260913_070100`). Every new box gets a label. Every Lean statement
displayed in the book is expected to elaborate against the pinned Mathlib; check new ones in a
scratch file with stubbed definitions before adding them (see the same record). Every box has a
`\deps{...}` line naming the milestones it needs; the dependency graph (Figure 1.1, drawn by hand
in TikZ in `chapter-1/section-3/subsection-1.tex`) is the transitive reduction of those lines
grouped by theme, so a changed `\deps` line means rechecking the arrows into that node. Pages of
the PDF can be rendered for inspection with `gs -sDEVICE=png16m -r110 -dFirstPage=N -dLastPage=N
-o out.png main.pdf`.

Purpose and audience: the book is the formalization *plan and explanation*, readable by
undergraduates and early graduates. Each subproject gets its own chapter. Each milestone gets its
definitions, the lemmas it needs, why they are stated the way they are in Lean (e.g. which Mathlib
notion of polynomial roots is used), and the correspondence to the paper's numbering. Keep the
book in sync with the Lean code, following its own maintenance rules (Appendix A.2.2): when a
milestone is done its box gets a status line naming the declaration and the session record; when a
Lean statement changes shape, the box changes in the same session; when an assumption is
discharged its orange box becomes blue and its consumers' status lines are updated; new files go
into the file table and the library root.
