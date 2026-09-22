# Silent failure modes of the book build

**Unicode in Lean listings (the book).** `listings` only knows how to typeset characters up to
U+00FF. Anything above that used to be emitted before the characters it should follow, silently:
`(α : Fin n → ℝ)` printed as `α( : Fin n → ℝ)`, `t₀` as `₀t`, `hα` as `αh`. `papers/preamble.tex` now extends
listings' extended-character table over the code blocks Lean notation uses (`\lstuniRanges`);
a character outside those blocks reverts to the old behaviour with no warning, so
the check that `make` runs lists any such character, and `\lstuniRanges` and the
`RANGES` table in `papers/tools/check-listings.py` must be extended together. Fixed in
`records/20260914_003817`.

**Characters with no glyph (the book).** A second, unrelated silent failure: the mono font is
DejaVu Sans Mono, which lacks many of the characters Lean uses (`ℓ`, `𝒟`, `𝔼`, …).
`papers/preamble.tex` gives it a luaotfload fallback to `latinmodern-math.otf`, which covers them
— but only inside normal text and `lstlisting`. It does **not** apply inside `\lean{}` and
`\file{}`, which are `\path`: there the character is dropped from the PDF and LuaTeX only writes
`Missing character:` into `main.log`, so the build succeeds with the character simply absent. Use
such a character in an `lstlisting`, never in `\lean{}`. `make check-glyphs` greps the log and
fails the build on any dropped character. Found in `records/20260914_030224`.

**Content that runs off the page (the book).** A third silent failure: a `tabular` cannot break
across pages, so once one outgrows a page its remaining rows are simply absent from the PDF, and
LuaTeX says so only as `Overfull \vbox … while \output is active`. The file tables of Appendix
A.1.3 had been losing rows that way for several sessions (found in `records/20260917_180012`,
ninth part). They are `longtable` now — the package is loaded, and `\endhead` repeats the header
row — and **any table that can grow must be one**; `make check-overflow` fails the build on any
overfull `\vbox`.

**Content that runs off the *right* margin (the book).** A fourth silent failure, guarded since
`records/20260921_043053` by `make check-hbox`, which fails the build on any `Overfull \hbox` in
`main.log`. It is usually only ugly — but not always: **a `tcolorbox` title bar clips what does
not fit**, and Milestone 3.8's header had been losing the last characters of its file name
(`…/RealRooted.lea`) with nothing in the log but the overfull warning. The book is clean; keep it
so. Four shapes produce one, and the first two now cure themselves:

- prose holding a long unbreakable `\lean{}`/`\file{}` — `\emergencystretch=2em` in
  `preamble.tex` re-breaks it. That is TeX's third line-breaking pass, which runs *only* on a
  paragraph that would otherwise be overfull, so paragraphs that already fit are untouched: over
  the whole book it cost exactly one loose line (Definition 3.1, badness 1424, against 40
  pre-existing ones);
- a milestone header — `after title` uses `\path{#3}`, not `\texttt{\detokenize{#3}}`, so the
  path breaks after a `/` and the header wraps instead of clipping. Only a *title* so long that
  the path has no room left needs shortening (Milestone 3.8 became "Walsh for root vectors");
- a `tabular` whose column widths plus `\tabcolsep` exceed the **15.8cm** text block (a4paper,
  `margin=2.6cm`) — give it `p{}` columns that add up. Appendix A.1.1's `longtable` had been
  16.07cm wide in *every* row and chapter 3's assumption table used bare `lll`;
- a display — narrow the `\qquad` separators or split it with `gather*`.

Do not measure a header or a table by eye at 150 dpi; measure it with `\savebox` and
`\the\wd`, which is how the replacement title was chosen.
