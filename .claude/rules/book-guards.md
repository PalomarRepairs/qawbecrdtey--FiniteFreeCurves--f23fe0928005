---
paths:
  - "papers/**"
---
# Silent failure modes of the book build

`make` in `papers/` runs guards that fail the build on failures that are otherwise silent; each
also runs alone: before LuaLaTeX `make check-listings`, `check-static`, `check-voice`,
`check-generated` (Appendices A and C match `gen-statement-map.py`/`gen-library-tables.py`; it and
`check-static` run on every `make`, since the Lean files and `formalization.yaml` are not
prerequisites of `main.pdf`); after it `check-glyphs`, `check-overflow`, `check-hbox`; and, after
`lake build`, `make check-lean`. The em-dash, `\cref`-list, `\ref`-in-a-listing, bibliography-key
and cross-reference items below are caught by no guard: **render every page a change touches**
(`gs -sDEVICE=png16m -r200 -dFirstPage=N -dLastPage=N -o out.png main.pdf`), at 400 dpi before
believing the eye. A character missing from `pypdf`'s `extract_text()` is really dropped.

- **Unicode in listings** (`tools/check-listings.py`). `listings` handles only ≤ U+00FF;
  `preamble.tex` extends it with `\lstuniRanges`, and a character outside those blocks is
  silently misplaced (`α( : …` for `(α : …`). Extend `\lstuniRanges` and the script's `RANGES`
  together.
- **A Lean excerpt that is not the library's** (`tools/check-lean.py`, static): every
  `leanexcerpt` must occur verbatim in its file; a `\file{}` must exist; no bare `lstlisting`;
  no `\decl`/`\lean`/`\file` inside math (it breaks the environment: `! Extra \endgroup`, then
  every math character in the text font). `--lean` (`make check-lean`) resolves every `\decl`
  and compiles every `leanexample`; it reads the built library, so build first.
- **History in the prose** (`tools/check-voice.py`): see `.claude/book.md`, requirement 1.
- **No glyph** (`make check-glyphs`). The mono font (DejaVu Sans Mono) falls back to
  `latinmodern-math.otf` in `\texttt` and in listings, **not inside `\decl`, `\lean`, `\file`**
  (they are `\path`). DejaVu lacks `𝓝 𝔼 𝕜 ⦃ ⦄ ⋃ ⨅`: write such code with `\texttt{…}` or in a
  listing. `⸨⸩` (U+2E28/9) and `⧸` (U+29F8) have no glyph anywhere: elide them from excerpts,
  write `(LaurentSeries K)[X]` and `HasQuotient.Quotient A I` in prose.
- **Off the bottom of a page** (`make check-overflow`). A `tabular` cannot break across pages
  and silently loses its last rows: any table that can grow is a `longtable`.
- **Off the right margin** (`make check-hbox`). A tcolorbox title bar *clips*: keep box titles
  short. A `tabular` must fit the **15.8cm** text block (`p{}` columns plus `\tabcolsep`s);
  a display — narrow the `\qquad`s or split it; a TikZ node — give it a `text width`.
- **An em-dash `---` at the start of the line after `\decl{…}`/`\lean{…}`** is dropped; keep it
  on the same line as the closing brace.
- **A `\cref` list broken across a source line** (`\cref{a,⏎b}`) looks up the label ` b` with a
  leading space: undefined.
- **`\ref{…}` inside a listing** is typeset literally.
- **The declaration index** is `\footnotesize`, `\raggedcolumns`, `columnsep=18pt`
  (`preamble.tex`): a long camelCase name cannot break inside `\path`, and a balanced column
  overflowed by 3pt; a still longer name will need the same treatment.
- **Two copies of a bibliography key** in `refs.bib`: biber keeps one silently.
- **Cross-reference type**: all theorem-like environments share one counter; `\cref` names them
  correctly only because of the `\crefalias` hook in `preamble.tex` (without it every lemma
  prints as "Theorem").
