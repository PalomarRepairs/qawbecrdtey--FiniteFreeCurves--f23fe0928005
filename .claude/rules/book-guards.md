---
paths:
  - "papers/**"
---
# Silent failure modes of the book build

`make` in `papers/` runs four guards, each of which fails the build on a failure that is otherwise
silent; each also runs alone (`make check-listings`, `check-glyphs`, `check-overflow`,
`check-hbox`). The last four items below are **not** caught by any guard: **render every page a
session changed** (`gs -sDEVICE=png16m -r200 -dFirstPage=N -dLastPage=N -o out.png main.pdf`),
at 400 dpi before believing the eye (150 dpi once mistook em-dashes for dropped characters). A
character missing from `pypdf`'s `extract_text()` is really dropped; one present in it is drawn.

- **Unicode in listings** (`papers/tools/check-listings.py`, before LuaLaTeX). `listings` handles
  only ≤ U+00FF; `papers/preamble.tex` extends it with `\lstuniRanges`, and a character outside
  those blocks is silently misplaced (`α( : …` for `(α : …`). Extend `\lstuniRanges` and the
  script's `RANGES` together.
- **No glyph** (`make check-glyphs`, greps `Missing character:`). The mono font (DejaVu Sans Mono)
  falls back to `latinmodern-math.otf` in text and `lstlisting` only, **not inside `\lean{}` and
  `\file{}`** (they are `\path`): put such characters in a listing. `⸨⸩` (U+2E28/9) and `⧸`
  (U+29F8) have no glyph anywhere — write `(LaurentSeries K)[X]` and `HasQuotient.Quotient A I`.
- **Off the bottom of a page** (`make check-overflow`, any overfull `\vbox`). A `tabular` cannot
  break across pages and silently loses its last rows: **any table that can grow is a
  `longtable`** (`\endhead` repeats the header).
- **Off the right margin** (`make check-hbox`, any `Overfull \hbox`). A `tcolorbox` title bar
  *clips* (Milestone 3.8 lost `…/RealRooted.lea`). Long `\lean{}` in prose is re-broken by
  `\emergencystretch=2em`; milestone headers use `\path{#3}` and wrap (only an over-long *title*
  needs shortening); a `tabular` must fit the **15.8cm** text block (give `p{}` columns that add
  up); a display — narrow the `\qquad`s or use `gather*`. Measure with `\savebox`/`\the\wd`, not
  by eye.
- **`\lean{}` inside math** (`\[ … \]` or `$…$`) breaks the environment: `! Extra \endgroup` or
  `! Undefined control sequence` at `\Url@FormatString`, then every math character in the text
  font (`Missing character: There is no 𝛼 … in font "Latin Modern Roman"`) — the cause is a few
  lines above the symptom.
- **An em-dash `---` at the start of the line after `\lean{…}`** is dropped; keep it on the same
  line as the closing brace.
- **`\ref{…}` inside an `lstlisting`** is typeset literally.
- **A milestone title running into its file name**: `after title` uses `\hskip 1em plus 1fill` as
  a floor on the gap; `check-hbox` cannot see a missing gap, only a render can.
