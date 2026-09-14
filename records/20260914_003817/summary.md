# Session 20260914_003817 — Unicode in the book's Lean listings

## Prompt

> If you look carefully, Milestone 2.2 and 2.4 are wrongly formatted. For example, it's written
> like `\a ( : Fin n \to \bbR)`, which actually should look like `(\a : Fin n \to \bbR)`. Please
> fix such issues throughout the whole book.

## What the problem actually was

The LaTeX sources were **correct**. `papers/chapter-2/section-2/subsection-1.tex` contains

```
noncomputable def rootPoly {n : ℕ} (α : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (α i))
```

and the PDF printed

```
noncomputable def rootPoly {n : ℕ} α( : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C α( i))
```

so the defect was in typesetting, not in the sources, and no source edit could have fixed it.

**Cause.** `listings` buffers the characters it is scanning and flushes them at token
boundaries, but it only knows how to *process* characters up to U+00FF — the table built by
`\lst@DefEC`, which loops over `^^80`–`^^ff`. Under LuaLaTeX a character above U+00FF is a
single catcode-11 token that listings has no rule for, so it is handed straight to the
typesetter while the ASCII around it is still sitting in the buffer. The Unicode character
therefore comes out *before* the characters it should follow. Every occurrence in the book was
an instance of this one bug:

| source | printed |
|---|---|
| `(α : Fin n → ℝ)` | `α( : Fin n → ℝ)` |
| `t₀` | `₀t` |
| `hα`, `hβ`, `hΩ` | `αh`, `βh`, `Ωh` |
| `` `P_α = ∏ᵢ (X - αᵢ)` `` | `` `αP_ = ∏ᵢ (X - αᵢ)` `` |
| `(∀ i j, …)` | `∀( i j, …)` |
| `n⁻¹` | `⁻n¹` |

It is silent: no error, no warning, nothing in `main.log`.

Confirmed on a 15-line minimal document before touching the book
(`lualatex` + `fontspec` + `listings`, one `lstlisting` containing `(α : Fin n → ℝ)`).

## The fix

`papers/preamble.tex` now extends listings' extended-character table over the code blocks Lean
notation draws on, registering each character exactly the way listings registers U+0080–U+00FF
(an extended character processed by `\lst@ProcessLetter`):

```latex
\def\lstuniRange#1#2{%
  \lstuni@c=#1\relax
  \loop\ifnum\lstuni@c<\numexpr#2+1\relax
    \lccode`\~=\lstuni@c \lccode`\/=\lstuni@c
    \lowercase{\lstuni@one~/}%
    \advance\lstuni@c\@ne
  \repeat}
\def\lstuni@one#1#2{%
  \ifnum\catcode`#1=\active
    \lst@CCECUse@\lst@ProcessLetter#1#2%
  \else
    \lst@ifactivechars \catcode`#1=\active \fi
    \def#1{\lst@ProcessLetter#2}%
  \fi}
\lst@AddToHook{SelectCharTable}{\lstuniRanges}
```

`\lstuniRanges` covers U+0100–U+04FF (Latin Extended, IPA, modifiers, combining marks, Greek,
Cyrillic), U+1D00–U+1DBF (super/subscript letters), U+2000–U+27FF (punctuation, sub/superscripts,
letterlike, arrows, operators, brackets), U+2900–U+2BFF, U+2C60–U+2C7F and U+1D400–U+1D7FF
(mathematical alphanumerics) — about 5000 code points.

Two things matter and are commented in the preamble:

- The definitions must be made **per listing**, inside listings' `SelectCharTable` hook, because
  they make the characters active; that is also why the cost is paid 82 times.
- `~` and `/` must keep the catcodes they have in `preamble.tex` (active and other). `\lowercase`
  rewrites a token's character code and keeps its catcode, so `~` yields the active character
  being defined and `/` the harmless copy written into the definition. Swapping them would
  produce `\def<active c>{\lst@ProcessLetter <active c>}`, an infinite loop. This is exactly the
  trick `\lst@CCECUse` itself uses.

### Guard against silent regression

A character outside `\lstuniRanges` falls back to the broken behaviour with no warning, so:

- `papers/tools/check-listings.py` scans every `lstlisting` block in the book and reports any
  character not covered. Its `RANGES` table mirrors `\lstuniRanges` and must be edited with it.
- `make check-listings` runs it (new `.PHONY` target in `papers/Makefile`).
- A new rule 8 in Appendix A.2.2 ("How to keep the book in sync") states the constraint, and
  `CLAUDE.md` gained a "Unicode in Lean listings" paragraph.

## Verification

- **Every listing, not just the two reported.** A script normalises away whitespace, extracts
  all 82 `lstlisting` bodies from the sources and the full text of `main.pdf`, and checks each
  body against the PDF. Result: **63 match the PDF exactly, 19 match with only a running page
  header spliced in** (those boxes break across a page), **0 differ**. Run against the pre-fix
  control PDF the same check gives **63 of 82 blocks wrong**, diverging after a median of 12%
  of the block; the character at the divergence is the displaced ASCII one, most often a
  backtick (15 blocks), an opening parenthesis (14) or the `h` of a hypothesis name (12). The
  19 blocks that were already correct are the ones whose non-ASCII characters all follow a
  space: listings flushes its buffer at whitespace, so only a Unicode character directly
  after a run of non-space ASCII gets displaced.
- **No regression.** A control build from `git show HEAD:papers/preamble.tex` (chapters
  symlinked into a scratch directory) gives 117 pages and 13 overfull `\hbox`es; the fixed build
  gives 117 pages and the same 13 overfull `\hbox`es. None of the 13 is inside a listing — they
  are milestone titles, display math, inline `\path` spans and two `longtable` rows, all
  pre-existing.
- **Build cost.** ~0.5 s over the whole book (measured on a 90-listing synthetic document: 2.05 s
  with the ranges, 1.53 s without). Full `make` is ~35 s, unchanged in practice.
- Pages 22, 24 and 58 rendered with `gs` and read by eye.
- `make` reports no error; `main.log` has no `!` line and no `LaTeX Error`.

## Dead ends

- **`literate={α}{{α}}1`** — the usual advice for Unicode in `listings`, and what community
  `lstlean.tex` files use. It does nothing here: `literate` is matched by the same character
  scanner that never sees characters above U+00FF, so the output was byte-for-byte the broken
  one. Tested and discarded.
- **Writing the character list literally into a `\lst@CCECUse` call** (`\lst@CCECUse
  \lst@ProcessLetter ℕℝαρ…^^00`) — fails with "Text line contains an invalid character" and a
  string of "Improper alphabetic constant": `\lst@CCECUse` terminates on a character of code 0,
  which cannot be written in a normal `.tex` file. Hence the numeric `\lstuniRange` loop.
- **`minted`** was considered (pygments 2.20 here does have a `Lean4Lexer`) and rejected: it
  needs `-shell-escape` and an external `latexminted`, a much larger change to the build contract
  than a preamble fix.

## Known cosmetic residue (not fixed, pre-existing)

`ρ̄` (U+03C1 + U+0304 COMBINING MACRON, 3 occurrences) prints with the macron beside the rho
rather than above it. This is **not** the listings bug and is unchanged by this session: plain
`\texttt{ρ̄}` outside any listing renders the same way. DejaVu Sans Mono contains both U+03C1 and
U+0304 (checked by parsing its `cmap`) but has no mark-attachment anchor for a Greek base, so
`x̄` combines and `ρ̄` does not. Fixing it means changing the monospace font, which is a design
decision for the user. Lean itself writes `ρ̄` as rho plus a combining macron and there is no
precomposed code point, so the source is right as it stands.

## Files changed

| file | change |
|---|---|
| `papers/preamble.tex` | `\lstuniRange`, `\lstuniRanges`, `SelectCharTable` hook, and the explanation; `\usepackage{listings}` moved down into that block |
| `papers/Makefile` | `check-listings` target |
| `papers/tools/check-listings.py` | new; coverage checker |
| `papers/chapter-A/section-2/subsection-2.tex` | maintenance rule 8 and a line in the closing paragraph |
| `CLAUDE.md` | "Unicode in Lean listings" paragraph, `make check-listings` in the commands section |

No Lean file was touched. No milestone statement changed, so no milestone box needed updating.
No new `sorry`. No commit was created.

## Mathlib searches

None. This session did not touch Lean.
