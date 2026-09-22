# Commands

```bash
lake build                                   # build every default target
lake build FiniteFreeCurves.Convolution.Def  # build one module
lake env lean FiniteFreeCurves/Foo.lean      # typecheck a single file, prints errors/warnings/#eval output
lake exe cache get                           # fetch Mathlib .oleans (already present in .lake/; only needed after a fresh clone)
```

Mathlib is prebuilt in `.lake/packages/mathlib`; never run `lake build Mathlib` or `lake update`
(the latter would move the pinned revision and force a multi-hour rebuild).

There is no test suite. "Tests" are: the file compiles with no `sorry` warnings, and
`#check`/`example` blocks placed at the bottom of a file while developing (remove before finishing).
To check that a batch of *statements* is well-typed before committing to a design, put them with
`sorry` proofs in a scratch file outside the repo and run `lake env lean` on it (this was how the
book's Lean listings were validated; see `records/20260912_082729`).

The book: `make` in `papers/` builds `main.pdf` (LuaLaTeX + biber via latexmk); `make clean`
removes everything generated, including the PDF. Build products are git-ignored.
`make` also runs four guards, all of which fail the build, because all four failures they catch
are otherwise silent: `papers/tools/check-listings.py` before LuaLaTeX, for Unicode characters the
`listings` package cannot place; `make check-glyphs` after it, for characters LuaTeX had to
drop for want of a glyph; `make check-overflow`, for content that ran off the bottom of a
page; and `make check-hbox`, for content that ran off the right margin (all four are described
in `.claude/book-guards.md`). Each can be run on its own
(`make check-listings`, `make check-glyphs`, `make check-overflow`, `make check-hbox`).

Checking the headline theorems with Comparator (statements, axioms, kernel replay; see
`.claude/comparator.md`):

```bash
./comparator/run.sh                                     # the unconditional results
./comparator/run.sh comparator/config-assumption.json   # the one that uses the assumption
```

## Searching Mathlib

Loogle is built into the workspace. From the command line:

```bash
lake exe loogle 'Polynomial.roots'                         # by constant
lake exe loogle '⊢ Polynomial.natDegree (_ * _) = _'        # by conclusion shape
lake exe loogle --json 'Multiset.card, Polynomial.roots'    # machine-readable
lake exe loogle -i                                          # interactive, reads queries from stdin
```

The first call builds and caches a search index next to the Mathlib `.olean`s (slow, minutes);
later calls take seconds. The `#find` command from `Loogle.FindCommand` also works inside a Lean
file, but never leave `import Loogle...` in a committed module — it is a search tool, not a
dependency of the mathematics. Plain `grep -rn` over `.lake/packages/mathlib/Mathlib` is often
the fastest way to confirm that a name exists at the pinned version.

Other in-file search tools that work without extra imports: `exact?`, `apply?`, `rw?`, `simp?`,
`#check @Name`, `#print Name`.

## Reading the PDF

`pdftotext`/poppler are not installed, so the `Read` tool cannot render the PDF. Extract text with
Python instead (`pypdf` is available):

```bash
python3 -c 'import pypdf; r=pypdf.PdfReader("When Finite Free Curves Split.pdf"); print("\n".join(p.extract_text() for p in r.pages))'
```

Math symbols come out garbled (`∥𝑤∥ 2 2` for `‖w‖₂²`); read formulas in context or ask the user
when a statement is ambiguous. The book (`papers/`) already restates every numbered result of the
paper in readable form, so read the book's chapter first and consult the PDF only to double-check.
