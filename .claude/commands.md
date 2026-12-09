# Commands

```bash
lake build                                   # build every default target
lake build FiniteFreeCurves.Convolution.Def  # build one module
lake env lean FiniteFreeCurves/Foo.lean      # typecheck one file (no lakefile leanOptions!)
lake exe cache get                           # fetch Mathlib .oleans (only after a fresh clone)
COMPARATOR_BWRAP=$PWD/comparator/bwrap-compat.sh lake comparator  # Comparator (5 min; background)
COMPARATOR_BWRAP=$PWD/comparator/bwrap-compat.sh lake check  # all of it: kernel, axioms (20 min)
python3 tools/check-formalization-yaml.py [--lean]
```

**Never run `lake build Mathlib` or `lake update`.** Mathlib is prebuilt in `.lake/packages/mathlib`
and the pin (`v4.36.0`, `lean-toolchain` + `lakefile.toml`) moves only on the user's decision. It
has moved four times (v4.33.1 → v4.34.0 → v4.34.1 → v4.35.0 → v4.36.0); the procedure is in
`.claude/mathlib-pitfalls/06-pin-moves.md` — note `lake update mathlib`, never a bare
`lake update`, which would also move `loogle`.

There is no test suite: a file compiles with no `sorry` warning, and `#check`/`example` blocks
used while developing are removed before finishing. To check a batch of *statements* before
committing to a design, put them with `sorry` proofs in a scratch file outside the repo and run
`lake env lean` on it.

The book: `make` in `papers/` builds `main.pdf` (LuaLaTeX + biber via latexmk) and runs four
guards that fail the build (`.claude/rules/book-guards.md`); `make clean` removes everything
generated. Build products are git-ignored.

## Searching Mathlib

`import Mathlib` in a scratch file (seconds) and `lake exe loogle` both work at the v4.36.0 pin.
For a single name, `grep -rn` over `.lake/packages/mathlib/Mathlib`, or `#check @Name`, is faster.

```bash
lake exe loogle 'Polynomial.roots'                         # by constant
lake exe loogle '⊢ Polynomial.natDegree (_ * _) = _'        # by conclusion shape
lake exe loogle --json 'Multiset.card, Polynomial.roots'    # machine-readable
lake exe loogle -i                                          # interactive
```

The first call after a pin move rebuilds the index (minutes). `#find` from `Loogle.FindCommand`
works in a file, but never commit an `import Loogle…`. In-file tools: `exact?`, `apply?`, `rw?`,
`simp?`, `#check @Name`, `#print Name`.

## Reading the PDF

`pdftotext` is not installed; use `pypdf`:

```bash
python3 -c 'import pypdf; r=pypdf.PdfReader("When Finite Free Curves Split.pdf"); print("\n".join(p.extract_text() for p in r.pages))'
```

Math symbols come out garbled; read the book's restatement of each result first (`papers/`) and
the PDF only to double-check.
