# Session 20260922_003048 — Comparator, and splitting `CLAUDE.md`

## Prompt

> Apply a comparator to the project. Also, split `CLAUDE.md` under the project root into
> several files, by creating additional files under `claude/`.

"Comparator" is not a word this repository or the user's history had used — a `grep` over both
found it only in the prompt itself — and the three readings that suggested themselves (a
documentation-drift checker, a written paper-vs-Lean audit, a review of the staged diff) would
each have meant a different session's work, so the session asked before starting. The answer named the tool:
[`https://github.com/leanprover/comparator`](https://github.com/leanprover/comparator), the Lean
FRO's *trustworthy judge for Lean proofs*, written for the AIMO competitions. The same question
fixed the second half: the split files go under `.claude/`, not a new top-level `claude/`.

## Part 1 — Comparator

### What the tool is, and why it is worth applying here

Comparator takes a **challenge** module, which states theorems and leaves them `sorry`, and a
**solution** module, which states the same theorems and proves them, and checks three things:
the statements match (and every constant they mention is the same declaration in both
environments); the whole proof-term closure of each proof uses no axiom outside a permitted
list; and the Lean kernel accepts that closure, **replayed from a text export** rather than from
the `.olean` files the build produced.

The third is the one this project did not have. `#print axioms` — which the last several
sessions used to separate the conditional results from the unconditional ones — is computed by
the same elaborator that produced the proofs, from the same oleans. Comparator re-checks the
proof in a different process, with a kernel built from a *different Lean version*, that never
mmaps an olean. For a repository that is explicitly an autoformalization experiment, that is the
difference between a claim and a certificate.

### What was built

`comparator/` (new, six files):

| File | |
|---|---|
| `Challenge.lean` | the fifteen unconditional headline results, plus paper eq. (9) in its real symmetric form; every proof `sorry` |
| `Solution.lean` | the same statements, character for character, each proved by one application of the library |
| `config.json` | the fifteen unconditional ones; permitted axioms `propext`, `Quot.sound`, `Classical.choice` |
| `config-assumption.json` | `Comparator.theorem_1_1_eq_9_symmetric` alone, permitting `sorryAx` as well |
| `run.sh` | locates the two helper binaries, warns if the sandbox is missing, runs one config |
| `README.md` | what a run certifies, what it does not, how to build the tools |

`Solution.lean` is *generated* from `Challenge.lean` (replace each `:= sorry` with the
application that proves it), so the statements cannot drift apart by a typo; that is recorded in
both files' module docstrings and in `.claude/comparator.md`.

`lakefile.toml` gained two `[[lean_lib]]` entries, `Challenge` and `Solution`, both with
`srcDir = "comparator"` and both **outside `defaultTargets`** — `Challenge.lean` is `sorry`
throughout by design, and `lake build` must keep printing exactly one `sorry` warning, the
package's real one. Comparator runs `lake build Challenge` / `lake build Solution` itself.

The fifteen results of `config.json` are exactly the ones the repository's `README.md`
advertises: Walsh, Fujie, the Hermitian Helton–Vinnikov theorem, Theorem 1.1 (eq. (9) Hermitian,
eq. (10), eq. (34)), Theorem 1.2 (eqs. (11), (12)), Corollary 1.3, Corollary 3.2, Theorem 1.5
(both halves and their agreement), and Theorem 1.6 (one fiber, eq. (16)).

### Results

All runs from the repository root, with `lean4export` built at 4.33.1 and the sandbox shimmed
out.

| Configuration | Theorems | Permitted axioms | Result | Wall clock |
|---|---|---|---|---|
| smoke test: `Comparator.walsh` alone | 1 | the three standard | `Your solution is okay!` | 1 m 04 s |
| `comparator/config.json` | 15 | the three standard | `Your solution is okay!` | 2 m 19 s |
| `comparator/config-assumption.json` | 1 | the three, and `sorryAx` | `Your solution is okay!` | 2 m 27 s |
| **negative control**: the same theorem, `sorryAx` *not* permitted | 1 | the three standard | `Illegal axiom detected: 'sorryAx'`, exit status 1 | 0 m 47 s |

So, mechanically and without going through `#print axioms`:

* the fifteen headline results have exactly the statements `Challenge.lean` gives them; every
  constant those statements mention is the same declaration in both environments; their proofs
  use no axiom beyond `propext`, `Quot.sound` and `Classical.choice`; and the Lean kernel accepts
  the whole proof-term closure replayed from the text export;
* paper eq. (9) in its real symmetric form is proved too, but needs `sorryAx` — and the negative
  control shows the tool enforces that distinction rather than the two configs merely asserting
  it. That is the same separation the last several sessions established with `#print axioms`,
  now witnessed by something that did not compute it.

The definition-match half of the check is exercised on every run, not just by the negative
control: Comparator walks the transitive closure of the constants the statements mention and
compares each one's whole `ConstantInfo` — values included — between the two environments, so a
solution that redefined `defect` or `SplitsIntoLines` would be rejected even if its theorem
statements read the same. That closure matched on all three passing runs.

Scale, for whoever runs it next: the `Solution` export for `config.json` is 10,239,539 lines
and 548 MB of NDJSON, holding 52,905 theorems, and takes 22 s to write. Peak
resident memory is about 4 GB, in the exporter rather than in Comparator. It is a
run-it-in-the-background check, not part of an edit–build loop, and `.claude/comparator.md`
says so.

## Getting the tools to run at all

Comparator is a Lean project of its own, pinned to `leanprover/lean4:v4.35.0-rc2`; this project
is pinned to `v4.33.1`. Three things had to line up, and the first is the one to remember:

1. **`lean4export` must be built with *this project's* Lean version.** It is the binary that
   imports the project's modules and writes the text export, so it loads this project's
   `.olean` files, and olean compatibility is version-locked. Comparator's own dependency on
   `lean4export` (rev `6cea977`, built at v4.35.0-rc2) is for the *parser*, not the exporter.
   The revision to build against 4.33.1 is **`15f6055e299a`** — "chore: bump toolchain to
   v4.33.0", the last one whose source targets 4.33 — with `lean-toolchain` overwritten to
   `v4.33.1`. It compiles unchanged, and its `Export/Parse.lean` is **byte-identical** (20491
   bytes) to the one at `6cea977`, so the NDJSON format (version 3.1.0) the comparator parses is
   exactly the one this exporter writes. That was checked before building anything, by diffing
   the two file listings through the GitHub trees API.
2. **`landrun` is unavailable here** (it is a Go program, and Go is not installed; `systemd-run`
   is absent too, this being a Gentoo box without systemd). Comparator ships
   `scripts/fake-landrun.sh` for development on systems without it, and `run.sh` falls back to
   it with a warning. For a self-check the sandbox is the one guarantee that is not needed:
   `Solution.lean` is a file of this repository, not an adversary's submission. The record and
   `comparator/README.md` both say so rather than letting the run look stronger than it is.
3. **The export is per-declaration, not per-environment.** Comparator invokes
   `lean4export <Module> -- <decl>…`, so what is exported, parsed and replayed is the transitive
   closure of the named declarations, not all of Mathlib. For this project's headline results
   that closure is still large — the fifteen of `config.json` come to 52,905 theorems and
   548 MB of NDJSON — but it is minutes, not hours, and peaks at about 4 GB of RSS.

Three smaller things worth recording:

* **Proof terms survive the module system.** This project's modules are `module` files with
  `public import` and `.olean.private` companions; `lean4export` still exports theorem *values*
  from them, so the kernel replay is not vacuous. (Checked first on one small lemma:
  `FiniteFree.conv_X_pow` alone exports 509,987 lines and 27 MB.)
* **A plain, non-`module` Lean file may import this project's `module` files.** `Challenge.lean`
  and `Solution.lean` need no `module` header and no `public import`; a one-theorem test file
  confirmed it before the real ones were written.
* `/usr/bin/time` is not installed on this machine — the first full run died on that and had to
  be redone with the shell builtin.

The two checkouts live **outside** the repository, in `../.comparator-tools/`, so that nothing
of a different toolchain enters this package's `lakefile.toml` or its manifest. `run.sh` looks
for them there and each path is overridable by an environment variable.

## What the check does not cover, and why

* **The definitions are trusted input.** The challenge states the theorems in the project's own
  vocabulary — `conv`, `curvePoly`, `defect`, `separatelyCentered`, `IsHermiteRoots`, … — so what
  is certified is that the library's theorems have the shape claimed for them and rest only on
  the permitted axioms, not that `defect` is the paper's defect. Stating them in bare Mathlib
  instead was considered and rejected: it would mean re-deriving the whole definitional layer
  inside `Challenge.lean`, which is what the book already does in prose, with the review that
  matters being human. The right description of the split of labour is: Comparator certifies the
  proofs, the book certifies the definitions, and neither claims the other's ground. Both
  `comparator/README.md` and `.claude/comparator.md` say this in as many words, so that a later
  session does not overstate a green run.
* **No sandbox**, for want of `landrun` — see above.
* **One kernel.** `external_kernels` is left empty; adding `nanoda` would have the export checked
  by a second, independent kernel implementation. That is a one-line config change once the
  binary exists, and `comparator/README.md` says so.


## Part 2 — splitting `CLAUDE.md`

`CLAUDE.md` had grown to 2107 lines and 183 kB — about forty-five thousand tokens injected into
every session's context, in one file with no navigation. It is now 61 lines: the title, *What
this repository is*, the Git rule (never commit), and a table plus twelve `@` imports. The
content moved, **verbatim**, into `.claude/`:

| File | Lines | Was |
|---|---|---|
| `.claude/commands.md` | 68 | Commands, Searching Mathlib, Reading the PDF |
| `.claude/lean-conventions.md` | 20 | the `lakefile.toml` linter settings and the `lia`/`omega` rule |
| `.claude/book-guards.md` | 50 | the four silent failure modes of the LaTeX build |
| `.claude/mathlib-pitfalls.md` | 772 | every Mathlib trap found at this pinned version |
| `.claude/repository-layout.md` | 91 | the five libraries and the subproject rules |
| `.claude/chapter-status.md` | 396 | what is proved where, chapter by chapter |
| `.claude/helton-vinnikov.md` | 429 | the Helton–Vinnikov subproject, both chains |
| `.claude/library-rules.md` | 114 | structural rules for the main library and `ToMathlib/` |
| `.claude/mathematics.md` | 115 | the mathematics needed to navigate the paper |
| `.claude/book.md` | 30 | the book's layout and sync rules |
| `.claude/records.md` | 10 | what a session record must contain |
| `.claude/comparator.md` | 51 | **new**, this session |

**The split is verbatim.** The extraction was scripted, and the result checked mechanically,
twice: the multiset of non-blank lines of the old file, minus the lines kept in the new
`CLAUDE.md`, against the multiset of non-blank lines of the eleven extracted files. 2040 lines
on each side at the moment of the split, with the only differences being the nine section
headings, each promoted one level (`##` → `#`, `###` → `##`) because each file is now a document
of its own; and 2040 against 2048 at the end of the session, the eight extra lines being the
`comparator/run.sh` block added to `commands.md`, the `comparator/` line added to the layout
tree, and the two repairs below. Every other line is byte-identical, in the same file, in the
same order. No sentence was rewritten, reordered or dropped. Four files that began mid-prose
were given a title line (`# Pitfalls at this Mathlib version`, and three others).

Two repairs were needed because the cut crossed a reference, and one apparent case was not:

* `commands.md` said of the `make` guards "see 'Unicode in Lean listings' and the three
  paragraphs after it", which is now another file — it names `.claude/book-guards.md`;
* `library-rules.md` said "see the `smul_right_injective` pitfall below" — it names
  `.claude/mathlib-pitfalls.md`;
* `library-rules.md`'s own "directory census below" and `helton-vinnikov.md`'s three "see below"s
  resolve within their own files and were left alone.

`@` imports were chosen over `.claude/rules/*.md`, which this Claude Code version also loads
automatically, because imports keep the behaviour **identical**: the same text, in the same
order, always in context. `.claude/rules/` with `paths:` frontmatter would let, say,
`book-guards.md` load only when `papers/` is touched — a real saving on a 45k-token file, but a
behavioural change that was not asked for, and one that risks a session rediscovering a trap
because the pitfalls file happened not to load. It is the obvious next step if the context cost
becomes a problem; the files are already cut along the right lines for it.

`CLAUDE.md` also tells the reader to read the files with the `Read` tool if they are not already
in context, so a failure of the import mechanism degrades to a slow session rather than a silent
loss of every convention in the project.

## Verification

* `lake build` still succeeds and still prints **exactly one** `sorry` warning,
  `HeltonVinnikov/Hanselka.lean:95:8` — the two new Lake libraries are outside `defaultTargets`,
  so the default build is untouched.
* `lake build Challenge` and `lake build Solution` both succeed; Comparator runs them itself,
  through the landrun shim, on every run.
* The statements really are identical: a script that strips the two files down to
  `theorem <name> <signature>` and normalises whitespace finds sixteen theorems on each side,
  the same sixteen names, and no signature difference.
* `cd papers && make` succeeds, and all four guards pass — `check-listings` before LuaLaTeX,
  then `check-glyphs` ("every character reached the PDF"), `check-overflow` ("no page
  overflowed") and `check-hbox` ("nothing ran into the margin").
* The three pages the session changed — printed 206, 208 and 209 (PDF pages 214, 216 and 217):
  the new `comparator/` table in A.1.3, the status row in A.2.1 and the extended rule 5 in
  A.2.2 — were rendered at 400 dpi and read, per the project's rule about the failure modes no
  guard sees. All three are correct and complete, with nothing clipped and no character dropped.
* The split of `CLAUDE.md` was checked line by line, mechanically; see Part 2.
* The `@` imports really load. A fresh headless session in the repository
  (`claude -p --model haiku 'which tactic does this project use for arithmetic side goals, and
  which does it forbid?'`) answered "`lia`, never `omega`" without reading a file — that
  sentence now lives only in `.claude/lean-conventions.md`, and reaches the session through the
  import.

## Files

New:

* `comparator/{Challenge.lean, Solution.lean, config.json, config-assumption.json, run.sh, README.md}`
* `.claude/` — the twelve files of the split, of which `.claude/comparator.md` is new content
* `records/20260922_003048/summary.md`

Changed:

* `CLAUDE.md` — 2107 lines to 61; content moved, not rewritten
* `lakefile.toml` — two `[[lean_lib]]` entries, `Challenge` and `Solution`, with
  `srcDir = "comparator"`, deliberately outside `defaultTargets`
* `README.md` — a new section, *Checking the proofs with Comparator*, between *What rests on the
  one `sorry`* and *Building*; `comparator/` added to the layout tree
* `papers/chapter-A/section-1/subsection-3.tex` — a fourth file table, for `comparator/`, with
  the paragraph that says what it is and that the two modules are outside `defaultTargets`
* `papers/chapter-A/section-2/subsection-1.tex` — a status row for the Comparator check
* `papers/chapter-A/section-2/subsection-2.tex` — maintenance rule 5 now says that the two
  `comparator/` modules are roots of libraries of their own and are outside `defaultTargets`
  on purpose

Nothing under `FiniteFreeCurves/`, `ToMathlib/`, `Walsh/`, `Fujie/` or `HeltonVinnikov/` was
touched. No mathematics changed in this session.

## Open `sorry`s

Unchanged: **one**, `HeltonVinnikov.classGroup_exists_pow_eq` (Hanselka's Theorem 4.1) in
`HeltonVinnikov/Hanselka.lean`, and `lake build` still prints exactly that one warning.

The sixteen `sorry`s in `comparator/Challenge.lean` are **not** open `sorry`s of the package and
are not counted: a challenge is a statement of what is to be proved, and its proofs are
`sorry` by construction. That is why `Challenge` is outside `defaultTargets`, and
`.claude/comparator.md` records the rule so the count is not mis-reported later.

## Mathlib lemmas searched

None. This session added no mathematics; nothing was looked up in Mathlib and nothing was found
missing from it.
