# Session 2026-09-28 03:24 UTC — compacting the instruction files

## Prompt

> The warning says:
> `26 instruction files add up to 314.7k chars, over the 150.0k-char total limit · largest:
> .claude/tomathlib-census.md (31.3k), .claude/mathlib-pitfalls/05-function-fields.md (28.8k),
> .claude/mathlib-pitfalls/03-chapters-6-to-15.md (28.4k)`
> Could you please compact the instruction files?

## What the limit is

Read off the Claude Code 2.1.283 binary (`~/.local/share/claude/versions/2.1.283`, the
`large-memory-files` notice and the functions behind it). The per-file limit is
`max(40000, round(contextWindow × 0.05 × m))`, where `m` is a multiplier whose value was not
identified; with a 1M-token window it comes to 150,000. The total limit is
`max(120000, per-file limit)`, so it is 150k on a 1M-context model and 120k with 40k per file on a
200k one. The total counts `CLAUDE.md` and its `@` imports (types User/Project/Local/Managed).
The auto-memory index is not counted, nor are path-scoped rules that have not been loaded (the
warning counted 26 files, not the 31 that include `.claude/rules/helton-vinnikov/03`–`07`). A
file over the per-file limit is left out of the sum. Dead end: a
`grep -o '.{600}…'` regex over the 240 MB binary ran past the two-minute timeout; `grep -abo -F`
for the fixed string plus `dd` around the offset was instant.

## What was done

Total startup load **314,610 → 94,746 characters** (26 → 20 files, largest now 10.0k). No Lean
code, no book text and no `formalization.yaml` field changed. `python3
tools/check-formalization-yaml.py` passes (static mode; `--lean` not needed, no Lean change).

- **Budget recorded in `CLAUDE.md`**: startup total under 100k and every file under 15k, with the
  measuring one-liner. Instruction files are to be terse: the fact and the rule, with the history
  left to `records/`. A new pitfall goes in the file for its area, without repeating one already
  recorded.
- **New `.claude/mathlib-pitfalls/00-recurring-traps.md`** (8.8k): the general Lean traps that
  several sessions had recorded separately. These include `set_option`/`omit`/`include` before
  the docstring, `lake env lean` versus `lake build`, the `(by tac)` metavariable trap, `rw`
  motive hazards, the `set` hazards, `add_le_add_left`/`right`, the limits of
  `lia`/`linarith`/`positivity`, the timeout cures, illegal identifiers and scoped notation, and
  name resolution inside namespaces.
- **Pitfalls `01`–`09` compacted in place** (155k → 60k), regrouped by topic within each file,
  with the items now in `00` removed. Superseded facts were dropped: the `import Mathlib`/loogle
  failure at v4.34.0, and the "`Finsupp` has no lattice" entry that had been corrected. The
  book-typesetting items went to `book-guards`. Done by three parallel forks with per-file caps.
- **Moved to path-scoped rules** (not counted at startup; loaded when a matching file is read):
  - `.claude/rules/chapter-status.md`: the three chapter-status files merged, 35k → 12.9k; paths
    `FiniteFreeCurves/`, `Walsh/`, `Fujie/`, `papers/`.
  - `.claude/rules/helton-vinnikov/01-real-chain.md` and `02-hermitian-chain.md`: 38k → 11.9k;
    paths `HeltonVinnikov/`, book chapter 14, the chain's `ToMathlib/` directories.
  - `.claude/rules/tomathlib-census.md`: 31k → 7.1k, rewritten as a per-directory index; the
    counts were recomputed and are unchanged (164 modules, 949 lemmas, 148 definitions).
  - `.claude/rules/book-guards.md`: 3.7k → 2.7k, now also holding the book failure modes that
    had been filed under the pitfalls: `\lean{}` in math, the em-dash after `\lean{}`, `\ref` in
    listings, the `⸨⸩`/`⧸` glyphs, the header gap, and rendering to check a page.
- **The rest compacted by hand**: `CLAUDE.md` (new size-budget paragraph and a table of the
  path-scoped rules), `commands.md`, `lean-conventions.md`, `repository-layout.md`,
  `library-rules.md` (the census path updated), `mathematics.md` (the chapter 3–4 routes kept
  here), `book.md`, `records.md`, `comparator.md`, `formalization-yaml.md`.
- `.claude/rules/helton-vinnikov/03`–`07` (102k, path-scoped, never counted) were left untouched.

## What was dropped

Discovery narrative, per-item record references, repeated statements, and superseded facts. The
forks also cut a number of self-explanatory "Mathlib has" names to fit the caps; a grep over
`.lake/packages/mathlib` finds any of them, and the records keep them. Examples:
`Nat.cast_card`, `AlgHom.codRestrict`, `Real.log_sqrt`, `Finset.sum_le_card_nsmul`,
`IsWeierstrassDivision.unique`, `Polynomial.compRingHom`, `Module.Finite.top_left`. From
chapter-status: the Appendix A list of facts moved to lower layers, the eq. (125) constants and
some secondary declaration names. Six specific facts the forks had dropped were restored by hand:
the ToMathlib `sigPos` bounds, `linear_combination` for `i * i = -1`, the `complexConj` simp-lemma
convention, the `Place.ext` expected type, the `adeleSubspace` ascription, and
`IsDedekindDomainInv.commGroupWithZero` not being an instance.

## Open `sorry`s

None (unchanged).
