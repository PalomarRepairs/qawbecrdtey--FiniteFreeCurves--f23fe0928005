# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this repository is

A Lean 4 / Mathlib formalization of the paper *When Finite Free Curves Split* (Hashemi–Hyun,
arXiv:2609.10367, `When Finite Free Curves Split.pdf` at the repo root), together with two
non-code deliverables that are part of the project, not afterthoughts:

- `papers/` — a LaTeX book that lays out *what* is formalized, *in which order*, and explains each
  milestone (definitions, lemmas, proof ideas) for undergraduates and early graduate students.
- `records/` — a log of the formalization process itself. This is also an experiment in
  autoformalization, so each Claude Code session gets its own summary.

Toolchain: `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1` (pinned in `lakefile.toml`; do not bump
without asking), plus `loogle` as a dependency for searching Mathlib.

## Git

Git: the working branch is `master`. **Never create commits**; the user makes every commit
themselves. Leave changes in the working tree and describe them in the session record.

## Where the rest of these instructions are

This file was a single two-thousand-line document until `records/20260922_003048`, which split it
by subject into `.claude/`. The files below are **imported into this one**: everything in them
applies exactly as if it were written here, and a session that changes one of the things they
describe updates the file that describes it. If for any reason they are not already in your
context, read them before starting work — `.claude/mathlib-pitfalls.md` above all, since it is
the accumulated record of what this pinned Mathlib version does *not* do, and it is what keeps a
session from rediscovering a trap a previous one already paid for.

| File | What is in it |
|---|---|
| `.claude/commands.md` | building, typechecking one file, searching Mathlib with Loogle, reading the paper's PDF |
| `.claude/lean-conventions.md` | the `lakefile.toml` linter settings, and `lia` (never `omega`) for arithmetic side goals |
| `.claude/book-guards.md` | the four silent failure modes of the LaTeX build, and the `make` guards that catch them |
| `.claude/mathlib-pitfalls.md` | every Mathlib name, tactic behaviour and elaboration trap found at this pinned version, session by session |
| `.claude/repository-layout.md` | the five libraries, and the rules for the three subprojects and their single assumption each |
| `.claude/chapter-status.md` | what is proved where, chapter by chapter, with the routes taken and the ones deliberately not taken |
| `.claude/helton-vinnikov.md` | the Helton–Vinnikov subproject: the real chain down to the package's one `sorry`, and the unconditional Hermitian chain |
| `.claude/library-rules.md` | structural rules for the main library and for `ToMathlib/` |
| `.claude/mathematics.md` | the mathematics needed to navigate the paper, the results table, and the "use Mathlib's definition" rule |
| `.claude/book.md` | the book's layout, milestone boxes, and how to keep it in sync with the code |
| `.claude/records.md` | what a session record must contain |
| `.claude/comparator.md` | the Comparator setup in `comparator/`: what it certifies and how to run it |

@.claude/commands.md
@.claude/lean-conventions.md
@.claude/book-guards.md
@.claude/mathlib-pitfalls.md
@.claude/repository-layout.md
@.claude/chapter-status.md
@.claude/helton-vinnikov.md
@.claude/library-rules.md
@.claude/mathematics.md
@.claude/book.md
@.claude/records.md
@.claude/comparator.md
