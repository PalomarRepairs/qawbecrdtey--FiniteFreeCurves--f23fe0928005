# Session 20260927_101430 — splitting the large instruction files of `.claude/`

## Prompt

> Please split several large instruction files in `.claude/`.

The directory name is the timestamp of that prompt in the session transcript,
`2026-09-27T10:14:30Z`.

## Which files, and why these four

`records/20260922_003048` had split `CLAUDE.md` by subject into thirteen files under `.claude/`.
Five days of work later four of them had outgrown the rest by a wide margin (characters, as
`wc -m` counts them):

| File | Characters | Lines |
|---|---|---|
| `.claude/mathlib-pitfalls.md` | 154 851 | 1 760 |
| `.claude/helton-vinnikov.md` | 132 792 | 1 614 |
| `.claude/library-rules.md` | 35 567 | 414 |
| `.claude/chapter-status.md` | 34 956 | 398 |
| next largest, `.claude/mathematics.md` | 9 580 | 121 |

The gap between 35 000 and 10 000 is what "several large" picks out. All thirteen files plus
`CLAUDE.md` came to 405 183 characters, loaded into every session.

What Claude Code does with sizes is not documented, so it was read off the installed binary
(version 2.1.283). It prints two warnings. One is per file — "Large *file* will impact
performance (*n* chars > *L*)" — with `L = max(40 000, round(w × 0.05 × c))`, where `w` is the
model's context window in tokens and `c` is 3 or 4 characters per token depending on the model:
40 000 for a 200k-token window, 150 000 or 200 000 for a 1M one. The other is for the total —
"Instruction files will impact performance: *k* files, *x* chars in total > *T*" — with
`T = max(120 000, L)`, summing only the files under `L`. So `mathlib-pitfalls.md`, at 154 851,
was over `L` for every window size, and `helton-vinnikov.md` was over it for a 200k window. After
the split no file is within 8 000 characters of 40 000. The total is a different matter: a split
does not change what is loaded, so the total warning stays (see "Left to the user").

## What was done

The four files were cut **verbatim**, along subject lines, by a script (kept in the session's
scratchpad and not in the repository, since every cut point is listed below). Three of them
became directories of numbered files. The fourth, `library-rules.md`, kept its rules and gave up
its census of `ToMathlib/`, which became a file of its own. Files are numbered because two of the
three directories are chronological, and the pitfalls log grows at its end.

| New file | Characters | Lines | From |
|---|---|---|---|
| `mathlib-pitfalls/01-chapters-3-to-5.md` | 5 285 | 59 | lines 1–59, up to "More in `records/20260917_180012`" |
| `mathlib-pitfalls/02-helton-vinnikov-real-chain.md` | 24 071 | 269 | from there to "More in `records/20260919_091713`" (line 325) |
| `mathlib-pitfalls/03-chapters-6-to-15.md` | 28 370 | 320 | from there to line 643 |
| `mathlib-pitfalls/04-hermitian-chain.md` | 11 490 | 131 | 644–772, `records/20260921_131407` (H3–H6) |
| `mathlib-pitfalls/05-function-fields.md` | 28 750 | 330 | 773–1100, follow-ups 1–8 of `records/20260922_013530` (M2–M4) |
| `mathlib-pitfalls/06-pin-moves.md` | 6 933 | 87 | 1101–1186, the ninth follow-up (M5) and its v4.34.1 notes |
| `mathlib-pitfalls/07-dimension-and-the-curve.md` | 16 885 | 195 | 1187–1380, follow-ups 12–16 (G0b, G1, G2, G2b, S) |
| `mathlib-pitfalls/08-fibre-powers-and-incidence.md` | 17 427 | 195 | 1381–1574, follow-ups 17–19 (G3, G4a, G4b) |
| `mathlib-pitfalls/09-dominance-and-divisibility.md` | 16 426 | 188 | 1575–1760, follow-ups 20–22 and 25 (G5, G5e, G6) |
| `helton-vinnikov/01-real-chain.md` | 24 923 | 286 | 3–285: the status and the real chain |
| `helton-vinnikov/02-hermitian-chain.md` | 13 348 | 157 | 286–441: H1–H7 |
| `helton-vinnikov/03-theorem-4-1-places.md` | 15 887 | 199 | 442–639: the programme's opening and M2 |
| `helton-vinnikov/04-theorem-4-1-riemann-roch.md` | 16 890 | 220 | 640–858: M3 and M4 |
| `helton-vinnikov/05-theorem-4-1-dimension-and-curve.md` | 24 115 | 301 | 859–1157: M5, M6 (with G0a, G0b), G1, G2, the audit after G2, S |
| `helton-vinnikov/06-theorem-4-1-incidence.md` | 15 364 | 182 | 1158–1338: G3, G4a, G4b |
| `helton-vinnikov/07-theorem-4-1-divisibility.md` | 22 975 | 280 | 1339–1614: G5, G5e, G6, G7, after G7, M6's audit |
| `chapter-status/01-chapters-4-to-7.md` | 10 213 | 120 | 3–107, with the chapter-4 bullet (386–398) moved before chapter 5 |
| `chapter-status/02-chapters-8-to-11.md` | 13 991 | 160 | 108–265 |
| `chapter-status/03-chapter-15-and-appendices.md` | 10 870 | 122 | 266–385 |
| `tomathlib-census.md` | 31 334 | 373 | `library-rules.md` line 32 to "under `Dimension/`)." on line 402 |
| `library-rules.md` (what is left) | 3 736 | 46 | the rules, with one sentence pointing at the census |

Three things about the cuts:

* **The pitfalls log was one paragraph** from its line 3 to its line 914, with each session's
  entry starting "More in `records/…`" wherever the previous one ended. So two of the eight cuts
  fall in the middle of a line. At one of them "More in" had been the last word of a line, and
  it was rejoined to its record on the next.
* **The Hermitian chain was the tail of one bullet** of `helton-vinnikov.md`, indented as its
  continuation. Standing alone in `02-hermitian-chain.md`, it is dedented by two spaces. Likewise
  the census, which had been the middle of a bullet of `library-rules.md`.
* **One reordering**: `chapter-status.md` listed chapter 4 last, after Appendix B, because its
  bullet had been appended late. It is back in chapter order, before chapter 5. Nothing else
  moved.

Each file got a title line: the original title plus a number and a subject, e.g.
"# Pitfalls at this Mathlib version, 6: the pin moves, to v4.34.0 (M5) and to v4.34.1".
Headings inside the files are unchanged, so the Helton–Vinnikov files 04–07 go from `#` to `###`.

`CLAUDE.md` imports all thirty files directly, in the old order with each directory expanded in
place. It does not import an index that imports its pieces. Nothing in this session could show
whether an `@` path inside an imported file resolves relative to that file or to the working
directory; a direct import from `CLAUDE.md` is the same in both readings. Its table has one row
per directory, naming the numbered files. A new paragraph states the size rule: no file in
`.claude/` should reach 40 000 characters, and a new pitfall goes at the end of the
highest-numbered file, with the next number started once that file passes about 25 000.
`@` imports were kept over `.claude/rules/` for the reason `records/20260922_003048` gave: the
same text, always in context, is the behaviour asked for.

## The references the cuts broke, and four found stale on the way

After the cut, these strings were replaced; the script (or, outside the four files, a one-off
edit) checked that each occurred exactly once:

* **"below", "above", "this file" across the new files**, in the Helton–Vinnikov notes:
  - "see "M4" and "G6" below" now names `04-…` and `07-…`;
  - the programme's opening says "here and in `04`–`07`" three times;
  - "see M6's audit below" names the last section of `07-…`, and that section's heading names
    the "M6" section's file;
  - "the first step of M3, below" names `04-…`;
  - "the passages of this file" and "This file's opening paragraph" are about the notes as a
    whole and say "these notes".
* **Pointers to the old `mathlib-pitfalls.md`** now name the file that holds the entry:
  - two in `commands.md` and one in the Helton–Vinnikov notes' M5 section, to `06-pin-moves.md`;
  - the Finsupp-lattice correction, to `05-…`;
  - the two G5e traps and the change-of-constants trap, to `09-…`;
  - the `smul_right_injective` pitfall the census cites, to `03-…`;
  - one in the pitfalls log itself, "(M5 below)", to `06-pin-moves.md`.
* **The census**: `library-rules.md`'s "the directory census below" now names
  `.claude/tomathlib-census.md`, and so does a new sentence where the census used to be.
* **`.claude/chapter-status.md`'s chapter-6 axiom count** (in the G7 section) now names
  `.claude/chapter-status/01-chapters-4-to-7.md`.

Stale before this session, and fixed because they were in the text being moved:

* `library-rules.md` (now the census) said the `structure`s, `class` and `abbrev`s "are not among
  the one hundred and fifty-one" definitions. The twenty-eighth follow-up had deleted three and
  updated the headline figure to 148 but not this one. A recount with the census's own
  grep gives **164 modules, 949 lemmas, 148 definitions**, so it says one hundred and
  forty-eight now.
* `mathematics.md` said "see the layout paragraphs above". That has pointed at nothing since
  `records/20260922_003048` moved those paragraphs out of `CLAUDE.md`. It names
  `.claude/chapter-status/` now.
* The programme's opening called G7 "the last section". It had not been since "After G7" and
  M6's audit were added after it.
* M6 said "What follows is the audit itself", but what followed was G0a, the audit having been
  moved to the end. It names the audit's section now.

`formalization.yaml` described the standing instructions as "`CLAUDE.md` and `.claude/*.md`",
a glob that no longer covers the subdirectories. It says "the files it imports from `.claude/`"
now. Its `wall_time` counted "27 recorded sessions"; this record makes 28. Outside the
repository, the memory note `hanselka-4-1-programme.md` pointed twice at
`.claude/helton-vinnikov.md` and now points at `.claude/helton-vinnikov/03-…` to `07-…`.

## Verification

* **The split is verbatim.** Every original was backed up first. Inside the script, before any
  fix-up, the whitespace-separated tokens of each original equal those of its pieces with the
  title lines removed, in order. The one exception is the chapter-4 bullet, which was checked
  by restoring it to the end; the multiset of lines was checked as well. Afterwards, and
  independently, a token-level `difflib` comparison of each backup with its new files
  (concatenated, with the census put back at the pointer) lists 46 differences: nineteen title
  lines (the census's own title was set aside for the comparison), the moved bullet as one
  deletion and one insertion, and the replacements above. Nothing else differs.
* **The imports.** `CLAUDE.md` has 30 `@` lines and `.claude/` holds 30 `.md` files. Every
  import resolves, none is repeated, and no file is left out. The largest file is
  `tomathlib-census.md`, at 31 334 characters.
* **No dangling reference.** `grep` finds no mention of the three removed paths in `CLAUDE.md`,
  `.claude/`, `formalization.yaml`, `README.md`, `comparator/`, `tools/` or the memory notes.
  The records still mention them, as the history they are.
* **The imports load.** A fresh headless session was run with every file tool disallowed:
  `claude -p --model haiku --disallowedTools …`. It answered, in one turn, four questions whose
  answers now live only in `mathlib-pitfalls/09-…`, `chapter-status/03-…`,
  `helton-vinnikov/06-…` and `tomathlib-census.md`:
  - the `Algebra.finrank_eq_of_equiv_equiv` trap and its fix;
  - `c₃ = 1/2` and `isGreatest_isStabilityConstant_three`;
  - `pointIdeal x := RingHom.ker (AlgHom.liftEquiv k R O R x)`;
  - 164 / 949 / 148.

  For the first it named the Helton–Vinnikov file that points to the pitfall, not the pitfall
  file. But the mechanism it gave ("assigns the target's `Semiring` instance from the source
  spelling") is only in `mathlib-pitfalls/09-…`. Its request was 165 503 input tokens for a
  one-paragraph prompt.
* `python3 tools/check-formalization-yaml.py`: `OK (19 main results, 78 alignment entries)`. The
  `--lean` mode and `lake build` were not run: no Lean file changed. `make` in `papers/` was not
  run: no book file changed.

## Left to the user

* **The context cost is unchanged.** The thirty files and `CLAUDE.md` come to 408 455
  characters, 3 272 more than before (titles, pointers, the new paragraph). A split cannot lower
  Claude Code's total-size warning; making some files load on demand can. The obvious
  candidates are `helton-vinnikov/03`–`07`, about 95 000 characters of history of a finished
  programme — though they also hold its "do not retry" findings. Loading them on demand would
  change what a session knows without being told, so it is not done here.
* **`tomathlib-census.md` is the largest file and is one sentence**: a comma-separated list of
  directories, about 26 000 characters long, after a paragraph of counts of about 5 600. It is under
  the limit. Splitting it further would cut it mid-sentence; rewriting it as a list, one bullet
  per directory, would make it both readable and splittable.
* Nothing was committed. `git status` shows the three removed files as deleted and the three
  directories and `tomathlib-census.md` as untracked.

## Open `sorry`s

None; unchanged. No Lean file was touched.

## Mathlib lemmas searched

None. This session added no mathematics.

## Follow-up prompt

> Please make `helton-vinnikov/03–07` load on demand.

The prompt came at `2026-09-27T14:03:55Z`.

### The mechanism, and why this one

Claude Code has path-scoped rules. A file under `.claude/rules/`, subdirectories included, with
a `paths:` list in its YAML frontmatter is not loaded at startup. It is attached to the
conversation, once per session, when the session reads a file matching one of the patterns. The
memory documentation says so ("Path-scoped rules trigger when Claude reads files matching the
pattern, not on every tool use"; "All `.md` files are discovered recursively"), and the
installed 2.1.283 binary agrees:

* the Read tool pushes each path it reads onto `nestedMemoryAttachmentTriggers`;
* the rules are matched as gitignore-style patterns against that path, relative to the project
  root, with a trailing `/**` dropped, so a pattern naming a directory covers everything under
  it;
* a file already attached once is not attached again.

Two alternatives were not taken:

* **Only a pointer in `CLAUDE.md`** ("read these before touching X") depends on each session
  remembering to do it. The path rules make it automatic for the code the notes describe, and
  the pointer is kept for the case no file read triggers: a discussion of the programme.
* **Nested `CLAUDE.md` files**, which load the same way, would have put instruction files inside
  `ToMathlib/`, whose layout mirrors Mathlib's for upstreaming.

**One trap decided the layout.** A path-scoped rule that `@`-imports the notes, instead of
holding them, would defeat the purpose. In the binary, the loader returns a file together with
everything it imports. The startup pass keeps whatever has no `paths:`, which includes the
imported files, and the on-demand pass keeps only what has `paths:`. So an import inside a
path-scoped rule is loaded at startup and never on demand. This was read off the code, not
tested. The notes therefore moved into `.claude/rules/helton-vinnikov/` themselves, and
`CLAUDE.md` now says why.

### What changed

The five files moved to `.claude/rules/helton-vinnikov/`, under their old names, each with a
`paths:` header. Nothing else in them changed. The headers name the modules each milestone
built, taken from the census's list of what each step of the programme added:

| File | Patterns | What loads it |
|---|---|---|
| `03-theorem-4-1-places.md` | 13 | every file of `ToMathlib/NumberTheory/FunctionField/`, since its opening holds the plan and the findings that fixed the programme's shape; M2's modules elsewhere in `ToMathlib/`; `HeltonVinnikov/Hanselka.lean`; the book's §14.3.4 and §15.1.3 |
| `04-theorem-4-1-riemann-roch.md` | 15 | M3's and M4's modules, from `RiemannRoch.lean` to `ClassGroup.lean` and `RingTheory/ClassGroup/Basic.lean` |
| `05-theorem-4-1-dimension-and-curve.md` | 12 | G1's and G2's modules, and `Incidence.lean`, `Dominance.lean`, which build the spike's design |
| `06-theorem-4-1-incidence.md` | 22 | G3's, G4a's and G4b's modules |
| `07-theorem-4-1-divisibility.md` | 26 | G5's, G5e's and G6's modules, the files G6 and the review after G7 changed, `Hanselka.lean`, and the same two book sections |

Every pattern was checked to name something that exists. `lakefile.toml` and `lean-toolchain`
were deliberately left out, although M5 is in `05`: the pin-move facts are in `commands.md` and
`mathlib-pitfalls/06`, both always loaded.

Around the move:

* `CLAUDE.md`:
  - the five `@` lines are gone;
  - a new paragraph says what `03`–`07` hold and what loads them;
  - it also says to read them by hand before discussing, reopening or upstreaming the
    programme, since they record what it settled;
  - it says that a renamed or added module changes a `paths:` header, and why the text must
    stay in the rule files;
  - the table row for `.claude/helton-vinnikov/` says where `03`–`07` went.
* `library-rules.md`'s list of what a rename visits now includes the `paths:` headers, since a
  stale one stops loading silently.
* `01-real-chain.md`'s pointer to M4 and G6 names the new directory.
* `formalization.yaml` says "the files under `.claude/`", which are no longer all imported.
* The memory note `hanselka-4-1-programme.md` points at the new paths.

**Effect.** What loads at startup, `CLAUDE.md` and its 25 imports, is 314 426 characters, down
from 408 455. The five on-demand files come to 100 132 characters with their headers. A fresh
headless Haiku session's first request fell from 165 503 input tokens (the check in the first
part) to 130 634 (test A below). The prompts differ slightly, so the difference is approximate.

### Verification

* **Layout.**
  - The 25 imports resolve, and none is repeated.
  - Every `.md` under `.claude/` is either imported or a rule.
  - Each rule's header parses as a `paths:` list.
  - Nothing live refers to the old locations.
* **Test A, startup.** A fresh `claude -p --model haiku` session, with every tool disallowed,
  was asked to quote the words following one phrase each from `03`, `06` and `07`, and one from
  the always-loaded `mathlib-pitfalls/09`.
  - It could not give any of the three rule continuations: two NOT PRESENT, and for `07` a wrong
    passage taken from the census.
  - Its transcript has no nested-memory attachment.
  - It also said NOT PRESENT for the pitfalls phrase, which *is* loaded. That is a recall miss
    on a four-word phrase in 130k tokens, so its answers corroborate at best; the token count
    and the transcript are the evidence.
* **Test B, on demand.** A fresh Haiku session allowed only `Read` read the first lines of
  `ToMathlib/NumberTheory/FunctionField/Rigidity.lean`, then got the same four phrases.
  - Its transcript has exactly two `nested_memory` attachments:
    `.claude/rules/helton-vinnikov/03-theorem-4-1-places.md` (by the directory pattern) and
    `07-theorem-4-1-divisibility.md` (by name). There is none for `04`, `05` or `06`.
  - It quoted the continuations from `03` and `07` verbatim.
  - It said NOT PRESENT for `06`, correctly, and for the pitfalls phrase (the same miss as
    before).
* `python3 tools/check-formalization-yaml.py` now reports one failure, which this change did
  not cause (next section). Every other check it runs passes.

### Found, not touched

At `2026-09-27T11:46:59Z` 269 untracked files appeared under `papers/`. That was between the
two prompts, while this session was idle, and no other session transcript of this project
covers that time. The files are a copy of the repository root as it stood then: `CLAUDE.md`,
`lakefile.toml`, `lean-toolchain`, `LICENSE`, `README.md`, `formalization.yaml`, the five library
roots with their directories, and `comparator/`. All are byte-identical to the originals except
`CLAUDE.md` and `formalization.yaml`, which this follow-up changed afterwards; `.claude/` was not
copied. Two consequences:

* `python3 tools/check-formalization-yaml.py` fails with "status.sorry_count is 0, but the
  sources have 16 `sorry`". They are the copy's `papers/comparator/Challenge.lean`, which the
  checker's exemption for `comparator/Challenge.lean` does not cover.
* `papers/CLAUDE.md` is a stale copy of the root file. It would load as a nested `CLAUDE.md`
  whenever a session reads a book file; its `@.claude/…` imports would resolve under `papers/`
  and load nothing.

This session neither made nor touched the copy; it is left for the user.

### Open `sorry`s

None in the package; unchanged. The sixteen in `papers/comparator/Challenge.lean` belong to the
copy of the challenge file described above.

## Second follow-up prompt

> Please remove the copy.

The copy described above is gone. Before removing anything, three things were checked:

* the untracked files under `papers/` were exactly the files stamped 11:46–11:48 UTC: 269 of
  each, 17 top-level entries, with no tracked or ignored book file among them;
* every copied file was byte-identical to its original at the repository root, except
  `papers/CLAUDE.md` and `papers/formalization.yaml`;
* those two differed from the current root files only by the first follow-up's edits, being the
  versions this session had written in its first part.

Nothing in the copy was unique. The 17 entries were removed by exact path, with no glob. After
that, `papers/` holds no untracked file and `python3 tools/check-formalization-yaml.py` passes
again: `OK (19 main results, 78 alignment entries)`. How the copy came about was not
established. It was made while this session was idle, and not by this session.
