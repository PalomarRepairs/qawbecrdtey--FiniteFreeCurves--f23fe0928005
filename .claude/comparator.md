# The Comparator check (`comparator/`)

Since `records/20260922_003048` the repository carries a
[Comparator](https://github.com/leanprover/comparator) setup — the Lean FRO's trustworthy judge
for Lean proofs, written for the AIMO competitions. `comparator/README.md` is the full
description; what a session needs to know is below.

**What it is.** `comparator/Challenge.lean` states the paper's headline results and leaves every
proof `sorry`; `comparator/Solution.lean` states the same theorems, character for character, and
proves each by *one application* of the library. Comparator then checks that the statements
match, that every constant they mention is the same declaration in both environments, that the
whole proof-term closure uses no axiom outside the config's `permitted_axioms`, and that the
kernel accepts that closure replayed from a text export. The third check is the one
`#print axioms` cannot give, since it re-checks the proof in another process, from an export, with
a kernel built from a different Lean version that never reads an `.olean`.

**The two configs.** `comparator/config.json` holds the fifteen unconditional results and permits
only `propext`, `Quot.sound` and `Classical.choice`; `comparator/config-assumption.json` holds the
one statement that rests on the package's `sorry` (`Comparator.theorem_1_1_eq_9_symmetric`, paper
eq. (9) with a real symmetric pencil) and permits `sorryAx` as well. **A theorem whose proof
reaches `sorryAx` must never be added to `config.json`** — the run would fail, which is the
invariant the split into two configs exists to enforce.

**Running it.**

```bash
./comparator/run.sh                                     # the unconditional results
./comparator/run.sh comparator/config-assumption.json   # the one conditional one
```

from the repository root. The two helper binaries are built outside the repository, under
`$COMPARATOR_TOOLS` (default `../.comparator-tools/`); `comparator/README.md` has the commands,
and `run.sh` says what is missing if they are not there. A full run of `config.json` is not
cheap — the export is the whole transitive closure of fifteen proofs — so run it in the
background and do not expect it to be part of an ordinary edit–build loop.

**Rules for a session.**

- `Challenge.lean` and `Solution.lean` must keep **identical statements**. `Solution.lean` is
  generated from `Challenge.lean` by replacing each `:= sorry` with the application that proves
  it; if a statement changes, change it in `Challenge.lean` and mirror it.
- The `sorry`s in `Challenge.lean` are **not** open `sorry`s of the package and do not go in the
  session record's `sorry` list: they are what makes it the challenge half. The package's real
  `sorry` count is still one. `Challenge`/`Solution` are Lake libraries but are deliberately out
  of `defaultTargets`, so a plain `lake build` is unaffected by them.
- When a headline theorem changes shape, or a new one earns a place in the repository's
  `README.md` table, update `comparator/Challenge.lean`, `comparator/Solution.lean` and the
  config in the same session, exactly as the book's milestone boxes are updated.
- The statements are written in the project's own vocabulary, so the **definitions are trusted
  input**; what is certified is the shape of the theorems and the axioms under them. Do not
  describe a run as certifying that the definitions are the paper's — that is the book's job.
