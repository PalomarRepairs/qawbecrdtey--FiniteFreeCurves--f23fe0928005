# The Comparator check (`comparator/`)

[Comparator](https://github.com/leanprover/comparator) is the Lean FRO's judge for Lean proofs;
`comparator/README.md` is the full description. `comparator/Challenge.lean` states the paper's
headline results with `sorry` proofs; `comparator/Solution.lean` states the same theorems,
character for character, each proved by *one application* of the library. Comparator checks that
the statements match, that every constant they mention is the same declaration in both, that the
proof closure uses only the config's `permitted_axioms`, and that the kernel accepts the closure
replayed from a text export — in another process, with a kernel of a different Lean version that
never reads an `.olean`, which `#print axioms` cannot give.

`comparator/config.json` holds the sixteen headline results and permits only `propext`,
`Quot.sound`, `Classical.choice`. **A theorem whose proof reaches `sorryAx` never goes in
`config.json`**: if the package acquires a documented stub again, a statement resting on it gets
a config of its own permitting `sorryAx` (as `config-assumption.json` did until G7 of
`records/20260922_013530`).

Run `./comparator/run.sh` from the repository root, in the background (the export is the whole
closure of sixteen proofs). The helper binaries live under `$COMPARATOR_TOOLS` (default
`../.comparator-tools/`); `run.sh` says what is missing.

- `Challenge.lean` and `Solution.lean` keep **identical statements**: change the statement in
  `Challenge.lean`, mirror it, and replace each `:= sorry` by the proving application.
- The `sorry`s of `Challenge.lean` are not open `sorry`s of the package and are not listed in
  records. `Challenge`/`Solution` are outside `defaultTargets`.
- When a headline theorem changes shape or a new one enters `README.md`'s table, update both
  files, the config and `formalization.yaml` (`status.main_results` names every config theorem as a
  `comparator_theorem`) in the same session.
- The definitions are trusted input: a run certifies the shape of the theorems and the axioms
  under them, not that the definitions are the paper's (the book's job).
