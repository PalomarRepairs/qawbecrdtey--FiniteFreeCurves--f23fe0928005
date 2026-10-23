# The Comparator check (`comparator/`)

[Comparator](https://github.com/leanprover/comparator) is the Lean FRO's judge for Lean proofs,
built into Lake since Lean 4.35.0 (`lake comparator`; `lake help comparator`);
`comparator/README.md` is the full description. `comparator/Challenge.lean` states the paper's
headline results with `sorry` proofs; `comparator/Solution.lean` states the same theorems,
character for character, each proved by *one application* of the library. Comparator checks that
the statements match, that every constant they mention is the same declaration in both, that the
proof closure uses only the config's `permitted_axioms`, and that the kernel accepts the closure
replayed from a text export — `leanchecker` in another, sandboxed process that never reads an
`.olean`, which `#print axioms` cannot give; `--paranoid` adds five checkers: four independent
kernels (`lean4lean`, `nanoda`, `con-leche`, `con-ron`) and `leanchecker-paranoid`, which is
`leanchecker` on a hardened allocator, not an independent kernel.

`comparator.json` (at the root) holds the sixteen headline results and permits only `propext`,
`Quot.sound`, `Classical.choice`. **A theorem whose proof reaches `sorryAx` never goes in
`comparator.json`**: if the package acquires a documented stub again, a statement resting on it gets
a config of its own permitting `sorryAx` (as `config-assumption.json` did until G7 of
`records/20260922_013530`).

Run `lake comparator` from the repository root, in the background (about five minutes); it
builds `Challenge` and `Solution` in a `bwrap` sandbox and passes with `Your solution is okay!`,
exit 0. Exporter and kernels ship with the toolchain. **This machine has no `/run/user`**
(OpenRC), which the sandbox covers, so prefix `COMPARATOR_BWRAP=$PWD/comparator/bwrap-compat.sh`
(it drops the `--tmpfs` of a missing path), here and for `lake check`.

- `Challenge.lean` and `Solution.lean` keep **identical statements**: change the statement in
  `Challenge.lean`, mirror it, and replace each `:= sorry` by the proving application.
- The `sorry`s of `Challenge.lean` are not open `sorry`s of the package and are not listed in
  records. `Challenge`/`Solution` are outside `defaultTargets`.
- When a headline theorem changes shape or a new one enters `README.md`'s table, update both
  files, the config and `formalization.yaml` (`status.main_results` names every config theorem as a
  `comparator_theorem`) in the same session.
- The definitions are trusted input: a run certifies the shape of the theorems and the axioms
  under them, not that the definitions are the paper's (the book's job).
