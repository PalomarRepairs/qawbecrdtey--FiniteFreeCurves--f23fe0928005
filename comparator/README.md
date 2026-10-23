# Checking this repository with Comparator

[Comparator](https://github.com/leanprover/comparator) is the Lean FRO's *trustworthy judge for
Lean proofs*, written for the AIMO competitions: you hand it a **challenge** module, which states
theorems and leaves them `sorry`, and a **solution** module, which states the same theorems and
proves them. It then reports whether the solution really proved the challenge — without trusting
the elaborator, the `.olean` files, or `#print axioms`. Since Lean 4.35.0 it is part of Lake, as
`lake comparator`, and needs nothing beyond the toolchain and
[bubblewrap](https://github.com/containers/bubblewrap).

This directory applies it to the repository's own headline results. It answers, mechanically, the
question an outside reader of an autoformalization project actually has: *are those theorems the
ones the paper states, and is anything smuggled in?*

## What a run certifies

For every theorem named in a config, Comparator checks that

1. the **statement** in `Solution.lean` is character-for-character the type in `Challenge.lean`,
   and that every constant either statement mentions is the *same declaration* in both
   environments — so the solution cannot quietly redefine `defect` or `SplitsIntoLines`;
2. the **whole proof-term closure** of the solution's proof uses no axiom outside the config's
   `permitted_axioms`;
3. that closure is **accepted by the Lean kernel**, replayed from a text export rather than from
   the `.olean` files the build produced.

Point 3 is the one `#print axioms` cannot give: the toolchain's `leanexport` writes the closure
as NDJSON, and the toolchain's `leanchecker` replays it in a separate, sandboxed process that
never maps an `.olean` built from this repository. With `--paranoid` the export is replayed as
well by the five other checkers the toolchain ships: `leanchecker-paranoid`, which is
`leanchecker` itself (the same `LeanChecker.lean`, Lean's own kernel) statically linked against a
hardened allocator, and four independent implementations of the kernel, `lean4lean`, `nanoda`,
`con-leche` and `con-ron`.

## What it does *not* certify here

* **The definitions are trusted input.** The challenge states the theorems in the project's own
  vocabulary — `conv`, `curvePoly`, `defect`, `IsHermiteRoots`, … — so what is certified is that
  the library's theorems have the shape claimed for them and rest only on the permitted axioms,
  not that `defect` is the right notion. Justifying the definitions is the book's job
  (`papers/`), and its Appendix A maps each of them to the paper.
* **Not a different Lean.** The exporter and the default kernel come from the toolchain that
  compiled the library (the exporter has to: the export format must match the compiler that
  wrote the `.olean` files). Independence from the elaborator comes from the separate process
  and the text export; independence from Lean's own kernel implementation comes from the four
  independent kernels `--paranoid` adds (not from `leanchecker-paranoid`, which is that kernel).

The sandbox, on the other hand, is in force: Lake evaluates the package configuration, builds
and exports inside `bwrap`, with `/` read-only, the home directories hidden, only `.lake`
writable and no network after dependency resolution. Here both modules are files of this
repository, so there is nothing hostile to contain, but the verdict does not depend on that.

## The files

| File | |
|---|---|
| `Challenge.lean` | the statements, each `:= sorry`. The trusted half: this is what the repository claims |
| `Solution.lean` | the same statements, each proved by one application of the library |
| `../comparator.json` | the config, at the repository root where `lake comparator` looks for it: the sixteen headline results; permits `propext`, `Quot.sound`, `Classical.choice` |
| `bwrap-compat.sh` | a `bwrap` for systems without `/run/user` (see *Running*) |

`Challenge.lean` and `Solution.lean` are Lake libraries of this package (`lakefile.toml`), but
deliberately **not** in `defaultTargets`: `Challenge.lean` is `sorry` throughout by design, and a
plain `lake build` should stay free of `sorry` warnings, the package itself having none.
`lake comparator` builds them itself.

## The config

`comparator.json` names the sixteen results the repository's `README.md` advertises as proved:
Walsh's theorem, Fujie's atom theorem, the Hermitian Helton–Vinnikov theorem, paper Theorem 1.1
(eq. (9) in both its Hermitian and its real symmetric form, (10), (34)), Theorem 1.2 (eqs. (11),
(12)), Corollary 1.3, Corollary 3.2, Theorem 1.5 (both halves and their agreement) and
Theorem 1.6 (one fiber, and eq. (16)). Its permitted axioms are Lean's three standard ones, so a
run that succeeds *is* the claim that none of these rests on anything else.

Until G7 of `records/20260922_013530` there was a second configuration,
`config-assumption.json`, holding `theorem_1_1_eq_9_symmetric` alone — paper eq. (9) with a
*real symmetric* pencil, which goes through Hanselka's Theorem 4.1 — and permitting `sorryAx` as
well, because that theorem was the package's single `sorry`; its point was to pin down that the
assumption reached exactly there. G6 of the same record proved the theorem
(`FunctionField.isPicZeroDivisible`, its geometric form: the Jacobian is a divisible group), and
G7 folded the statement into the main config and deleted the second configuration. The invariant
the split enforced still holds in the simpler form: a theorem whose proof reaches `sorryAx`
cannot be added to `comparator.json` without making the run fail, which is the intended behaviour.

## Running

```sh
lake comparator              # the sixteen headline results
lake comparator --paranoid   # and five more checkers
```

from the repository root, where Lake finds `comparator.json`; about five minutes, and fifteen
with `--paranoid`, under which all six checkers accept the closure of the sixteen proofs (91 242
declarations). A run builds `Challenge` and `Solution` in the sandbox, exports each, compares,
audits the axioms and replays the closure through the kernel(s); `Your solution is okay!` and
exit status 0 mean all three checks passed. Exit status 1 is a rejection (statement mismatch,
forbidden axiom, kernel rejection, failed build) **or a failure inside the run**, `bwrap`
included: one that cannot create its user namespaces or its mounts (the `/run/user` case below)
also ends in 1, so read the message before reading 1 as a verdict. Exit status 2 means the run
could not start: `bwrap` not found, no `lake-manifest.json`, or a bad config. `lake help
comparator` has the rest.

The sandbox covers `/run/user` with a `tmpfs` on top of a read-only `/`, so on a system without
that directory (OpenRC without elogind, for instance) `bwrap` stops with `Can't create file
/run/user: Read-only file system`. There, run

```sh
COMPARATOR_BWRAP=$PWD/comparator/bwrap-compat.sh lake comparator
```

`bwrap-compat.sh` passes everything to `bwrap` except the `--tmpfs` of a path that does not
exist, which would hide nothing; on a system that has every such path it changes nothing.
