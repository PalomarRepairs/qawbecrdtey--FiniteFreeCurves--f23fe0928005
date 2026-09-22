# Checking this repository with Comparator

[Comparator](https://github.com/leanprover/comparator) is the Lean FRO's *trustworthy judge for
Lean proofs*, written for the AIMO competitions: you hand it a **challenge** module, which states
theorems and leaves them `sorry`, and a **solution** module, which states the same theorems and
proves them. It then reports whether the solution really proved the challenge — without trusting
the elaborator, the `.olean` files, or `#print axioms`.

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

Point 3 is the one `#print axioms` cannot give: the proof is re-checked from an export by a
kernel in a different process, built from a different Lean version, that never mmaps an olean.

## What it does *not* certify here

* **The definitions are trusted input.** The challenge states the theorems in the project's own
  vocabulary — `conv`, `curvePoly`, `defect`, `IsHermiteRoots`, … — so what is certified is that
  the library's theorems have the shape claimed for them and rest only on the permitted axioms,
  not that `defect` is the right notion. Justifying the definitions is the book's job
  (`papers/`), and Appendix A.1.1 maps each of them to the paper.
* **The sandbox is not in force** unless [`landrun`](https://github.com/Zouuup/landrun) is
  installed. Comparator sandboxes the two builds so that a *hostile* solution cannot tamper with
  the check; here both files are files of this repository, so there is nothing hostile to
  contain, and `run.sh` falls back to comparator's own development shim with a warning. Install
  `landrun` (and run under `systemd-run`, as Comparator's README describes) if you want that
  guarantee too.

## The files

| File | |
|---|---|
| `Challenge.lean` | the statements, each `:= sorry`. The trusted half: this is what the repository claims |
| `Solution.lean` | the same statements, each proved by one application of the library |
| `config.json` | the fifteen unconditional results; permits `propext`, `Quot.sound`, `Classical.choice` |
| `config-assumption.json` | the one result that rests on the package's `sorry`; permits `sorryAx` as well |
| `run.sh` | locates the tools and runs one config |

`Challenge.lean` and `Solution.lean` are Lake libraries of this package (`lakefile.toml`), but
deliberately **not** in `defaultTargets`: `Challenge.lean` is `sorry` throughout by design, and a
plain `lake build` should stay free of `sorry` warnings that are not the package's one real gap.
`run.sh` builds them itself.

## The two configs

`config.json` names the fifteen results the repository's `README.md` advertises as proved:
Walsh's theorem, Fujie's atom theorem, the Hermitian Helton–Vinnikov theorem, paper Theorem 1.1
(eqs. (9) Hermitian, (10), (34)), Theorem 1.2 (eqs. (11), (12)), Corollary 1.3, Corollary 3.2,
Theorem 1.5 (both halves and their agreement) and Theorem 1.6 (one fiber, and eq. (16)). Its
permitted axioms are Lean's three standard ones, so a run that succeeds *is* the claim that none
of these touches the package's `sorry`.

`config-assumption.json` names the one statement that does: `theorem_1_1_eq_9_symmetric`, paper
eq. (9) with a *real symmetric* pencil, which goes through Hanselka's Theorem 4.1
(`HeltonVinnikov.classGroup_exists_pow_eq`). It permits `sorryAx`, and its point is the
complement of the other config's: it pins down that the assumption reaches exactly here. Adding
a theorem to `config.json` whose proof reaches `sorryAx` makes the run fail, which is the
intended behaviour — that is the invariant the two configs together enforce.

## Building the two tools

Comparator needs its own toolchain, and it needs a `lean4export` built with **this project's**
Lean version (it has to read this project's `.olean` files). Neither belongs in this repository's
`lakefile.toml`; `run.sh` looks for them under `$COMPARATOR_TOOLS`, which defaults to a
`.comparator-tools/` directory beside the repository.

```sh
mkdir -p ../.comparator-tools && cd ../.comparator-tools

# lean4export, pinned to the last revision whose source targets Lean 4.33, built against
# 4.33.1.  Its Export/Parse.lean is byte-identical to the revision comparator itself pins,
# so the export format matches.
git clone https://github.com/leanprover/lean4export.git
cd lean4export
git checkout 15f6055e299a
echo "leanprover/lean4:v4.33.1" > lean-toolchain
lake build
cd ..

# comparator itself, on its own toolchain (it will fetch it)
git clone https://github.com/leanprover/comparator.git
cd comparator
lake build comparator
```

Optionally also install `landrun` (Go) for the sandbox, and a second kernel such as
[nanoda](https://github.com/ammkrn/nanoda_lib) — register it under `external_kernels` in a config
to have the solution checked by two independent kernels.

## Running

```sh
./comparator/run.sh                                     # config.json
./comparator/run.sh comparator/config-assumption.json
```

from the repository root. A run rebuilds `Challenge` and `Solution`, exports each, compares,
audits the axioms and replays the closure through the kernel; `Your solution is okay!` and exit
status 0 mean all three checks passed.
