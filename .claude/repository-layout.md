# Repository layout: one main library, three subprojects, and `ToMathlib/`

```
ToMathlib.lean, ToMathlib/                 general lemmas destined for Mathlib (imports Mathlib only)
FiniteFreeCurves.lean, FiniteFreeCurves/   the paper itself (Sections 2–8)
Walsh/                                     Walsh's theorem: ⊞_n preserves real-rootedness (proved)
Fujie/                                     Fujie's atom theorem: multiplicities of repeated output roots
HeltonVinnikov/                            Helton–Vinnikov theorem (Lax conjecture in three variables)
comparator/                                the Comparator check (see `.claude/comparator.md`)
papers/                                    the book
records/                                   session summaries
```

The three external theorems the paper relies on are not in Mathlib and have substantial proofs.
By the user's decision each is a **separate subproject**: its own top-level directory (a sibling of
`FiniteFreeCurves/`, not inside it), its own Lean library, and its own chapter in the book. Each is
to be *proved eventually*, not assumed permanently, but until then the main library may take it as
an assumption. The rules:

- **One named *assumption* per subproject**, in one file (`Walsh/Statement.lean`,
  `Fujie/Statement.lean`, `HeltonVinnikov/Statement.lean`), stubbed with a documented `sorry`
  until proved. A subproject may state a second, *different* theorem when it has one —
  `HeltonVinnikov/HermitianStatement.lean` holds `heltonVinnikovHermitian` since
  `records/20260921_131407` (H6) — as long as it is proved and is not a restatement of the
  assumption (`sorry -- the Fujie subproject; see the book, the chapter on Fujie's theorem`).
  Walsh's is **proved** (session `records/20260914_055709`, no `sorry`); Fujie's is **proved**
  (session `records/20260914_150828`, no `sorry`); Helton–Vinnikov's is **proved**
  (`records/20260917_160239`) from an *internal* assumption, `HeltonVinnikov.hanselka`, which is
  itself **proved** since `records/20260917_180012` from a smaller one,
  `HeltonVinnikov.classGroup_exists_pow_eq` in `HeltonVinnikov/Hanselka.lean` (Hanselka's
  Theorem 4.1: the class group of a Dedekind domain finitely generated over an algebraically
  closed field of characteristic zero is divisible), the package's only `sorry`. A subproject
  may hold such an internal documented stub for a planned milestone; what the rule forbids is a second
  copy of the *interface* statement, and `heltonVinnikov` is still stated exactly once.
  Exactly one file of `FiniteFreeCurves/` imports it and restates it in the forms the rest
  of the library uses; everything else consumes
  the restatements. Both consumer files exist since `records/20260915_053916`:
  `Convolution/RealRooted.lean` (Walsh; root-vector forms `realRooted_rootPoly_conv`,
  `rootPoly_sortedRoots_conv`, `exists_rootPoly_conv`) and `Convolution/Atoms.lean` (Fujie;
  `SimpleRooted.conv_of_left/right`, and since `records/20260919_154912` also
  `exists_collision_blocks_of_not_nodup`). `Atoms.lean` restates neither `RealRooted.conv` nor
  `exists_atom_of_two_le_rootMultiplicity_conv`: both are already in main-library vocabulary, so
  a restatement would be a verbatim copy, and downstream modules apply them directly, seeing them
  through the `public import` (`records/20260915_145524`). What it does add for the atom theorem
  is the passage to *root vectors*, `exists_collision_blocks_of_not_nodup`, where a multiplicity
  becomes the size of a block of coordinates (`rootMultiplicity_rootPoly`) — that is real work,
  not a copy, and it keeps only `m + k ≥ n + 2` without hiding the exact multiplicity, which
  every consumer still reaches through the atom theorem itself. The mechanical invariant is on
  imports, not on the name: no module of `FiniteFreeCurves/` other than the consumer file
  imports a subproject's `Statement.lean`. No ad-hoc `axiom`s anywhere; no second copy of the
  statement.
  Finishing a subproject must discharge the assumption without touching consumers. The interface
  declarations live in namespace `FiniteFree`; a subproject's internal lemmas live in its own
  namespace (`Walsh`, `Fujie`, `HeltonVinnikov`).
- **Every session that touches the consumers leaves the statement unchanged** unless the change is
  recorded in the session summary and mirrored in the book in the same session.
- **Import direction.** The statements are phrased in terms of the main library's foundational
  definitions (`RealRooted`, `SimpleRooted`, `⊞[n]`, `IsMonicTernaryForm`, `Represents`), so a
  subproject may
  import the foundational modules of `FiniteFreeCurves/` it needs (`Polynomial/…`,
  `Convolution/Def`), and downstream modules of `FiniteFreeCurves/` import the subproject's
  statement module. Keep the module import graph acyclic; put a definition in the lowest layer
  that needs it rather than duplicating it. Subprojects may import each other's `Statement.lean`
  in one direction only: `Fujie/` imports `Walsh.Statement` (its pencil argument needs Walsh's
  theorem).
- **Lake wiring.** All five libraries are declared (`[[lean_lib]]` entries, root modules
  `Walsh.lean` / `Fujie.lean` / `ToMathlib.lean` / `HeltonVinnikov.lean`, all in
  `defaultTargets`); `HeltonVinnikov` since `records/20260917_145632`, which wrote
  `HeltonVinnikov/Statement.lean` (the documented `sorry`, the only one in the package). The
  statement's hypothesis `IsMonicTernaryForm` and its conclusion `Represents` both live in the
  main library's `Curve/TernaryForm.lean`. That was the only module of `FiniteFreeCurves/` the
  subproject imported while it was a stub; since `records/20260917_180012` it also imports
  `Polynomial/RealRooted.lean` (in `Bivariate.lean`) and `Polynomial/RootVector.lean` (in
  `Degree.lean`), both foundational modules the import rule allows.
  The conclusion names `Represents` rather than unfolding it: the consumers state their
  side of the interface with that predicate, so unfolding it here would be the forbidden second
  copy of the statement.
- **Where the book describes them.** Chapter 1, §1.2.4 (the layout and the two rules above),
  the assumption boxes in the chapters "Walsh's theorem", "Fujie's atom theorem", and "The
  Helton–Vinnikov theorem" (Part VI, one chapter per subproject, same three-section shape:
  theorem / interface / proof strategies), and the file tables in Appendix A.1.3. The main
  library's single importer of each statement is `Convolution/RealRooted.lean`
  (Walsh, done), `Convolution/Atoms.lean` (Fujie, done) and `Curve/Defect.lean`
  (Helton–Vinnikov, done in `records/20260919_091713`: the restatement is `exists_symm_pencil`
  in terms of `Represents`, and `#print axioms` separates what rests on the assumption —
  the declarations asserting a *real symmetric* pencil exists — from everything else, which is
  unconditional). Since `records/20260921_131407` (H6) `Curve/Defect.lean` imports **two**
  statement modules of that subproject: `HeltonVinnikov.Statement` for `heltonVinnikov`, which
  carries the `sorry`, and `HeltonVinnikov.HermitianStatement` for `heltonVinnikovHermitian`,
  which does not. That is still one consumer file, which is what the rule is about; the second
  statement is a *different theorem* with its own proof, not a second copy of the assumption.
