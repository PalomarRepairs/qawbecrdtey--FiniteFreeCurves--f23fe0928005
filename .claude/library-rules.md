# Structural rules for the libraries

- Each library root (`FiniteFreeCurves.lean`, `ToMathlib.lean`, each subproject's root) imports
  every module under it: a module not reachable from the root is not built. Do not recreate the
  template placeholder `FiniteFreeCurves/Basic.lean`.
- `FiniteFreeCurves/` is organised by the paper's sections (the book's Appendix C lists the
  modules): `Polynomial/`, `Convolution/`, `Score/`, `Curve/`, `Equality/`,
  `Contraction/`, `Tangent/`, `Geometry/`, `Outlook/`. One paper concept per file, small files.
- Every declaration that is a numbered statement of the paper names it in its docstring
  (`/-- Paper Lemma 3.4: common collapse time. -/`).
- **A lemma about Mathlib's objects only goes in `ToMathlib/`**, in Mathlib's namespace, over the
  weakest typeclass the proof supports, in the file mirroring its Mathlib destination
  (`ToMathlib/Algebra/Polynomial/Coeff.lean` for `Mathlib/Algebra/Polynomial/Coeff.lean`) — the
  destination being where the lemma the proof *uses* lives, not where its namespace suggests. Its
  module docstring says what the merge would cost if an import is missing (compute the
  *transitive* imports of the destination, never its header alone, and check the import direction
  for cycles); path and docstring agree or say why not. General lemmas a proof needs go to *their*
  mirrored file, not the file of the theorem using them. `ToMathlib/` imports Mathlib and nothing
  else; every other library may import it. Its census is `.claude/rules/tomathlib-census.md`.
- A general lemma about *this project's* vocabulary stays in the main library: `RealRooted`/
  `SimpleRooted` in `Polynomial/RealRooted.lean`, root vectors in `Polynomial/RootVector.lean`,
  means and variances in `Polynomial/Statistics.lean` — also when a subproject needs it.
- **Search Mathlib before adding a lemma or definition**; if Mathlib has it, use it and do not
  restate (reviews have deleted several restatements).
- **A rename or move of a `ToMathlib/` module** visits: `ToMathlib.lean`, every consumer's
  import, the book (rerun `papers/tools/gen-library-tables.py`; fix the `leanexcerpt`/`\file`
  paths `make` reports), the census rule file, and the `paths:` header of any `.claude/rules/`
  file naming the module (a stale one silently stops loading), and the records that name the
  old path.
- `sorry` only as an explicit, documented stub for a planned milestone; list every open `sorry` in
  the session record. There are none now.
