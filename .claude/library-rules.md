# Structural rules for the main library

- `FiniteFreeCurves.lean` is the library root and must `import` every module under
  `FiniteFreeCurves/`. A file not reachable from the root is not built by `lake build`. The same
  holds for `ToMathlib.lean` and for each subproject's root module.
- The template placeholder `FiniteFreeCurves/Basic.lean` is gone (deleted when the modules of
  `Polynomial/` landed); do not recreate it.
- Organise modules by the paper's sections, following the planned file table in the book's
  Appendix A.1.3: `Polynomial/`, `Convolution/`, `Score/`, `Curve/`, `Equality/`,
  `Contraction/`, `Tangent/`, `Geometry/`, `Outlook/`. One paper concept per file, small files.
- Every `theorem`/`def` that corresponds to a numbered statement in the paper carries a docstring
  naming it (`/-- Paper Lemma 3.4: common collapse time. -/`). This is what ties the Lean code,
  the book, and the records together.
- **A lemma that is not about the paper does not live in a file about the paper.** A lemma that
  is about Mathlib's own objects and nothing else does not live in this package's mathematics at
  all: it goes in the **`ToMathlib/` library**, in Mathlib's own namespace, over the weakest
  typeclass the proof supports (book §2.1.4, `ms:tomathlib`). `ToMathlib/` mirrors Mathlib's
  directories — a lemma destined for `Mathlib/Algebra/Polynomial/Coeff.lean` goes in
  `ToMathlib/Algebra/Polynomial/Coeff.lean` — so that the path says where it is to be
  upstreamed; its module docstring says what the merge would cost if an import is missing. The
  path and that docstring must agree, or say why they do not (`Trace/Splits.lean` and
  `SesquilinearForm/Reduction.lean` do say). A rename therefore visits four places besides the file:
  `ToMathlib.lean`, the Appendix A.1.3 table, the chapter-2 census and the directory census
  below — plus every consumer's import and the records that name the old path —
  `FieldTheory/PrimitiveElement.lean` became
  `FieldTheory/IntermediateField/Adjoin/Basic.lean` this way in `records/20260917_180012`, and
  `Data/Finset/Card.lean` became `Data/Fintype/Card.lean` in the review of
  `records/20260919_154912`: the destination is where the lemma the proof *uses* lives
  (`Finset.card_le_univ` is in `Mathlib/Data/Fintype/Card.lean`), not where its own namespace
  would suggest.
  `ToMathlib/` imports Mathlib and nothing else; every other library may import it.
  Ninety-three modules, three hundred and twenty-five lemmas and twenty-two definitions, as of
  `records/20260921_131407` (follow-up, H7; the lemma count is mechanical, `^theorem` or
  `^lemma` at the start of a line, which is how it is to be recomputed — the H3 figure had been
  computed that way too but was transcribed as "two hundred and ninety-seven". Three under
  `Algebra/BigOperators/` (one of them the parallelogram law for a sum of squares, which
  `Curve/Defect.lean` had expanded by hand although `Polynomial/Statistics.lean` states the same
  second difference for the variance as a named lemma, and beside it the expansion
  `∑(f-g)² = ∑f² - 2∑fg + ∑g²`, which turns the two constraints of paper eq. (116) into a
  statement about the displacement; the other also holds that a nonzero family
  with vanishing coordinate sum is not constant; the third, `Algebra/BigOperators/Fin.lean`, holds
  the two identities a vector of `Fin 3 → R` with vanishing coordinate sum satisfies because it
  lies in a plane — the sum of the squares of a quadratic in it, in terms of its power sums, the
  vanishing of a Gram determinant, and the discriminant of the depressed cubic as a squared
  Vandermonde), one under
  `Algebra/Order/BigOperators/Ring/` (a sum of squares is
  positive unless the summand vanishes, which `Score/Def.lean` and `Polynomial/Statistics.lean`
  had each proved for themselves; also Cauchy–Schwarz for two families at once, on the disjoint
  union of two index sets, which is the shape a velocity `w = u ⊕ v` needs), one under `Algebra/Module/Torsion/` (a nonzero multiple of an
  injective family is injective, stated for the pointwise action on `ι → M` so that the result
  needs no pinned implicits — see the `smul_right_injective` pitfall in
  `.claude/mathlib-pitfalls.md`), two under
  `Algebra/MvPolynomial/`, eight under `Algebra/Polynomial/`, one under `Algebra/Ring/`,
  one under `Algebra/Star/` (the composition form of `starRingEnd_self_apply`, which is what
  `Polynomial.map_map` leaves behind after a double conjugation of the coefficients; H7 moved it
  there out of the `Polynomial` namespace, where nothing about it belonged),
  one under `Combinatorics/Enumerative/`, one under `GroupTheory/Perm/`,
  one under `Logic/Nontrivial/`,
  two under `Data/Fintype/`, one under
  `Data/Nat/`, four under `FieldTheory/` (one of them under `FieldTheory/Normal/`, one under
  `FieldTheory/IntermediateField/Adjoin/`, and one under `FieldTheory/RatFunc/` — the
  complexification `ℂ[x] | ℝ[x]` and `ℂ(x) | ℝ(x)`, carrying the `Algebra ℝ[X] ℂ[X]` and
  `Algebra (RatFunc ℝ) (RatFunc ℂ)` instances that Mathlib lacks, the coefficientwise
  conjugations, the basis `1, i` and the unramifiedness of `ℂ[x] | ℝ[x]`), one under
  `Order/Fin/`, one under
  `Logic/Equiv/Fin/`, one under `RingTheory/MvPolynomial/`, five under
  `RingTheory/Polynomial/`, one
  `RingTheory/AdjoinRoot.lean`, four under `RingTheory/Trace/`, one under `RingTheory/Norm/`,
  six under
  `RingTheory/DedekindDomain/` — one of them under `RingTheory/DedekindDomain/Ideal/`; the four
  added in `records/20260921_131407` are the Hermitian-square chain's H1: transport of a
  height-one prime along a ring isomorphism (`DedekindDomain/Ideal/Lemmas.lean`), of a fractional
  ideal (`FractionalIdeal/Operations.lean`), of its order at a prime
  (`DedekindDomain/Factorization.lean`, with the rigidity `eq_of_forall_count_eq`), and the
  theorem itself, `exists_ringEquivOfRingEquiv_mul_eq` in `DedekindDomain/HermitianSquare.lean` —,
  one under `RingTheory/FractionalIdeal/`, one under `RingTheory/Localization/`, five under
  `RingTheory/PowerSeries/`, two under `RingTheory/HahnSeries/`, one under
  `RingTheory/AdicCompletion/`, one under `RingTheory/RootsOfUnity/`, one
  `RingTheory/LaurentSeries.lean` with five under `RingTheory/LaurentSeries/`, fourteen under
  `Analysis/` (two of them under `Analysis/Convex/`, two under `Analysis/Polynomial/`, one under
  `Analysis/Real/` — Minkowski for a bare `√(∑ fᵢ²)`, next to Mathlib's own Cauchy–Schwarz in
  that form —, two under `Analysis/Calculus/ContDiff/` and one under
  `Analysis/Calculus/ImplicitFunction/` — the last is a new Mathlib file: neither
  `Mathlib/Analysis/Calculus/ImplicitContDiff.lean` nor
  `Mathlib/Analysis/Calculus/ContDiff/Polynomial.lean` reaches the other, so either import
  direction is acyclic, and the implicit function theorem is the higher layer; the quadratic
  Taylor bound of `Analysis/Calculus/ContDiff/RCLike.lean` is the same situation, since nothing
  in the `ContDiff` chain imports `RCLike.lean` and the merge would cost it one import of
  `ContDiff/Comp.lean` for `ContDiffAt.fderiv_right`; and three under `Analysis/Matrix/` — the
  third is `Analysis/Matrix/Normed.lean`, the squared Frobenius norm as `tr (Mᴴ M)` and its
  invariance under unitary conjugation, added by H6),
  five under `LinearAlgebra/Matrix/`, one under `LinearAlgebra/QuadraticForm/`, two under
  `LinearAlgebra/BilinearForm/` and four under `LinearAlgebra/SesquilinearForm/` (Djoković's
  reduction theory and Harder's theorem, moved there and generalized from bilinear to
  sesquilinear forms in `records/20260921_131407` (follow-up, H4), because Mathlib's
  `LinearMap.IsSymm` for `B : M →ₛₗ[σ] M →ₗ[R] R` — `σ (B x y) = B y x` — *is* the Hermitian
  condition, so the real and the Hermitian Harder–Djoković theorem are one theorem with `σ`
  the identity and `σ` coefficientwise conjugation of `ℂ[X]` respectively), two under
  `LinearAlgebra/Basis/`, one under
  `LinearAlgebra/Dimension/` — the last separate from `RingTheory/Localization/Module.lean`
  because Mathlib's dimension file imports the localization file, so a lemma needing both goes
  under `Dimension/`). General lemmas a proof needs go to *their* mirrored file, not to the file
  of the theorem that needs them (the Harder part moved three such lemmas before its review and
  its review moved a fourth, `Equiv.finSumInsert`, and relocated the sum-of-squares degree
  lemma to `Algebra/Polynomial/BigOperators.lean`, the file whose lemma its proof uses).
  A lemma that is general but is about *this project's* vocabulary stays in the main library:
  facts about `RealRooted`/`SimpleRooted` go in `Polynomial/RealRooted.lean`, about root vectors
  in `Polynomial/RootVector.lean`, about means and variances of vectors in
  `Polynomial/Statistics.lean` — including when a subproject is what needs them, since `Walsh/`
  and `Fujie/` may import `Polynomial/…`. Search Mathlib before adding one; if Mathlib has it,
  use Mathlib's and do not restate. Set up in `records/20260917_053415`, which moved seven such
  lemmas out of five files and into `ToMathlib/`.
- `sorry` is allowed only as an explicit, documented stub for a milestone that is planned but not
  yet done; list every open `sorry` in the session record.
