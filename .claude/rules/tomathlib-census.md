---
paths:
  - "ToMathlib/**"
  - "ToMathlib.lean"
  - "papers/chapter-2/**"
  - "papers/chapter-C/**"
---
# The `ToMathlib/` census

**164 modules, 949 lemmas, 148 definitions** (recounted 2026-10-23); **34 of them imported
directly by `FiniteFreeCurves/`**. The book states the same figures in chapter 2
(`papers/chapter-2/section-4/`); its Appendix C lists the modules (generated). **Recompute,
never add to the previous figure** (hand additions have drifted twice, and an import cleanup
changes the last one):

```bash
find ToMathlib -name '*.lean' | wc -l                            # modules
grep -rhE '^(theorem|lemma) ' ToMathlib | wc -l                  # lemmas
grep -rhE '^(def|noncomputable def) ' ToMathlib | wc -l          # definitions
grep -rnE '^(structure|class|abbrev|noncomputable abbrev) ' ToMathlib   # read the hits
grep -rhoE '^(public )?import ToMathlib\.\S+' FiniteFreeCurves/ | awk '{print $NF}' \
  | sort -u | wc -l                                              # imported by the main library
```

Not among the definitions: the structures `IsDominant`, `FunctionField.Place`, the class
`Algebra.IsFunctionField`, the abbrevs `Divisor`, `Pic`, `Pic.mk`, `curve`, `chartPowRing` (the
last grep also hits docstring lines starting with "class"/"structure").

What each directory holds (module count; a file named alone is the only one):

- **Algebra/** — `BigOperators/` (3: parallelogram law and `∑(f-g)²`; nonzero with vanishing sum
  is not constant; `Fin 3` identities: power sums, Gram determinant, depressed-cubic discriminant
  as squared Vandermonde), `Order/BigOperators/Ring/Finset` (a sum of squares is positive unless
  the summand vanishes; Cauchy–Schwarz on a disjoint union), `Module/` (3: `Torsion/Free`
  `Function.Injective.const_smul`; `Projective` transitivity; `SpanRank` bounds), `MvPolynomial/`
  (2), `Polynomial/` (8), `DualNumber` (the `IsScalarTower`/`SMulCommClass k k[ε] k[ε]`
  instances), `Ring/SumsOfSquares`, `Star/Basic` (composition form of `starRingEnd_self_apply`),
  `DirectSum/` (2: independent family decomposes its span; scalar tower `S → 𝒜 0 → A`),
  `Category/CommAlgCat/TensorPow` (tensor powers: finite type, nontrivial, domains, dimension).
- **AlgebraicGeometry/** — `FiberPower` (fibre powers over a base: proper, finite type, powers of
  open immersions, closed points over an algebraically closed field are tuples), `Group/Affine`
  (`algSpec`'s braided structure restated at `CommRingCat.of R`).
- **Analysis/** (14) — `Calculus/ContDiff/` (2: polynomial coefficients; quadratic Taylor bound
  for `C²`), `Calculus/ImplicitFunction/Polynomial` (single-root continuation; a new Mathlib
  file), `Calculus/LocalExtr/Rolle`, `Complex/Polynomial/Basic` (real interpolation), `Convex/`
  (2), `Matrix/` (3: `Charpoly`, `Spectrum` ordered orthogonal diagonalisation, `Normed` Frobenius
  norm `tr(MᴴM)`), `Polynomial/` (2), `Real/Sqrt` (Minkowski for `√(∑ fᵢ²)`),
  `SpecialFunctions/Gaussian/PoissonSummation`.
- **Basic/Nontrivial/Basic** (moved from `Logic/Nontrivial/` with Mathlib at v4.34.0),
  **CategoryTheory/Monoidal/TensorPow** (tensor powers; Cartesian universal property and
  reindexing projections), **Combinatorics/Enumerative/Composition**, **Data/** (`Fintype/Card`,
  `Fintype/EquivFin`, `Nat/WithBot`), **GroupTheory/Perm/Fin**, **Logic/Equiv/Fin/Basic**
  (`Equiv.finSumInsert`), **Order/Fin/Tuple**, **Topology/JacobsonSpace** (closed points of a set
  cut out chart-wise by closed sets).
- **FieldTheory/** (7) — `Extension` (`AlgHom.mem_range_of_splits`, `bijective_comp_of_splits`),
  `SeparableDegree` (separable over `⊤`), `IsAlgClosed/Basic` (universe-free `of_ringEquiv'`; `⊥`
  of an algebraically closed field), `Normal/Closure`, `IntermediateField/Adjoin/` (2: extend a
  ring hom along a root; `k⟮x⁻¹⟯ = k⟮x⟯`), `RatFunc/Complex` (`Algebra ℝ[X] ℂ[X]`,
  `Algebra (RatFunc ℝ) (RatFunc ℂ)`, conjugations, basis `1, i`, `ℂ[x] | ℝ[x]` unramified).
- **LinearAlgebra/** — `Matrix/` (5: `Charpoly/Basic` block sums for `Mᵀ.map σ = M`,
  `Charpoly/Coeff`, `Polynomial` linear entries ⟹ pencil, `Symmetric`, `Trace`),
  `QuadraticForm/Signature`, `BilinearForm/` (2: `DualLattice` Bender's lemma, `Properties`),
  `SesquilinearForm/` (4: Djoković's reduction and Harder's theorem, real and Hermitian at once),
  `Basis/` (2: `Bilinear` `repr_eq_apply`), `Isomorphisms` (`rangeEquivQuotientMapKer`),
  `Dual/Lemmas` (`κ ⊗[B] M = 0` from vanishing functionals), `Dimension/Localization` (under
  `Dimension/` because Mathlib's dimension file imports the localization one).
- **NumberTheory/** (24) — `FunctionField` (finite over every non-constant element) and
  `FunctionField/` (23), the Theorem 4.1 programme: `Defs` (`Algebra.IsFunctionField`; `F` over
  `⊥`), `Chart`, `Place`, `Divisor` (degree of a principal divisor is 0), `RiemannRoch` (`ℓ(D)`,
  Riemann's inequality, genus), `Adele`, `Differential` (**Riemann–Roch**), `Picard` (`Pic⁰`),
  `Affine`, `ClassGroup`, `BasePointFree`, `SectionRing`, `Proj` (the curve, places = closed
  points), `Holomorphy`, `BasicOpen`, `CurvePower`, `Incidence`, `GeneralDivisor`, `Rigidity`,
  `LocalModel`, `Dominance`, `Divisible` (**`FunctionField.isPicZeroDivisible`**,
  `ClassGroup.exists_pow_eq_of_isAlgClosed`), `Divisible/Real`
  (`ClassGroup.exists_pow_eq_of_isSquare_neg_one`, apart so the function-field files do not
  import the fundamental theorem of algebra). Details: `.claude/rules/helton-vinnikov/03`–`07`.
- **RingTheory/** — top level (5): `AdjoinRoot`, `FiniteStability` (tensor of finite-type is
  finite type), `LaurentSeries`, `Nullstellensatz` (closed points are `k`-points), `PicardGroup`
  (invertible modules; locally principal ⟹ invertible). `KrullDimension/` (7: `Integral` dim
  unchanged along integral extensions, `TranscendenceDegree` dim = trdeg, `NonZeroDivisors`,
  `TensorProduct`, `Zero`, `Maximal` full height of maximal ideals and Krull's bound,
  `Unramified` dominance from a vanishing cotangent space), `Spectrum/Prime/` (2: semicontinuity
  of fibre dimension; `FreeLocus`, beside `rankAtStalk` to avoid a cycle), `Derivation/` (2:
  `Flow`; a derivation maps `I^(e+1)` into `I^e`), `TensorProduct/` (4: `UniversalSection`,
  `IsDomain`, `PointIdeal` incl. the σ-lemma, `DualNumber`), `Ideal/Section` (section kernels,
  relative Cartier divisors), `Kaehler/` (2: `DedekindDomain`, `DualNumber`), `DedekindDomain/`
  (8 incl. `Ideal/Lemmas`: `AdicValuation`, `Different`, `Factorization`, `HermitianSquare`,
  `NarrowClassGroup`, `PointIdeal`, `SplitUnramified`), `FractionalIdeal/Operations`,
  `ClassGroup/Basic` (primes generate; `n`-th powers up to principal), `Localization/` (2:
  `Module`, `Away/Basic`), `Valuation/Discrete/` (2), `OrderOfVanishing/Noetherian`
  (`Ring.ordFracInt` — the one order of vanishing), `Algebraic/` (2: transcendental iff inverse;
  powers of a transcendental are independent), `AlgebraicIndependent/TranscendenceBasis`,
  `IntegralClosure/IsIntegral/Basic`, `MvPolynomial/Homogeneous`, `Polynomial/` (5 incl.
  `Cyclotomic/Roots`, `Hermite/Basic`), `PowerSeries/` (5: Hensel factorization in
  `WeierstrassPreparation`, `NewtonPuiseux`), `LaurentSeries/` (5: `NewtonPuiseux`,
  `FiniteExtension`, `Ramified`, `Real`, `Positivity`), `HahnSeries/` (2: `mapRingHom`, `Lex`),
  `AdicCompletion/Completeness`, `RootsOfUnity/Complex`, `Trace/` (4: `Basic`, `Signature`
  Sylvester, `Splits`, `LaurentSeries`), `Norm/Quadratic`.
