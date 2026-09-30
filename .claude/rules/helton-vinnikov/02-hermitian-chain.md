---
paths:
  - "HeltonVinnikov/**"
  - "HeltonVinnikov.lean"
  - "papers/chapter-18/**"
  - "papers/chapter-19/**"
  - "papers/chapter-20/**"
  - "papers/chapter-21/**"
  - "ToMathlib/LinearAlgebra/SesquilinearForm/**"
  - "ToMathlib/LinearAlgebra/BilinearForm/**"
  - "ToMathlib/RingTheory/LaurentSeries.lean"
  - "ToMathlib/RingTheory/LaurentSeries/**"
  - "ToMathlib/RingTheory/PowerSeries/**"
  - "ToMathlib/RingTheory/Trace/**"
  - "ToMathlib/RingTheory/DedekindDomain/**"
  - "ToMathlib/FieldTheory/RatFunc/**"
  - "ToMathlib/NumberTheory/FunctionField/Divisible/Real.lean"
---
# Helton–Vinnikov, 2: the Hermitian chain (H1–H7)

Source: `records/20260921_131407`. Hanselka's thesis, Thm. 2.4: over `ℂ` the involution `*` is
nontrivial, so a `*`-invariant divisor, even at the fixed primes, is `h(E)` for `h = 1 + *` — no
class group, no Theorem 4.1. The chain proves `heltonVinnikovHermitian`, which carries the curve
chapters' identity; `heltonVinnikov` stays the single real interface.

- **H1** `ToMathlib/RingTheory/DedekindDomain/HermitianSquare.lean`:
  `FractionalIdeal.exists_ringEquivOfRingEquiv_mul_eq(_iff)` (a nonzero `σ`-invariant fractional
  ideal is `σ(I)·I`), with transport lemmas in `Ideal/Lemmas.lean`,
  `FractionalIdeal/Operations.lean`, `Factorization.lean` (`eq_of_forall_count_eq`).
- **H2** `HermitianSquare.lean` (named for what it proves; no class group in it): `conj` (a
  `RingEquiv`, not `Star`), `complexCodifferent` (`Δ·B[i]`), `not_isSquare_neg_one_of_map_conj_eq`
  (the `*`-fixed primes are those over real points), `exists_conj_mul_eq_complexCodifferent`.
- **H3** `ToMathlib/FieldTheory/RatFunc/Complex.lean` (`Algebra ℝ[X] ℂ[X]`, `Algebra (RatFunc ℝ)
  (RatFunc ℂ)` — Mathlib has no generic `Algebra R[X] S[X]`, which would clash with
  `Algebra.id` —, conjugations, basis `1, i`, `Polynomial.differentIdeal_real_complex_eq_top`);
  `ComplexCodifferent.lean` (`ℂ[x] → L(i)` by `Complex.liftAux`, `complexCodifferent_eq_dual` by
  transitivity of the codifferent, `FractionalIdeal.dual_eq_dual_mul_dual`);
  `HermitianCodifferent.lean` (`hermTraceForm`, `algebraMap (h a b) = Tr(a* b)`,
  `bijective_hermTraceFormToDual`, `finrank_complexLattice`).
- **H4** no new theory: Mathlib's `LinearMap.IsSymm` for `B : M →ₛₗ[σ] M →ₗ[R] R` *is* the
  Hermitian condition, so Djoković's modules moved to `ToMathlib/LinearAlgebra/SesquilinearForm/`
  and were generalized in place: `LinearMap.exists_basis_isOrthoᵢ_isUnit` (for `σ` preserving
  degrees), with `LinearMap.BilinForm.exists_basis_iIsOrtho_isUnit` its `σ = id` case (write
  `LinearMap.BilinForm.iIsOrtho B b`, not `B.iIsOrtho b`). `HermitianHarder.lean`: `hermForm`,
  `exists_basis_hermTraceForm_eq_ite_C` / `_sign` / `_one`. Only the sign of a diagonal entry is
  an invariant, exactly as over `ℝ[x]`.
- **H5** `HermitianMain.lean`: `hanselka_hermitian`. "Hermitian" is `Mᵀ.map
  Polynomial.complexConjEnd = M`: **no `Star` instance on `Polynomial`**, no new predicate; the
  block-sum lemmas take `Mᵀ.map σ = M` for a ring endomorphism `σ`. Positivity
  `nonneg_eval_hermTraceForm`: `x = u + iv` gives `Tr(x̄x) = Tr(u²) + Tr(v²)`, the real
  `nonneg_toLex_trace_mul_self` — no Hermitian Sylvester, no Hermitian reduction (both chains use
  `reduction_to_irreducible`). The matrix via the sesquilinear `LinearMap.repr_eq_apply`
  (`b.repr x i = B (b i) x`; the bilinear one is a corollary through `B.flip`).
- **H6** `HermitianDegree.lean` (`∑ MᵢⱼM̄ᵢⱼ = c₁² - 2c₂`; evaluation at **real** points only,
  `Polynomial.eq_of_infinite_eval_eq`); `RepresentsOver R A B h` in `Curve/TernaryForm.lean`
  (`representsOver_real_iff`, `representsOver_of_forall_charpoly`); `HermitianStatement.lean`;
  `Curve/Pencil.lean` and `Defect.lean` generalized to Hermitian over `RCLike` (the velocity
  theorem takes a real family `P` with `(P t).map (algebraMap ℝ 𝕜) = (A + t • B).charpoly`).
  **The doubling trick `[[A,-B],[B,A]]` is not a route**: it represents `f²`, whose doubled roots
  break `StrictMono γ`.
- **H7** the book: in the previous edition (`papers/old/`) `chapter-14/section-3/subsection-5.tex`
  with milestone boxes `ms:hv-herm-*`; in the current book, chapter 21 (`thm:hv-hermitian`).
