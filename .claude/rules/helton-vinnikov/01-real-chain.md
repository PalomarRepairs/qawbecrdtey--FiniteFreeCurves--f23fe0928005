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
# Helton–Vinnikov, 1: the real chain

Sources: `records/20260917_160239`, `records/20260917_180012`, `records/20260922_013530`;
Hanselka, arXiv:1610.06634. **No `sorry`, nothing assumed.** Hanselka's Theorem 4.1 is
`FunctionField.isPicZeroDivisible` (`ToMathlib/NumberTheory/FunctionField/Divisible.lean`), with
class-group forms `ClassGroup.exists_pow_eq_of_isAlgClosed` and, over `ℝ`,
`ClassGroup.exists_pow_eq_of_isSquare_neg_one` (`…/Divisible/Real.lean`); its proof is in files
`03`–`07` beside this one.

**Interface** `heltonVinnikov`: `IsMonicTernaryForm n h` on `h : ℝ → ℝ → ℝ[X]` (`monic`,
`natDegree`, `homogeneous : ∀ m, ∃ P : MvPolynomial (Fin 2) ℝ, P.IsHomogeneous (n - m) ∧ ∀ y t,
(h y t).coeff m = eval ![y, t] P`) and `∀ y t, RealRooted (h y t)` ⊢ `∃ A B, A.IsSymm ∧ B.IsSymm ∧
Represents A B h`. Theorem 1.2 does not need it; Theorem 1.1 and Corollary 1.3 do.

**Top layer.** `Hanselka.lean` (top of the import graph): `hanselka (hf : f.Monic) (hn :
f.natDegree = n) (hr : RealRootedFamily f) : ∃ M, M.IsSymm ∧ M.charpoly = f`, from
`isPicZeroDivisible` through its `Complexification` section and `classGroupDivisible`. `Bivariate.lean`:
`RealRootedFamily (f : ℝ[X][X])`, `realRootedFamily_charpoly`. `Degree.lean` (§6): `∑ Sᵢⱼ² = c₁² -
2c₂` (`trace_mul_self_eq_charpoly_coeff`, Hermitian over any `RCLike`) ⟹
`natDegree_le_one_of_isSymm` — Frobenius norm instead of Hanselka's valuations, eigenvalues via
`Matrix.IsHermitian.eigenvalues` (avoids `Curve/Pencil.lean`); it stays here because the proofs
use `rootPoly`. "Linear entries ⟹ pencil" is `Matrix.exists_isSymm_map_C_add_X_smul` in
`ToMathlib/`. `Reduction.lean`: `exists_bivariate`, `represents_of_forall_charpoly` (`(1,0)` by
density). **No `HeltonVinnikov/Easy.lean`**: dropped, not postponed, by the user's decision (the
split case is `represents_diagonal_of_splitsIntoLines`).

**Milestones.**
- `ms:hv-irreducible` `Irreducible.lean`: `reduction_to_irreducible` (property holding for `1`,
  multiplicative, true on irreducibles; shared with the Hermitian chain), via
  `Polynomial.Monic.irreducible_iff_natDegree` and `Matrix.exists_isSymm_charpoly_eq_mul`;
  `hanselka_of_irreducible_ratFunc`. No Gauss lemma needed.
- `ms:hv-sylvester` `Sylvester.lean`: `realRooted_iff_traceForm_nonneg`,
  `realRootedFamily_iff_eval_trace_nonneg`. Sylvester in `ToMathlib/RingTheory/Trace/Signature.lean`
  (`AdjoinRoot.sigPos_traceForm`, `sigNeg_traceForm`) by subspace bounds, no orthogonal basis;
  `trace_mk_eq_sum_roots`. The real-spectrum form is not formalized.
- `ms:hv-codifferent` `Codifferent.lean`: `CurveField f`, `Normalization f` (with AKLB instances),
  `codifferent f`, `scaledTraceForm h` for `c I² = Δ`, `bijective_scaledTraceForm` (Bender; general
  form `LinearMap.BilinForm.bijective_dualSubmoduleToDual_comp_inclusion_iff`,
  `FractionalIdeal.dualSubmodule_eq_self_iff`). Lemma 2.3 is Mathlib's `not_dvd_differentIdeal_iff`.
- `ms:hv-harder` `Harder.lean`: `exists_basis_scaledTraceForm_eq_ite_C`, `_eq_ite_one`. Harder is the
  `σ = id` case of `LinearMap.exists_basis_isOrthoᵢ_isUnit` (`ToMathlib/…/SesquilinearForm/`,
  Djoković: `DominantDiagonal.lean`; `Reduction.lean`, induction on `Lex (Fin n → ℕ∞)` with
  `Equiv.finSumInsert`, stopping at the first isotropic vector; `Orthogonal.lean`).
- Newton–Puiseux, all in `ToMathlib/`, **no Puiseux field** (`X ↦ X^e` is `PowerSeries.expand`):
  `ms:hv-hensel` (`Polynomial.Monic.exists_monic_mul_of_notMem_maximalIdeal`, from Mathlib's
  Weierstrass preparation), `ms:hv-puiseux` (`exists_isRoot_map_expand`,
  `exists_map_expand_eq_prod`), `ms:hv-laurent` (`LaurentSeries.exists_splits_map_expand`),
  `ms:hv-ramified` (`LaurentSeries.exists_ringEquiv_expand`, `exists_ringHom_mapRingHom`; no Galois
  correspondence: `finrank_fieldRange_expand` plus the rescalings `LaurentSeries.rescale u`,
  `rescale_eq_self_iff`).
- `ms:hv-realsplit` (Lemma 3.4): `LaurentSeries.splits_of_splits_map_expand_rescale_neg_one`, by the
  rescalings only (`e ∣ 2n`, then `rescale I` over `ℂ`; `Polynomial.splits_of_splits_map`,
  `IsPrimitiveRoot.dvd_two_mul_of_im_zpow_eq_zero`). **The descent of the classification from `ℂ((x))` to `ℝ((x))` is not needed
  and deliberately not formalized.**
- `ms:hv-laurentsplit` (Lemma 3.3), `Unramified.lean`: `RealRootedFamily.splits_map`,
  `splits_map_comp_X_add_C`, `nonneg_toLex_trace_mul_self`. **Not Hanselka's preordering
  argument** (no preordering, no diagonalization over `ℝ(x)`, no Sylvester over `ℝ((x))`):
  positivity by approximation from real points (`AdjoinRoot.nonneg_toLex_trace_mul_self`,
  `Polynomial.coeff_nonneg_of_forall_eval_nonneg`), and a non-split factor gives the value `-(mc²)`
  (`AdjoinRoot.exists_trace_mk_mul_self_eq_neg`). Order on `ℝ⸨X⸩` is `Lex`.
- `ms:hv-unramified` (Cor. 3.5), `Unramified.lean`: `RealRootedFamily.not_dvd_differentIdeal`,
  `isUnramifiedAt`. **`L ⊗_K K_v ≅ ∏ L_w` is not needed**: splitting over `ℝ((x-a))` gives the `n`
  embeddings, `M_ji = σ_j(b_i)` is invertible mod `x - a` (the one use of `B` being the full
  integral closure), `disc = (det M)²`. General form `not_dvd_differentIdeal_of_splits`
  (`ToMathlib/RingTheory/DedekindDomain/SplitUnramified.lean`), with `Algebra.trace_eq_sum_algHom`
  and `algebraMap_discr_mem_differentIdeal`.
- `ms:hv-classgroup` (Cor. 4.2), `ClassGroup.lean`: `exists_spanSingleton_mul_sq_eq_codifferent`
  (`Δ = cI²`, `c` a sum of squares, from 2-divisibility of `ClassGroup (ComplexNormalization f)`),
  `not_isSquare_neg_one`, `irreducible_X_sq_add_one`, `exists_algebraMap_X_sub_C_mem`,
  `count_codifferent_eq_zero`; the
  corollary itself is `isNarrowSquare_of_forall_even` (`ToMathlib/…/NarrowClassGroup.lean`; "real
  prime" = `-1` not a square in the residue field; the converse is not formalized).
- `ms:hv-main` `Main.lean`: `hanselka_of_isClassGroupDivisible`; `nonneg_eval_scaledTraceForm` —
  in `Lex ℝ⸨x⸩` (evaluating at the real points off the denominators and extending by continuity
  also works — book §19.6.2, §21.4, and the `Main.lean` docstring) by
  induction over `IsSumSq` (`LaurentSeries.nonneg_coeff_zero_of_nonneg_toLex`);
  `exists_isSymm_charpoly_eq_of_basis` (`LinearMap.toMatrix b b T`, symmetric by
  `LinearMap.BilinForm.repr_eq_apply`, charpoly via `Basis.ofIsLocalizedModule` and
  `charpoly_leftMulMatrix_root`).

**Settled — do not reopen.**
- No concrete substitute for Theorem 4.1: even for a smooth curve `f'(t̄)` alternates in sign
  along the branches over a real point, so a divisor-class correction is unavoidable.
- The literature search is finished: Frey 1979 (Arch. Math. 33, in `papers/`) needs zeta
  functions over `𝔽_q`, class field theory, Lamprecht's reduction and good reduction; Knebusch
  1976 (Math. Z. 150) Thm. (5.2) and Gross–Harris 1981 (Ann. Sci. ÉNS 14) Cor. 4.3 rest on `J =
  2J`; Hecke's trace-form theorem is not known to transfer (book, `ssec:outlook-hv`).
- Do not turn `exists_pow_eq_of_isSquare_neg_one` back into a direct `ℂ` application: an `Algebra
  ℂ` instance on a concrete ring with an `Algebra ℝ` one lets `Algebra.complexToReal` (priority
  900) displace `Subalgebra.algebra'` (500) and breaks `IsScalarTower ℝ ℝ[X] _`; over a variable
  ring the binder wins.
