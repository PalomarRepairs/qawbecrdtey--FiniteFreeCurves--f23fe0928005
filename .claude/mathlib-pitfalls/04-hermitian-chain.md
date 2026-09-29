# Pitfalls 4: the Hermitian chain (H3–H6)

Source: `records/20260921_131407` (follow-ups H3–H6).

**Codifferents, fractional ideals, the complexification**
- `DedekindDomain/Different.lean` lemmas take `(A K L B)`, not `(A K B L)` (else `failed to
  synthesize Field ↥(Normalization f)`).
- `inv_mul_cancel₀` on the concrete fractional ideals diverges: keep `I⁻¹` abstract
  (`FractionalIdeal.dual_eq_iff_mul_eq_dual_one`, ToMathlib).
- The binder `(h : conjIdeal f I * I = complexCodifferent f)` diverges even under `lake build` when
  `f` and its `Fact`s are binders; it elaborates with them as section variables and 4M heartbeats.
- `rw` of a lemma about `conjField f x` misses `↑(conjField f) x`: prove by
  `Polynomial.induction_on'`, not `ringHom_ext'`/`hom_eval₂`.
- `IsLocalization.ringEquiv_ext` does not exist; `traceForm_nondegenerate` is root-namespace.
- `Algebra.trace_trace` needs `Module.Free`/`Module.Finite` at both steps; `trace_algebraMap` gives
  `finrank R S • x`: the two towers to `L(i)` each give a factor 2, which cancel.

**Sesquilinear forms**
- Mathlib's sesquilinear API is the Hermitian one: `LinearMap.IsSymm` for `M →ₛₗ[σ] M →ₗ[R] R`
  (`eq : σ (B x y) = B y x`), `Submodule.orthogonalBilin`, `IsOrthoᵢ`, `domRestrict₁₂`,
  `IsSymm.domRestrict`; the `BilinForm` notions are defined through them (`BilinForm.isSymm_iff`),
  so bilinear → sesquilinear is a rename plus `map_smulₛₗ` in the first argument.
- `LinearMap.BilinForm` is `protected` (`open LinearMap (BilinForm)`); `B.iIsOrtho b` looks for
  `LinearMap.iIsOrtho`: write `LinearMap.BilinForm.iIsOrtho B b`.
- `LinearMap.flip_apply B m n : B.flip n m = B m n` (unflipped order): `rw` it, not `.trans`.
- `Module.finBasis` is in `LinearAlgebra/Dimension/Free.lean`, not `…/StrongRankCondition.lean`.

**Polynomials, `AdjoinRoot`, matrices, `RCLike`**
- `AdjoinRoot.mk_C` gives `of g`, another atom for `ring` than `algebraMap R (AdjoinRoot g)`:
  `simp only [algebraMap_eq]` first.
- The `@[simp]` conjugation lemma is stated unfolded (`Polynomial.complexConj_map_ofReal`, beside
  `complexConj_algebraMap`); the unfolding lemma `complexConj_apply` must not be `@[simp]`.
- `modByMonic_add_div p q` takes the polynomial `q`; `eq_of_monic_of_dvd_of_natDegree_le hp hq
  hdvd hdeg : q = p`; use `exists_eq_X_add_C_of_natDegree_le_one`, not a `rw` of
  `eq_X_add_C_of_natDegree_le_one`.
- A `refine` supplying a function literal leaves `(fun i ↦ e) i` unreduced (`split_ifs`: "no
  if-then-else conditions"): `exact` closes it by defeq, `show P from h`.
- `Matrix/Trace.lean` does not reach `Matrix/Hermitian.lean`. `IsHermitian.smul` wants
  `IsSelfAdjoint k` (`IsSelfAdjoint.all _`); `congrFun₂ h i j` gives entries.
- `RCLike.mul_conj z : z * conj z = ↑‖z‖ ^ 2` (cast inside the power); write
  `(RCLike.ofRealCLM (K := 𝕜)).contDiff`; `ContDiff.restrict_scalars` handles `k = ω`;
  `RCLike.ofReal_real_eq_id` does not fire on a goal displaying the identity (`exact`).
- `Complex.ofReal_sum` needs `Data/Complex/BigOperators.lean` (else `map_sum Complex.ofRealHom`,
  `ofRealHom_eq_coe`); `Algebra.algebraMap_self` (no `Algebra.id.map_eq_id`) with `map_id`
  specialises to `ℝ`; `Set.Infinite.mono` takes the inclusion first.

**Mathlib has**: `FractionalIdeal.dual_eq_dual_mul_dual` (codifferent in a tower, avoiding the
`FractionRing` separability instances of `differentIdeal_eq_differentIdeal_mul_differentIdeal`),
`aeval_derivative_mem_differentIdeal` with `Ideal.eq_top_of_isUnit_mem`,
`minpoly.isIntegrallyClosed_eq_field_fractions` with `Polynomial.map_injective`,
`Complex.liftAux`/`algHom_ext`/`conjAe`, `RatFunc.mapRingHom`,
`IsFractionRing.ringEquivOfRingEquiv`, `IsFractionRing.div_surjective`,
`Complex.conj_eq_iff_real`/`_re`, `LinearIndependent.pair_iff`, `Basis.unitsSMul`,
`Polynomial.isUnit_iff`, `C_injective`, `degree_map_eq_of_injective`, `PowerBasis.ofAdjoinEqTop`
(`_gen`, `_dim`; `ofAdjoinEqTop'` over a general base) with `PowerBasis.finrank`,
`Algebra.adjoin_adjoin_of_tower`, `Algebra.adjoin_induction`, `aeval_algHom_apply`,
`Matrix.fromBlocks_map`/`_transpose`, `transpose_submatrix`, `submatrix_map`.

**Mathlib lacks**: `Algebra R[X] S[X]` (it would clash with `Algebra.id` at `S = R`); any `Star` on
`Polynomial`, so no `IsHermitian` over `ℂ[x]` (carry the conjugation as a `RingEquiv`);
Harder/Djoković (`ToMathlib/LinearAlgebra/SesquilinearForm/`).
