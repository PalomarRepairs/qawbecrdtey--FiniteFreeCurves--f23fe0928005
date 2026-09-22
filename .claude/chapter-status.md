# What is proved where, chapter by chapter

What is planned to be proved where (from the book):

- **Walsh** (`Walsh/`): **done.** `FiniteFree.RealRooted.conv {p q : ℝ[X]} (hp : RealRooted p)
  (hq : RealRooted q) (hpn : p.natDegree = n) (hqn : q.natDegree = n) : RealRooted (p ⊞[n] q)`
  (no `Monic` hypotheses; the book's planned statement had them). Proved via Laguerre's theorem
  for half-planes (`Walsh/Laguerre.lean`), a polarization pairing `pair n g P` and the
  Grace–Walsh–Szegő theorem for open half-planes (`Walsh/Polarization.lean`), and the coincidence
  theorem for `⊞[n]` (`Walsh/Coincidence.lean`); no permutation formula and no
  `MvPolynomial`. Internal lemmas are in namespace `Walsh`. `Walsh/Easy.lean` (easy cases) was
  postponed by the user's decision. Consumer file `Convolution/RealRooted.lean` is written
  (derived from `RealRooted.conv`, not from the internal `Walsh.realRooted_rootPoly_conv`);
  hyperbolicity of `h_w` (book §5.1.3) is to be derived from it in `Curve/Form.lean`.
- **Fujie** (`Fujie/`): **done.** Part (ii), `FiniteFree.exists_atom_of_two_le_rootMultiplicity_conv
  {p q : ℝ[X]} (hp : RealRooted p) (hq : RealRooted q) (hpn : p.natDegree = n)
  (hqn : q.natDegree = n) {c : ℝ} (hc : 2 ≤ (p ⊞[n] q).rootMultiplicity c) : ∃ a b, a + b = c ∧
  p.IsRoot a ∧ q.IsRoot b ∧ p.rootMultiplicity a + q.rootMultiplicity b = n + (p ⊞[n] q).rootMultiplicity c`
  (no `Monic` hypotheses; the book's planned statement had them). Part (i),
  `FiniteFree.rootMultiplicity_conv_add`, is proved in the **main library**
  (`Convolution/Multiplicity.lean`) directly from the coefficient formula (trailing degrees after
  translation), not via Theorem 6.1. The proof of (ii) follows Fujie's paper (arXiv 2505.15575,
  Appendix A) with Laguerre's inequality `F F'' ≤ F'²` (`Fujie/Laguerre.lean`) replacing his
  continuity-of-roots facts: induction on `n` (multiplicity ≥ 3 via `derivative_conv`,
  `Fujie/Derivative.lean`), and for multiplicity exactly 2 a descent on the number of distinct
  roots of `p` (`Fujie/Pencil.lean`, `Fujie/Descent.lean`, `Fujie/DoubleRoot.lean`; the span
  lemma of `Fujie/Span.lean` is Fujie's Lemma A.1 via Mathlib's `Lagrange.interpolate`).
  `Fujie/Easy.lean` (easy cases) was postponed by the user's decision. Consumer file
  `Convolution/Atoms.lean` is written: "simple ⊞ real-rooted is simple" and the collision form.
- **Chapter 5 layout** (`Curve/`, done in `records/20260917_145632`): `TernaryForm.lean`
  (`IsMonicTernaryForm`, `HyperbolicFamily`, `SplitsIntoLines n h` — the last moved down from
  the book's planned `Curve/Defect.lean`, defined with `rootPoly (y • γ + t • z)`; this is the
  layer `HeltonVinnikov/` imports, no convolution), `Form.lean` (`curvePoly α β u v y t :=
  rootPoly (y • α + t • u) ⊞[n] rootPoly (y • β + t • v)`, fibers, `curvePoly_smul` via
  `scaleRoots` for every `c`, `isMonicTernaryForm_curvePoly` through
  `Multiset.prod_X_sub_C_coeff`/`Finset.esymm_map_val`, `hyperbolicFamily_curvePoly` from
  Walsh, `curve` as a subset of `Projectivization ℝ (Fin 3 → ℝ)` tested on `P.rep`), `Pencil.lean`
  (`hyperbolicFamily_of_represents`, `hasDerivAt_sortedRoots_charpoly_add_smul` with hypotheses
  `Uᵀ * U = 1`, `Uᵀ * A * U = diagonal γ`, `StrictMono γ` and *no* symmetry hypotheses,
  `sum_sq_sortedRoots_charpoly`, `offDiagEnergy U B`). `Represents A B h := ∀ y t,
  (y • A + t • B).charpoly = h y t` is in `TernaryForm.lean` with the four lemmas that only
  unfold it, because it is the Helton–Vinnikov *conclusion* as well as the curve chapters'
  hypothesis; only what needs the spectral theorem is in `Pencil.lean`. Matrix facts about
  Mathlib's objects only are in `ToMathlib/` (`LinearAlgebra/Matrix/Charpoly/{Basic,Coeff}.lean`,
  `LinearAlgebra/Matrix/Trace.lean` — including `Matrix.IsSymm.trace_mul_self` and
  `Matrix.sum_sq_apply_conj` —, `Analysis/Matrix/Charpoly.lean`
  (`Matrix.contDiff_coeff_charpoly_add_smul`), `LinearAlgebra/Matrix/Polynomial.lean`,
  `Analysis/Matrix/Spectrum.lean`, the last with the
  ordered orthogonal diagonalisation
  `Matrix.IsSymm.exists_transpose_mul_eq_one_and_diagonal_monotone` via `Tuple.sort`, which gives
  only `Monotone γ` — the `StrictMono γ` of the velocity theorem is the extra assumption that the
  eigenvalues are distinct).
- **Chapter 6 layout** (`Curve/`, done in `records/20260919_091713`): `Defect.lean` (Theorem 1.1
  and paper Example 3.1; **the single module of `FiniteFreeCurves/` that imports
  `HeltonVinnikov.Statement`**) and `Stam.lean` (Corollary 3.2). Nothing in the chapter carries
  a hypothesis on `n` (for `n ≤ 1` the defect is `0`, `h_w` already splits, and `invFisher` is
  `0` because `4/(n(n-1)²)` is `4/0 = 0`) and `defect_eq_offDiagEnergy` does not assume
  `A.IsSymm` (`hU` and `hdiag` force it, `Matrix.isSymm_of_transpose_mul_mul_eq_diagonal` in
  `ToMathlib/LinearAlgebra/Matrix/Symmetric.lean`). Two routes are shorter than the paper's:
  the `t²`-coefficient of eq. (31) is extracted as the **second difference**
  `f(1) + f(-1) - 2f(0) = 2c₂` at `t = 0, ±1`, so neither side has to be seen as a
  `Polynomial` in `t`; and "split ⟹ defect `0`" goes through
  `represents_diagonal_of_splitsIntoLines` (`TernaryForm.lean`, strengthened with
  `Monotone γ` for this) and the identity with `U = 1`, instead of the paper's
  "`γ + tz` is still increasing for small `t`, so `Jw = z`", which would need an ε-argument.
  `TernaryForm.lean` also gained `IsProductOfLinearForms` and
  `splitsIntoLines_iff_isProductOfLinearForms`, which is what makes "Paper Theorem 1.1" an
  honest docstring for the statements about `SplitsIntoLines`: the paper's conclusion is the
  unnormalised product of linear forms. **`#print axioms` is the right tool for saying how much
  of the chapter rests on the assumption**, and since `records/20260921_131407` (H6) the answer
  is *two declarations in the whole library*: `exists_symm_pencil` and its packaging
  `exists_represents_and_eigenbasis`, the paper's own eq. (9). Everything else —
  `defect_nonneg`, `defect_eq_zero_iff`, the four mathematical declarations of `Stam.lean`
  (`sum_sq_jacobian_le`, `weighted_score_contraction`, `invFisher_le_invFisher_rootMap`,
  `stam`), Corollary 1.3, all of chapter 8 and the four `optimalDirection` theorems of
  chapter 11 — is unconditional, because the identity needs only a *Hermitian* pencil and
  `heltonVinnikovHermitian` is proved. Paper
  Example 3.1 is two named theorems (`curvePoly_quadratic`, `represents_quadratic`), not the
  planned anonymous `example`s — the paper numbers eqs. (35) and (36), and the second is proved
  from the first — and it is sorry-free, which retires the book's reason for wanting an
  unconditional degree-two case of Helton–Vinnikov.
- **Chapter 7 layout** (`Curve/`, done in `records/20260919_154912`): `Collision.lean`
  (Lemma 3.3, `collision_param_unique` and its affine-chart form `collision_time_unique`),
  `Rigidity.lean` (Lemma 3.4, `exists_common_collapse`, and `variance_velocity_add`),
  `Split.lean` (`splitLocus`, eq. (46) as `curvePoly_smul_one_add_smul_balance`, Theorem 1.2 as
  `splitsIntoLines_curvePoly_iff`, `finrank_splitLocus`) and `SingularDirection.lean`
  (Corollary 1.3 as `sum_sq_jacobian_eq_iff`, with `jacobian_balance`,
  `sum_sq_jacobian_balance` and `splitLocus_inf_separatelyCentered`). **The whole chapter is
  unconditional** — `sum_sq_jacobian_eq_iff` was the one declaration reaching `sorryAx` until
  `records/20260921_131407` (H6) routed `defect_eq_zero_iff` through the Hermitian pencil; the
  split classification, which the book had listed as needing only Fujie, really does rest on
  nothing. No statement carries a hypothesis on `n` except
  `finrank_splitLocus`, which genuinely needs `2 ≤ n`. Three planned hypotheses were dropped as
  unnecessary: `(y, t) ≠ 0` in Lemma 3.3 (the conclusion `y₁t₂ = y₂t₁` is true at the origin),
  `hγ` in Lemma 3.4 (the trajectory at `t = 0` plus Fujie give it) and `hβ` in
  `finrank_splitLocus` (one nonzero `α°` suffices). Two routes are shorter than the paper's:
  paper eq. (42), the shear reducing to the separately centered space, is **not formalized at
  all** — both branches of the classification produce the two translation speeds directly, so
  nothing needs recentering — and the paper's one use of Theorem 1.1 is replaced by
  `variance_velocity_add`, the `t²`-coefficient of variance additivity along the trajectory,
  again as a second difference at `t = 0, ±1`. Lemma 3.4 and everything below it are phrased in
  **convolution vocabulary** (`rootPoly (α + t • u) ⊞[n] rootPoly (β + t • v) = rootPoly
  (γ + t • z)`), not with `curvePoly`, through the new `curvePoly_one`; the trajectory
  hypothesis is the polynomial form of the paper's "as unordered root multisets", which is
  equivalent for monic real-rooted polynomials of the same degree.
- **Chapter 8 layout** (`Equality/`, done in `records/20260921_003521`): seven modules, one more
  than the book planned. `Hermite.lean` is the vocabulary — `IsHermiteRoots α τ :=
  ∃ m, rootPoly α = taylor m (heatPoly n τ)` with its calculus (the explicit form
  `isHermiteRoots_iff_exists`, the radial score `IsHermiteRoots.score_eq_smul` and its converse
  `isHermiteRoots_of_score_eq_smul`, `.pos`, the four statistics, dilation
  `isHermiteRoots_smul_iff`, convolution `isHermiteRoots_rootMap`, heat flow
  `isHermiteRoots_heatFlow` and its **cancellation** `IsHermiteRoots.of_heatFlow`) —, then
  `WeightedScore.lean` (Proposition 4.1 as `weighted_score_eq_iff`), `Stam.lean`
  (`stam_eq_iff`), `WeightedFisher.lean` (eq. (53), Corollary 4.2), `DeBruijn.lean` (eq. (55)),
  `EntropyConcavity.lean` (eq. (56), Theorem 4.3) and `EntropyPower.lean` (Theorem 4.4, and
  Theorem 1.5 as the equivalence `invFisher_eq_iff_entropyPower_eq`, not as a conjunction of the
  two `iff`s already proved). **The whole chapter is unconditional** since `records/20260921_131407` (H6); before it, every
  inequality and every equality case reached `sorryAx` through
  `sum_sq_jacobian_eq_iff`/`sum_sq_jacobian_le`, and only `Equality/Hermite.lean`,
  `Equality/DeBruijn.lean` and ten of the fourteen declarations of `EntropyConcavity.lean` did
  not.
  Four deviations from the book's plan, all mirrored in it: `IsHermiteRoots` got its own module;
  **`λ` is not a legal Lean identifier** (it is `fun`), so the paper's `λ`, `1-λ` are `a`, `b`
  with `a + b = 1`, Mathlib's convex-combination idiom, which the book's listings had wrong;
  **Theorem 4.3 is proved along the heat flow, not along the book's `√t` interpolation** —
  substituting `t = 1/(1+σ)` and factoring `√t` out makes the three `log √t` cancel (the weights
  sum to 1) and leaves `G σ = χ[L_σ ρ] - a χ[L_σ α] - b χ[L_σ β]` on `[0,∞)`, with no square
  root of the variable anywhere, so the endpoint non-differentiability of `Real.sqrt` never
  arises and `Polynomial/SmoothRoots.lean`'s `k ≠ 0` (there is no `ContinuousAt`-only version)
  is never a problem; the limit `G σ → 0` is `G σ = g(σ^{-1/2})` with `g` continuous at `0`,
  which works because `Ω(0, ȟ) = ȟ` is *simple*; and **the equality case needs no limit
  `t ↑ 1`**, since `G ≡ 0` gives `G' σ = 0` at every `σ > 0` and the heat operator is invertible.
  de Bruijn is stated in heat time `σ`, not the paper's `t = (n-1)σ` (the `t`-form is a
  chain-rule corollary nothing uses). `entropy_concave` carries no hypothesis on `n`
  (`entropy_of_le_one`); `entropyPower_add_le` genuinely needs `2 ≤ n`, since in degree `n ≤ 1`
  every entropy power is `1`.
- **Chapter 9 layout** (`Contraction/`, done in `records/20260921_020638`): five modules, one
  more than the book planned. `Frozen.lean` is the one-root pencil (`pencilConst` = `a_j`,
  `pencilSlope` = `b_j`, paper eqs. (65)–(66), simplicity of `b_j` and of every member of the
  pencil, and the positivity of the Wronskian), `Jacobian.lean` is Theorem 5.1 (`jacobianLeft`,
  the row and column sums, `jacobianLeft_eq_div`, `jacobianLeft_pos`,
  `jacobianLeft_mem_doublyStochastic`), `Score.lean` Theorem 5.2, `Transport.lean` Theorem 5.3
  (`centeredDist`) and `Mixing.lean` Example 5.4 with paper eq. (69) — the fifth module, because
  eq. (69) is a paper statement in its own right and the file rule is one paper concept per file;
  like paper Example 3.1 it is named theorems, not anonymous `example`s.
  **The whole chapter is unconditional** (`#print axioms` reports no `sorryAx` for any of its
  declarations) and nothing in `Contraction/` imports `Curve/`. **The book's planned
  Hermite–Kakeya–Obreschkoff interlacing milestone was dropped**: with
  `W = wronskian b_j a_j = b_j a_j' - b_j' a_j` monic of degree `2n` and (from the two simplicity
  facts already in `ms:onerootpencil`) *rootless* on `ℝ`, Mathlib's
  `Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg` — whose root hypothesis is vacuous
  for a rootless polynomial — gives `W > 0`, and `E_ij = b_j(γ_i)/r'(γ_i) = W(γ_i)/r'(γ_i)²` is
  positive in one step, with no limit and no approximation of `β` by simple vectors.
  `b.roots.Nodup` is *not* droppable there: `a = X³ - X`, `b = X²` has every `a - tb` with three
  distinct real roots but `W = X⁴ + X²` vanishing at `0`. Theorem 5.3 also avoids the book's
  planned `Convex.norm_image_sub_le_of_norm_fderiv_le` plus compactness: `Fin n → ℝ` carries the
  *sup* norm, so instead the path is paired with the fixed vector `e = Ω(α̃°,β) - Ω(α°,β)` and
  `t ↦ ‖v‖₂‖e‖₂ t - ⟨Ω(α_t,β), e⟩` is strictly increasing on `[0,1]`
  (`strictMonoOn_of_deriv_pos`), which needs no integral, no compactness and no continuity of
  `t ↦ E_t`. Both Theorem 5.2 and Theorem 5.3 are packaged as the paper's equivalences
  (`sum_abs_score_rootMap_rpow_eq_iff`, `centeredDist_rootMap_lt_iff`). No statement of the chapter has a hypothesis on `n` (`¬ ∃ b, β = fun _ ↦ b` already
  forces `2 ≤ n`, `Fintype.two_le_card_of_not_const` in
  `ToMathlib/Data/Fintype/EquivFin.lean`), Theorem 5.1 needs only `Function.Injective α` and not
  `StrictMono α`, and the book's planned `score_rootMap_const : score (rootMap α (fun _ ↦ b)) =
  score α` **is false** for an unsorted `α` — `Ω` sorts its output, so the score comes back
  permuted (`exists_perm_score_rootMap_const`) and what is preserved is every `ℓᵖ` norm.
- **Chapter 10 layout** (`Tangent/`, done in `records/20260921_033602`): six modules, two more
  than the book planned, plus `Convolution/Smooth.lean`. `Convolution.lean` is eq. (70)–(72)
  (`block`, `blockPoly`, `tangentDegree`, `tangentPoly`, `tangentConst`, `outerPoly`,
  `rescaledPoly`, `eval_conv_eq`, `rescaledPoly_zero`, `isRoot_conv_iff`), `Simplicity.lean`
  Lemma 6.2, `Branches.lean` eq. (73) (`IsBranchData`, `exists_isBranchData`,
  `exists_isBranchData_of_simpleRooted`), `Discriminant.lean` Proposition 6.3,
  `Information.lean` Corollary 6.4 and `Example.lean` Example 6.5 (whose two halves were only
  connected in `records/20260921_070719`: `rootPoly_doubleCollision_left`/`_right` say that the
  polynomials `conv_doubleCollision` convolves *are* `rootPoly (α + εu)` and `rootPoly (β + εv)`,
  and `eval_conv_doubleCollision` states the rescaling `ε⁻²h_ε(εz) = -2(z²-7/3) + ε(z³-5z)` the
  module docstring had only claimed). **The whole chapter is
  unconditional** (`#print axioms` reports no `sorryAx`), and nothing in `Tangent/` imports
  `Curve/` — the affine family is written in convolution vocabulary
  (`rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v)`), so the book's planned `curvePolyAffine` was
  not defined. **Theorem 6.1 is not proved by the paper's double counting over permutations.**
  Two identities suffice: `conv_eq_smul_normIterDeriv_conv` in `Convolution/Derivative.lean`
  (paper eq. (65) iterated from degree `n` down to `m` and, after `conv_comm`, from `m` down to
  `r`, giving `p ⊞[n] q = (m!k!)/(n!r!) • (normIterDeriv m r p ⊞[r] normIterDeriv k r q)`, which
  *is* eq. (70)) and `comp_C_mul_X_conv` in `Convolution/Covariance.lean`
  (`p(cX) ⊞[n] q(cX) = cⁿ (p ⊞[n] q)(cX)`, from the coefficient formula). No permutation, no
  subset average, no `MvPolynomial`: the book's planned `rescaled : MvPolynomial (Fin 2) ℝ` and
  the averaging formula for `(r!/m!)U^{(m-r)}` are gone, and so is the planned rederivation of
  Fujie (i) from eq. (72). Lemma 6.2 **needs no discriminant**: blocks only grow with `ε`, so the
  repeated output root exists at *every* parameter and the hypothesis is one simple fiber.
  The branches are continued **one root at a time**, because `rescaledPoly ε` has degree `n` for
  `ε ≠ 0` and degree `r` at `ε = 0`, so `Polynomial/SmoothRoots.lean` (constant degree) does not
  apply; the single-root continuation was extracted from its proof into
  `ToMathlib/Analysis/Calculus/ImplicitFunction/Polynomial.lean` and `SmoothRoots.lean` now uses
  it too. `IsBranchData` carries **no** `z i` with `x i ε = γ i + ε z i ε` — the consumers need
  only the difference quotient, which `hasDerivAt` gives, and producing `z i` for a *singleton*
  cluster would need Hadamard's lemma. The atom pair of a cluster is chosen as a function of the
  root *value*, not of the index, so **the paper's uniqueness argument for the atom pair is
  needed nowhere**; indices inside a cluster are matched to the roots of `Q` by rank
  (`sortedRoots_mk_eq`). Proposition 6.3 and Corollary 6.4 drop the book's planned
  `structure CollisionData`: `M` and `D_*` are single products over ordered pairs
  (`collisionPairs`, `collisionConst`), and likewise `collisionScore`, `collisionFisher`. Their
  statements are `Tendsto … (𝓝[≠] 0) (𝓝 …)`, not the paper's analytic extension; `Even
  (collisionPairs γ)` is proved so that the `|ε|^M` form (which the logarithm wants) and the
  paper's `ε^M` form are both available. Paper eq. (80)'s second, cluster-weighted expression for
  `K` is **not** a separate statement (it would need the clusters enumerated and reindexed by
  `Fin r`); `K > 0` is the radial identity of eq. (51) restricted to the clusters
  (`sum_mul_collisionScore`), proved by the same pairing as `inner_score_self` and not as a
  corollary of it.
- **Chapter 11 layout** (`Geometry/`, done in `records/20260921_043053`): six modules, one more
  than the book planned. `LocalEquation.lean` is the vocabulary — `IsLocalEquation h x₀ y₀ G`
  (`G(X,Y) = h(x₀+X, y₀+Y, 1)`), its existence from `IsMonicTernaryForm` and its uniqueness,
  and the two bridges `IsLocalEquation.homogeneousComponent_eq_of_tendsto` (the tangent cone
  read off a rescaled limit) and `IsLocalEquation.coeff_taylor` (the fiber read off the
  components at the direction `(1,0)`) —, then `Singularities.lean` (Theorem 7.1),
  `Arrangement.lean` (Theorem 7.2 and Example 7.3), `Covering.lean` (§7.2), `Discriminant.lean`
  (Corollary 7.7's core) and `EntropyCriterion.lean` (eq. (93)–(97) and Corollary 7.8).
  **Everything is unconditional**, the four theorems about `optimalDirection` in the last module
  included: they reached `sorryAx` through Corollary 1.3 and Theorem 1.5 until
  `records/20260921_131407` (H6).
  The whole chapter is chapter 10 read through **one substitution**,
  `curvePoly_sub_smul`: in the chart `t = 1` with `Y = y + c` the fibers are the affine family
  of `Tangent/` with base configurations `u - cα`, `v - cβ` and *velocities* `α`, `β`. The
  "one simple fiber" hypothesis of Lemma 6.2 is supplied not by the paper's base fiber `[1:0]`,
  which is outside the chart, but by Lemma 3.3: the collision is at `Y = 0`, so `Y = 1` will
  do. Four deviations from the book's plan, all mirrored in it: the planned bespoke
  `Composition'` is **Mathlib's `Composition`** (`sizeUpTo`, `index`, `blocksFun` are exactly
  eq. (90)'s data); **Theorem 7.4's milestone is restated** as the two *local* facts the
  paper's proof uses — `sortedRoots_curvePoly_neg` (the half-turn negates and reverses the
  fiber, `σ_rev`) and `IsBranchData.eventually_lt_iff_pos`/`_neg` (through the collision the
  branches are ordered lexicographically by `(γ, lam)` on the right and by `(γ, -lam)` on the
  left, `σ_blk`) — because continuing a root *along a path through a singular fiber* is a
  covering-space argument Mathlib does not have and the project's own continuation theorems are
  local; **Corollary 7.6 delivers the rotation and its order, not the cycle count**
  (`monodromy_twoBlocks : monodromy (twoBlocks r s _ _) = finRotate (r+s) ^ s` and
  `orderOf_monodromy_twoBlocks = (r+s)/gcd r s`; Mathlib has `cycleType_finRotate_of_le` but
  nothing for a power of a cycle); and **`ϑ` is a supremum over the nonzero parameters** of
  `collisionRate` (chapter 10's entropy divergence rate, which is what paper eq. (94) says `ϑ`
  is), not a sum over a chosen collision fiber — that makes it projective with no case split,
  and Lemma 3.3 plus the invariance of `collisionPairs` under a dilation and a permutation
  (`collisionPairs_sortedRoots_scaleRoots`, added to `Tangent/Discriminant.lean`) makes the
  supremum attained. Corollary 7.7's combinatorial core is stated for root vectors, not
  compositions (`collisionPairs_le_of_not_const`, `collisionPairs_eq_iff`), and needs no
  `3 ≤ n`: "not constant" already forces `2 ≤ n`, and at `n = 2` the pattern `(1,1)` *is*
  `(n-1,1)`. Planned hypotheses dropped as unnecessary: `hβ` from `collisionLocus_eq`
  and `collisionLocus_self` (simplicity is used only to rule out `t = 0`, where `yα` supplies
  it) and hence from eq. (95)–(97); and the paper's `3 ≤ n` from all of (95)–(97), which hold
  degenerately at `n = 2`. Conversely `StrictMono b` in Corollary 7.5 was *kept* and made
  load-bearing by adding the ordered conclusion
  `sortedRoots n (curvePoly α β u v (-1) 1) = b ∘ c.index` — without it the proof used only
  `hb.injective` and the statement said nothing about the *order* of the composition, which is
  the whole point of the corollary. Out of scope and said so in the module docstrings: the
  global layer of Theorem 7.4 (normalization, components, absolute irreducibility), the
  identification of the subspaces of Theorem 7.2 as irreducible components of a real algebraic
  set, the count of *zeros of the binary form* `Disc_x h_w` and the rationality half of
  Corollary 7.7 (the project has no discriminant as a polynomial in the coefficients and no
  genus), and any `collisionComposition` definition.
  Two code-review findings were **declined on the record** and should not be re-raised without
  new evidence: unifying `IsBranchData.eventually_lt_iff_pos` and `_neg` (the sign-parameterised
  private lemma was drafted and measured at about as many lines as the two it would replace),
  and factoring the shared coefficientwise skeleton of `scaleRoots_conv` and `comp_C_mul_X_conv`
  in `Convolution/Covariance.lean` (a chapter-3 foundational module, outside the session's diff
  — a deliberate change for the project owner to make).
- **Chapter 15 layout** (`Outlook/`, done in `records/20260921_070719`): three modules —
  `Stability.lean`, `Coupling.lean` (Appendix A) and `Convergence.lean` (Appendix B).
  `Stability.lean` holds paper Conjecture 8.1 and its degree-three case, eq. (102). **The
  book's planned `Metric.infDist` was wrong**: Mathlib's metric on `(Fin n → ℝ) × (Fin n → ℝ)`
  is the *sup* metric, so the planned statement was a different and strictly weaker conjecture;
  `sqDistSplitLocus α β w` is the infimum over the split locus of the explicit squared Euclidean
  distance, and `sqDistSplitLocus_eq` evaluates it on `𝒱` as `‖w‖² - ⟨w, α°⊕β°⟩²/‖α°⊕β°‖²`, with
  no hypothesis (for constant inputs Lean's `x/0 = 0` gives the right answer). **The whole
  chapter is unconditional** — `#print axioms` reports no `sorryAx`, because only the
  *definition* `defect` comes from `Curve/Defect.lean` and Theorem 1.1 is not used. The proof is
  the paper's: centered vectors of `ℝ³` form a plane, `Q = 3Rg² - 3Tg - R²` is the component of
  the squared output vector orthogonal to `1` and to `g`, the Gram determinant of `Jw, g, Q`
  vanishes, and Cauchy–Schwarz on the complement of the radial line finishes it. It needs three
  things that were not there: the **third central moment adds** under `⊞[n]`
  (`sum_cube_sortedRoots_conv`, `Convolution/Moments.lean`, stated for centered inputs in every
  degree — the additivity of the third free cumulant; the *fourth* does not add), its
  **polarizations** (`sum_jacobian`, `sum_mul_balance_jacobian`, `sum_sq_mul_balance_jacobian`,
  `Score/RootMap.lean`, all instances of `sum_pow_mul_balance_jacobian`: "if the `(k+1)`-st
  central moment adds then along a separately centered line its polarization does"), and two
  `Fin 3` identities in `ToMathlib/Algebra/BigOperators/Fin.lean`. **`c₃ = 1/2` is proved
  optimal** (`isGreatest_isStabilityConstant_three`), at the paper's example
  `α = β = (-1,0,1)`, `u = v = (1,-2,1)`. That needs the *closed formula*
  `R(R³-6T²)‖Jw‖² = 6(RP-TS)² + S²(R³-6T²)` (`sum_sq_jacobian_three`, with `R, T, S, P` named
  parameters pinned by hypotheses) — in degree three the output speed is determined by four
  numbers — which is the whole geometric half of eq. (102) and is what the example computes
  `‖Jw‖² = 6` from, without ever writing `Ω(α,β) = (-√2, 0, √2)` down. `IsStabilityConstant n c`
  is the inequality for one constant and `StabilityConjecture n` is `∃ c > 0, …`. The positivity
  `6T² < R³` of eq. (102)'s denominator is the **discriminant of the depressed cubic**:
  `R³ - 6T²` is twice the squared Vandermonde of the centered output vector
  (`Fin.cube_sub_six_sq_of_sum_eq_zero`), which is positive because Fujie makes that vector
  injective. **Mathlib's metric is not the reason the distance is written out by hand**: Mathlib
  *does* have the Euclidean structure (`EuclideanSpace ℝ (Fin n)`, `WithLp 2 (· × ·)`); what is
  true is that this project's root vectors are bare `Fin n → ℝ` by design, and the *bare* product
  carries the sup metric, so `Metric.infDist` there states a different, weaker inequality. Two
  code-review findings were **declined on the record**: the five `![…] 2 = … := rfl` workarounds
  of `Contraction/Mixing.lean`, only two of which are duplicates, and binding the two vector
  literals of the optimality example with `set` — both because the example files of this project
  (`Curve/Defect.lean`, `Contraction/Mixing.lean`, `Tangent/Example.lean`) deliberately write
  their literals inline, and a `set` hides them from the `norm_num` calls that must compute with
  them.
- **Appendix A layout** (`Outlook/Coupling.lean` and `Score/Quadrature.lean`, done in
  `records/20260921_070719`, third prompt): the paper's Theorem A.1, the Hermite coupling
  spectrum. `hermiteCoupling n τ σ` is `jacobian h(τ) h(σ) ∘ inl` (paper eq. (103)) and
  `hermiteMode n m τ` is eq. (104). **The eigenvalue equation splits into two halves that are
  independent of each other.** `hermiteCoupling_hermiteMode` (eq. (110)) carries the `m`-th mode
  at parameter `τ` to the `m`-th mode at parameter `τ + σ`, with no scalar and no hypothesis on
  `m`: the perturbed family `H_{n,τ} + t ∂ᵐH_{n,τ}` is monic of degree `n` for *every* `t`
  (so `Polynomial/SmoothRoots.lean` applies with no restriction) and convolving with `H_{n,σ}` is
  the heat operator, which is linear and commutes with `∂ᵐ`, so it is the *same* family at
  parameter `τ + σ`; both ends of the chain rule are implicit differentiation of that one family.
  `pow_smul_hermiteMode` (eq. (111)) is the scalar half, from the Appell iterate
  `iterate_derivative_heatPoly` (added to `Score/Hermite.lean`,
  `∂ᵐH_{n,τ} = (n)ₘ H_{n-m,τ}` with `Nat.descFactorial`, unconditional because `descFactorial`
  vanishes for `m > n`), `scaleRoots_heatPoly` and the bookkeeping `(m-1)+(n-m) = n-1`. The
  eigenvalue is written `√(τ/(τ+σ)) ^ (m-1)`, so no `Real.rpow` appears.
  **Orthogonality (eq. (112)) needed Gauss–Hermite quadrature, which Mathlib does not have**;
  `Score/Quadrature.lean` builds it *algebraically*, with no measure and no integral: the
  Gaussian is the moment functional `gaussExpect τ p = (heatOp _ (-τ) p).eval 0`, the inverse
  heat operator at the origin, whose three needed properties are one line each from
  `heatOp_heatOp`, `heatOp_X_mul` (integration by parts `𝓛(Xp) = τ𝓛(p')`) and
  `heatOp_eq_of_le`. Hermite orthogonality `𝓛(H_aH_b) = δ_{ab} a! τᵃ` is then a three-line
  induction on `a` with `b` universally quantified — `H_{a+1,τ} = XH_{a,τ} - τH'_{a,τ}` plus
  integration by parts gives `𝓛(H_{a+1}H_b) = τ𝓛(H_aH_b')`, and the Appell property finishes
  it, with no three-term recurrence and no `a = 0` case split. Christoffel–Darboux is an
  induction on `n`; at a node it collapses the cofactor onto the kernel, which gives
  `𝓛(H_{n+1,τ}/(X - hᵢ)) = (n+1)!τⁿ/H'(hᵢ)` and hence the weight `n!τⁿ⁻¹/H'(hᵢ)²`, and
  exactness on degree `< 2n` follows by division by `H_{n,τ}` plus Lagrange interpolation done by
  hand through `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero` (Mathlib's
  `Lagrange.interpolate` is not needed: the basis is `rootPoly (h ∘ i.succAbove)`).
  Orthogonality plus the norms `τᵐ⁻¹‖v⁽ᵐ'τ⁾‖² = (n)ₘ` gives independence, a basis, symmetry,
  positive definiteness, the spectrum (eq. (106), stated elementarily as
  `∃ u ≠ 0, E u = μ • u ↔ ∃ k : Fin n, μ = √(τ/(τ+σ))^k`) and the centered contraction
  `∑ (Ew)ᵢ² ≤ (τ/(τ+σ)) ∑ wᵢ²`, which is the paper's "operator norm on `1⊥`" written out because
  `Fin n → ℝ` carries the sup norm. **The whole thing is unconditional.** Paper eq. (113)–(114),
  `E = exp(-Aₙ log((τ+σ)/τ))`, is deliberately *not* formalized (it needs a matrix ODE and
  `Matrix.exp`, and proves nothing the eigenbasis does not); neither is Example A.2, which was
  checked numerically instead — as were the modes and the eigenvalue equation itself, against a
  finite difference of `Ω`. Appendices B and C stay unscheduled. The session's code-quality pass
  moved five facts down to the lowest layer that has them, each of which had been proved inline
  somewhere already: `eval_rootPoly_self` (`P_α(αᵢ) = 0`, `Polynomial/RootVector.lean`, over any
  `CommRing`, inline in four files before), `eval_heatPoly_mul` (`Score/Hermite.lean`) and
  `sortedRoots_heatPoly_sq_mul`, `eval_heatPoly_sortedRoots`, `injective_sortedRoots_heatPoly`,
  `eval_derivative_heatPoly_ne_zero` (`Score/HermiteRoots.lean`; the injectivity was rebuilt from
  `strictMono_sortedRoots_iff` in three places).
- **Appendix B layout** (`Outlook/Convergence.lean`, done in `records/20260921_070719`, fourth
  prompt): the paper's Proposition B.1, Theorem B.2 and Corollary B.3, the local convergence of
  normalized self-convolution in root distance. `IsNormalizedRoots r` is eq. (116) as a
  three-field structure (increasing, `∑ rᵢ = 0`, `∑ rᵢ² = n(n-1)`) — *not* a `Set` and not a
  manifold: nothing in the appendix needs either, and the tangent space of eq. (120) enters only
  as the two orthogonality conditions `∑ uᵢ = 0`, `∑ uᵢhᵢ = 0`. `selfConvMap r` is eq. (117),
  defined as `2^{-1/2} • rootMap r r` because a nonnegative dilation dilates the *sorted* root
  vector, with `selfConvMap_eq_sortedRoots` the paper's form. **Proposition B.1 is one chain
  rule and then all of Appendix A**: `jacobian_diag` (added to `Score/RootMap.lean`:
  `J(u,u) = 2 J(u,0)`, from `jacobian_swap` on the diagonal) gives `DT_n(h) = √2 E_n`, and
  eq. (121), the radial multiplier `1` and the Euclidean operator norm `2^{-1/2}` on
  `T_h M_n` (stated as `IsGreatest`, attained at the third mode, hence the paper's `n ≥ 3`) are
  read off the eigenbasis. **Theorem B.2 and Corollary B.3 both come from one inequality**,
  eq. (125), `‖T_n(r) - h‖₂ ≤ 2^{-1/2}‖r-h‖₂ + K‖r-h‖₂²`, whose two halves are a quadratic
  Taylor bound and the *constraint*: `‖r‖₂² = n(n-1)` forces `2⟨h,d⟩ + ‖d‖₂² = 0`, so the one
  direction with multiplier `1` is entered only quadratically. The iteration is shared
  (`iterate_selfConvMap_of_forall`), at rate `2^{-1/2} + min(ε,(1-2^{-1/2})/2)` for B.2 and
  eq. (123) and at `(1+2^{-1/2})/2` for B.3, which then uses `1 + x ≤ exp x` and a geometric
  bound. **The whole thing is unconditional** and was checked numerically for `3 ≤ n ≤ 6`.
  Paper eq. (118)–(119), the cumulant description, is deliberately *not* formalized (it needs the
  formal logarithm of the differential symbol and proves none of B.1–B.3); Appendix C stays
  unscheduled. Two things the appendix needed do not exist in Mathlib and are now in `ToMathlib/`:
  Minkowski's inequality for a bare `√(∑ fᵢ²)` (`Analysis/Real/Sqrt.lean` — Mathlib has the
  triangle inequality only through `EuclideanSpace`/`PiLp`, and `Real.Lp_add_le` only in `rpow`
  form) and the quadratic Taylor remainder of a `C²` map (`Analysis/Calculus/ContDiff/RCLike.lean`
  — Mathlib turns `C¹` into a first-order expansion in every form but has nothing for `C²`). The
  Euclidean length itself is `euclidNorm` in `Polynomial/Statistics.lean`, the third statistic of
  a root vector after the mean and the variance, with `norm_le_euclidNorm` and
  `euclidNorm_le_sqrt_card_mul_norm` as the two comparisons with Mathlib's sup norm — which is
  what lets an analytic estimate proved in Mathlib's norm be read in this one, the constant being
  existential. The session's code-quality pass also rewired `centeredDist`
  (`Contraction/Transport.lean`) through `euclidNorm`, which it had been spelling out, generalized
  `sum_sq_hermiteCoupling_le` to `sum_sq_hermiteCoupling_le_pow` (orthogonality to the first `j`
  modes gives the factor `(τ/(τ+σ))^j`; `j = 1` is the old statement, `j = 2` the tangent space),
  and moved `∑(f-g)² = ∑f² - 2∑fg + ∑g²` to `ToMathlib/Algebra/BigOperators/Ring/Finset.lean`
  next to the parallelogram law.
- **Chapter 4 layout** (`Score/`, done): `Def.lean` (score, log-derivative form, radial pairing),
  `Information.lean` (`fisherInfo`, `invFisher`, `gapDisc`, `entropy`, `entropyPower`, scaling;
  entropy and gap product use the ordered-pairs sum `∑ i, ∑ j ∈ univ.erase i`), `Hermite.lean`
  (`heatOp`, `heatPoly`, Hermite equation and its uniqueness, `heatPoly_one`, `conv_heatPoly`,
  semigroup law, `scaleRoots_heatPoly`; over any `[Field K] [CharZero K]`),
  `HermiteRoots.lean` (simple real roots for `τ > 0`, mean, variance, radial score, Fisher
  information; over `ℝ`), `RootMap.lean` (`rootMap`, `jacobian := fderiv …`, `hasFDerivAt_rootMap`,
  swap and permutation covariance), `Transport.lean` (`heatFlow`, `hasDerivAt_heatFlow` and, since
  `records/20260921_003521`, its arbitrary-time form `hasDerivAt_heatFlow_of_simpleRooted` with
  the flow property `heatFlow_heatFlow` and the smoothing property
  `simpleRooted_heatOp_rootPoly`, `separatelyCentered`, `jacobian_score`). The smooth-roots theorem lives in
  `Polynomial/SmoothRoots.lean`. `RootMap.lean` consumes Walsh through `Convolution/RealRooted`
  and Fujie through `Convolution/Atoms`; no `Score/` module imports a `Statement.lean`.
