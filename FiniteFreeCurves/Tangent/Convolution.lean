module

public import FiniteFreeCurves.Convolution.Covariance
public import FiniteFreeCurves.Convolution.Derivative
public import FiniteFreeCurves.Convolution.RealRooted
public import FiniteFreeCurves.Convolution.Smooth
public import FiniteFreeCurves.Polynomial.Rolle

@[expose] public section

/-!
# The tangent convolution (paper Theorem 6.1, the algebraic half)

Paper §6.1, book chapter 10 §1. The inputs move affinely, `p_ε = P_{α + εu}` and
`q_ε = P_{β + εv}`, and the output `h_ε = p_ε ⊞[n] q_ε` is examined near a value `a + b` in the
rescaled coordinate `z = (x - a - b)/ε`. With

  `I = {i : αᵢ = a}`, `J = {j : βⱼ = b}`, `m = #I`, `k = #J`, `r = m + k - n`,

the paper's answer (eq. (70)–(72)) is that `ε^{-r} h_ε(a + b + εz)` converges to `c_tan Q(z)`,
where `Q` is the degree-`r` convolution of the normalized derivatives of the two velocity
polynomials `U = ∏_{i ∈ I}(z - uᵢ)`, `V = ∏_{j ∈ J}(z - vⱼ)`, and `c_tan` is a nonzero constant
built from the input roots *outside* the two blocks.

## What is formalized, and by which route

The rescaled polynomial is not an asymptotic object here but an honest polynomial family
(`rescaledPoly`), defined at `ε = 0` as well, and eq. (72) is the identity

  `h_ε(a + b + εz) = ε^r · (rescaledPoly ε)(z)`    (`eval_conv_eq`)

together with `rescaledPoly 0 = c_tan · Q` (`rescaledPoly_zero`). There is no `R(z, ε)`: the
remainder of eq. (72) is `(rescaledPoly ε - rescaledPoly 0)/ε`, and every use of it in the
paper is a statement about the family at small `ε`, which the family itself provides.

The proof is **not** the paper's double counting over permutations with exactly `r` internal
matches. Two identities do the whole job:

* substituting `εX` for the variable is covariant for `⊞[n]` up to the factor `εⁿ`
  (`comp_C_mul_X_conv`, `Convolution/Covariance.lean`), and translation is covariant outright
  (`taylor_conv_taylor`). Applied to the two inputs this gives eq. (72) with the *unreduced*
  right-hand side `(U · Ǎ_ε) ⊞[n] (V · B̌_ε)`, where `Ǎ_ε = ∏_{i ∉ I}((a - αᵢ) + ε(X - uᵢ))`
  collects the roots outside the block (`outerPoly`): each factor of `p_ε(a + εz)` with `i ∈ I`
  contributes an explicit `ε`, which is where `ε^m` — and, with `q_ε`, `ε^{m+k} = εⁿ · ε^r` —
  comes from;
* at `ε = 0` the outer factors become the constants `∏_{i ∉ I}(a - αᵢ)` and `∏_{j ∉ J}(b - βⱼ)`,
  and `U ⊞[n] V` is `(m!k!)/(n!r!)` times `Q` by the degree-reduction identity
  `conv_eq_smul_normIterDeriv_conv` (`Convolution/Derivative.lean`), which is paper eq. (65)
  iterated from degree `n` down to degree `r`.

Neither step sees a permutation, and the paper's averaging formula for `(r!/m!) U^{(m-r)}` over
the `r`-subsets of `I` is not needed at all.
-/

open Polynomial Finset
open scoped ContDiff Topology

namespace FiniteFree

variable {n : ℕ}

/-! ### The data of a collision -/

open Finset in
/-- The block of indices on which `α` takes the value `a`: the paper's `I = {i : αᵢ = a}`. -/
noncomputable def block (α : Fin n → ℝ) (a : ℝ) : Finset (Fin n) := {i | α i = a}

/-- Membership in a block. -/
@[simp] theorem mem_block {α : Fin n → ℝ} {a : ℝ} {i : Fin n} : i ∈ block α a ↔ α i = a := by
  simp [block]

/-- The size of the block of `a` is the multiplicity of `a` as a root of `P_α`. -/
theorem card_block (α : Fin n → ℝ) (a : ℝ) : #(block α a) = (rootPoly α).rootMultiplicity a :=
  (rootMultiplicity_rootPoly α a).symm

/-- A block has at most `n` elements. -/
theorem card_block_le (α : Fin n → ℝ) (a : ℝ) : #(block α a) ≤ n := by
  simpa using card_le_univ (block α a)

/-- The velocity polynomial of a block, `∏_{i ∈ I}(X - uᵢ)`: the paper's `U` and `V`. -/
noncomputable def blockPoly (u : Fin n → ℝ) (I : Finset (Fin n)) : ℝ[X] := ∏ i ∈ I, (X - C (u i))

/-- The velocity polynomial of a block is monic. -/
theorem blockPoly_monic (u : Fin n → ℝ) (I : Finset (Fin n)) : (blockPoly u I).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (u i)

/-- The velocity polynomial of a block has the size of the block as its degree. -/
theorem natDegree_blockPoly (u : Fin n → ℝ) (I : Finset (Fin n)) :
    (blockPoly u I).natDegree = #I := by
  simp [blockPoly, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (u i)]

/-- The velocity polynomial of a block is real-rooted: it is a product of linear factors. -/
theorem realRooted_blockPoly (u : Fin n → ℝ) (I : Finset (Fin n)) :
    RealRooted (blockPoly u I) :=
  Splits.prod fun _ _ ↦ Splits.X_sub_C _

/-- The roots of the velocity polynomial of a block are the velocities in that block. -/
theorem roots_blockPoly (u : Fin n → ℝ) (I : Finset (Fin n)) :
    (blockPoly u I).roots = I.val.map u := by
  have h : blockPoly u I = ((I.val.map u).map (X - C ·)).prod := by
    rw [blockPoly, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [h, roots_multiset_prod_X_sub_C]

/-- The multiplicity of `w` as a root of the velocity polynomial of `I` is the number of
indices of `I` whose velocity is `w`. -/
theorem rootMultiplicity_blockPoly (u : Fin n → ℝ) (I : Finset (Fin n)) (w : ℝ) :
    (blockPoly u I).rootMultiplicity w = #{i ∈ I | u i = w} := by
  rw [← count_roots, roots_blockPoly, Multiset.count_map]
  simp only [eq_comm]
  rfl

/-- The paper's `r = m + k - n`, the multiplicity of the output collision at `a + b`
(`rootMultiplicity_conv_add`). -/
noncomputable def tangentDegree (α β : Fin n → ℝ) (a b : ℝ) : ℕ :=
  #(block α a) + #(block β b) - n

/-- The tangent degree is at most the size of either block. -/
theorem tangentDegree_le_card_block_left (α β : Fin n → ℝ) (a b : ℝ) :
    tangentDegree α β a b ≤ #(block α a) := by
  have := card_block_le β b
  simp only [tangentDegree]
  lia

/-- The tangent degree is at most the size of either block. -/
theorem tangentDegree_le_card_block_right (α β : Fin n → ℝ) (a b : ℝ) :
    tangentDegree α β a b ≤ #(block β b) := by
  have := card_block_le α a
  simp only [tangentDegree]
  lia

/-- Paper eq. (70): the tangent polynomial of the input pair `(a, b)`, the degree-`r`
convolution of the normalized derivatives of the two velocity polynomials. -/
noncomputable def tangentPoly (α β u v : Fin n → ℝ) (a b : ℝ) : ℝ[X] :=
  normIterDeriv #(block α a) (tangentDegree α β a b) (blockPoly u (block α a)) ⊞[
      tangentDegree α β a b]
    normIterDeriv #(block β b) (tangentDegree α β a b) (blockPoly v (block β b))

/-- The tangent polynomial spelled out, for rewriting. -/
theorem tangentPoly_eq (α β u v : Fin n → ℝ) (a b : ℝ) :
    tangentPoly α β u v a b =
      normIterDeriv #(block α a) (tangentDegree α β a b) (blockPoly u (block α a)) ⊞[
          tangentDegree α β a b]
        normIterDeriv #(block β b) (tangentDegree α β a b) (blockPoly v (block β b)) :=
  rfl

/-- Paper eq. (71): the tangent constant, the factor by which the input roots outside the two
blocks scale the tangent polynomial. -/
noncomputable def tangentConst (α β : Fin n → ℝ) (a b : ℝ) : ℝ :=
  (#(block α a)).factorial * (#(block β b)).factorial /
      (n.factorial * (tangentDegree α β a b).factorial) *
    ((∏ i ∈ (block α a)ᶜ, (a - α i)) * ∏ j ∈ (block β b)ᶜ, (b - β j))

/-- The tangent constant is nonzero: the blocks are maximal, so no factor `a - αᵢ` with
`i ∉ I` vanishes. -/
theorem tangentConst_ne_zero (α β : Fin n → ℝ) (a b : ℝ) : tangentConst α β a b ≠ 0 := by
  have hfac : ∀ (ρ : Fin n → ℝ) (c : ℝ), (∏ i ∈ (block ρ c)ᶜ, (c - ρ i)) ≠ 0 := fun ρ c ↦
    Finset.prod_ne_zero_iff.2 fun i hi ↦
      sub_ne_zero.2 fun h ↦ (Finset.mem_compl.1 hi) (mem_block.2 h.symm)
  refine mul_ne_zero (div_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_))
    (mul_ne_zero (hfac α a) (hfac β b)) <;>
  exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)

/-- The outer factor `∏_{i ∉ I}((a - αᵢ) + ε(X - uᵢ))` of the rescaled polynomial: what the
input roots outside the colliding block contribute after the substitution `x = a + εz`. At
`ε = 0` it is the constant `∏_{i ∉ I}(a - αᵢ)`, which is how those roots — and only how they —
enter the tangent constant. -/
noncomputable def outerPoly (α u : Fin n → ℝ) (a ε : ℝ) : ℝ[X] :=
  ∏ i ∈ (block α a)ᶜ, (C (a - α i) + C ε * (X - C (u i)))

/-- The rescaled output family `z ↦ ε^{-r} h_ε(a + b + εz)` of paper eq. (72). It is a
polynomial family in `ε`, defined at `ε = 0` as well, where it is `c_tan · Q`
(`rescaledPoly_zero`). -/
noncomputable def rescaledPoly (α β u v : Fin n → ℝ) (a b ε : ℝ) : ℝ[X] :=
  (blockPoly u (block α a) * outerPoly α u a ε) ⊞[n] (blockPoly v (block β b) * outerPoly β v b ε)

variable (α β u v : Fin n → ℝ) (a b : ℝ)

/-! ### The tangent polynomial is monic, real-rooted, of degree `r` -/

/-- The normalized derivative of a velocity polynomial is monic of degree `r`. -/
theorem monic_normIterDeriv_blockPoly {I : Finset (Fin n)} {r : ℕ} (hr : r ≤ #I)
    (u : Fin n → ℝ) : (normIterDeriv #I r (blockPoly u I)).Monic :=
  monic_normIterDeriv (blockPoly_monic u I) (natDegree_blockPoly u I) hr

/-- The normalized derivative of a velocity polynomial has degree `r`. -/
theorem natDegree_normIterDeriv_blockPoly {I : Finset (Fin n)} {r : ℕ} (hr : r ≤ #I)
    (u : Fin n → ℝ) : (normIterDeriv #I r (blockPoly u I)).natDegree = r :=
  natDegree_normIterDeriv (blockPoly_monic u I) (natDegree_blockPoly u I) hr

/-- The normalized derivative of a velocity polynomial is real-rooted, by Rolle's theorem. -/
theorem realRooted_normIterDeriv_blockPoly (I : Finset (Fin n)) (r : ℕ) (u : Fin n → ℝ) :
    RealRooted (normIterDeriv #I r (blockPoly u I)) := by
  rw [normIterDeriv, smul_eq_C_mul]
  exact ((realRooted_blockPoly u I).iterate_derivative _).C_mul _

/-- The tangent polynomial is monic. -/
theorem tangentPoly_monic : (tangentPoly α β u v a b).Monic :=
  conv_monic (monic_normIterDeriv_blockPoly (tangentDegree_le_card_block_left α β a b) u)
    (monic_normIterDeriv_blockPoly (tangentDegree_le_card_block_right α β a b) v)
    (natDegree_normIterDeriv_blockPoly (tangentDegree_le_card_block_left α β a b) u)
    (natDegree_normIterDeriv_blockPoly (tangentDegree_le_card_block_right α β a b) v)

/-- The tangent polynomial has degree `r`. -/
theorem natDegree_tangentPoly : (tangentPoly α β u v a b).natDegree = tangentDegree α β a b :=
  natDegree_conv
    (by rw [coeff_normIterDeriv_self (blockPoly_monic u _) (natDegree_blockPoly u _)
          (tangentDegree_le_card_block_left α β a b)]
        exact one_ne_zero)
    (by rw [coeff_normIterDeriv_self (blockPoly_monic v _) (natDegree_blockPoly v _)
          (tangentDegree_le_card_block_right α β a b)]
        exact one_ne_zero)

/-- Walsh's theorem for the tangent polynomial: it is real-rooted, being the convolution of two
real-rooted polynomials of degree `r`. -/
theorem realRooted_tangentPoly : RealRooted (tangentPoly α β u v a b) :=
  (realRooted_normIterDeriv_blockPoly _ _ u).conv (realRooted_normIterDeriv_blockPoly _ _ v)
    (natDegree_normIterDeriv_blockPoly (tangentDegree_le_card_block_left α β a b) u)
    (natDegree_normIterDeriv_blockPoly (tangentDegree_le_card_block_right α β a b) v)

/-! ### Paper eq. (72): the rescaled identity -/

/-- The input side of eq. (72): after translating by `a` and substituting `εX`, the moving
input `P_{α + εu}` factors as `ε^m` times the velocity polynomial of its block and the outer
factor. Each of the `m` indices of the block contributes exactly one `ε`. -/
theorem comp_C_mul_X_taylor_rootPoly (ε : ℝ) :
    (taylor a (rootPoly (α + ε • u))).comp (C ε * X) =
      ε ^ #(block α a) • (blockPoly u (block α a) * outerPoly α u a ε) := by
  have hI : ∏ i ∈ block α a, (C ε * X - C ((α + ε • u) i - a)) =
      ε ^ #(block α a) • blockPoly u (block α a) := by
    rw [blockPoly, smul_eq_C_mul, C_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hai : α i = a := mem_block.1 hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hai, add_sub_cancel_left, C_mul, mul_sub]
  have hIc : ∏ i ∈ (block α a)ᶜ, (C ε * X - C ((α + ε • u) i - a)) = outerPoly α u a ε := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_sub, C_add, C_mul, mul_sub]
    ring
  rw [taylor_rootPoly, rootPoly, Polynomial.prod_comp]
  simp only [sub_comp, X_comp, C_comp]
  rw [← Finset.prod_mul_prod_compl (block α a), hI, hIc, smul_mul_assoc]

/-- Paper eq. (72) before dividing by `εⁿ`: the substitution `x = a + b + εz` turns `h_ε` into
`ε^{m+k}` times the rescaled polynomial, and `εⁿ` of that is what the substitution costs on the
output side. No hypothesis on `ε`, `a`, `b` or the sizes of the blocks. -/
theorem smul_comp_C_mul_X_taylor_conv (ε : ℝ) :
    ε ^ n • (taylor (a + b) (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v))).comp (C ε * X) =
      ε ^ (#(block α a) + #(block β b)) • rescaledPoly α β u v a b ε := by
  rw [← taylor_conv_taylor a b (natDegree_rootPoly _).le (natDegree_rootPoly _).le,
    ← comp_C_mul_X_conv, comp_C_mul_X_taylor_rootPoly, comp_C_mul_X_taylor_rootPoly,
    conv_smul_left, conv_smul_right, smul_smul, ← pow_add, rescaledPoly]

/-- Paper eq. (72): `h_ε(a + b + εz) = ε^r · (rescaledPoly ε)(z)` as polynomials in `z`. -/
theorem comp_C_mul_X_taylor_conv (hn : n ≤ #(block α a) + #(block β b)) {ε : ℝ} (hε : ε ≠ 0) :
    (taylor (a + b) (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v))).comp (C ε * X) =
      ε ^ tangentDegree α β a b • rescaledPoly α β u v a b ε := by
  have h := smul_comp_C_mul_X_taylor_conv α β u v a b ε
  rw [show #(block α a) + #(block β b) = n + tangentDegree α β a b by
      simp only [tangentDegree]; lia, pow_add, ← smul_smul] at h
  exact smul_right_injective ℝ[X] (pow_ne_zero n hε) h

/-- Paper eq. (72), evaluated: `h_ε(a + b + εz) = ε^r · (rescaledPoly ε)(z)`. -/
theorem eval_conv_eq (hn : n ≤ #(block α a) + #(block β b)) {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v)).eval (a + b + ε * z) =
      ε ^ tangentDegree α β a b * (rescaledPoly α β u v a b ε).eval z := by
  have h := congrArg (Polynomial.eval z) (comp_C_mul_X_taylor_conv α β u v a b hn hε)
  rw [eval_comp, eval_mul, eval_C, eval_X, taylor_eval, eval_smul, smul_eq_mul] at h
  rw [← h, add_comm (ε * z)]

/-- The roots of `h_ε` near `a + b` are exactly `a + b + εz` for `z` a root of the rescaled
polynomial: the "in particular" of paper Theorem 6.1, for `ε ≠ 0`. -/
theorem isRoot_conv_iff (hn : n ≤ #(block α a) + #(block β b)) {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v)).IsRoot (a + b + ε * z) ↔
      (rescaledPoly α β u v a b ε).IsRoot z := by
  rw [IsRoot.def, IsRoot.def, eval_conv_eq α β u v a b hn hε z,
    mul_eq_zero, or_iff_right (pow_ne_zero _ hε)]

/-! ### The value at `ε = 0`: paper eq. (70)–(71) -/

/-- At `ε = 0` the outer factor is the constant `∏_{i ∉ I}(a - αᵢ)`. -/
theorem outerPoly_zero : outerPoly α u a 0 = C (∏ i ∈ (block α a)ᶜ, (a - α i)) := by
  rw [outerPoly, map_prod]
  simp

/-- Paper eq. (70)–(71): the rescaled polynomial at `ε = 0` is `c_tan` times the tangent
polynomial. This is the whole content of the tangent convolution: the degree-`n` convolution of
the two velocity polynomials, which is what survives the substitution, is a fixed multiple of
the degree-`r` convolution of their normalized derivatives. -/
theorem rescaledPoly_zero (hn : n ≤ #(block α a) + #(block β b)) :
    rescaledPoly α β u v a b 0 = tangentConst α β a b • tangentPoly α β u v a b := by
  rw [rescaledPoly, outerPoly_zero, outerPoly_zero, mul_comm (blockPoly u _), mul_comm
    (blockPoly v _), ← smul_eq_C_mul, ← smul_eq_C_mul, conv_smul_left, conv_smul_right, smul_smul,
    conv_eq_smul_normIterDeriv_conv (le_of_eq (natDegree_blockPoly u _))
      (le_of_eq (natDegree_blockPoly v _)) (card_block_le α a) (card_block_le β b) hn,
    smul_smul, tangentConst, tangentPoly, tangentDegree]
  ring_nf

/-! ### The rescaled family is polynomial in `ε` -/

/-- The rescaled polynomial has degree at most `n`. Its degree *drops* to `r` at `ε = 0`, which
is why the smooth-roots theorem of `Polynomial/SmoothRoots.lean`, which asks for a constant
degree, does not apply to this family and `Tangent/Branches.lean` continues one root at a
time. -/
theorem natDegree_rescaledPoly_le (ε : ℝ) : (rescaledPoly α β u v a b ε).natDegree ≤ n :=
  natDegree_conv_le _ _

/-- Each coefficient of the outer factor is a polynomial in `ε`. -/
theorem contDiff_coeff_outerPoly (m : ℕ) :
    ContDiff ℝ ω (fun ε ↦ (outerPoly α u a ε).coeff m) := by
  refine Polynomial.contDiff_coeff_prod _ (fun i _ m ↦ ?_) m
  have h : (fun ε : ℝ ↦ (C (a - α i) + C ε * (X - C (u i))).coeff m) =
      fun ε ↦ (if m = 0 then a - α i else 0) +
        ε * ((if 1 = m then (1 : ℝ) else 0) - if m = 0 then u i else 0) := by
    funext ε
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_sub, coeff_X]
  rw [h]
  exact contDiff_const.add (contDiff_id.mul contDiff_const)

/-- Each coefficient of the rescaled polynomial is a polynomial in `ε`: this is what makes the
implicit function theorem available along the family. -/
theorem contDiff_coeff_rescaledPoly (m : ℕ) :
    ContDiff ℝ ω (fun ε ↦ (rescaledPoly α β u v a b ε).coeff m) :=
  contDiff_coeff_conv
    (fun m ↦ Polynomial.contDiff_coeff_mul (fun _ ↦ contDiff_const)
      (contDiff_coeff_outerPoly α u a) m)
    (fun m ↦ Polynomial.contDiff_coeff_mul (fun _ ↦ contDiff_const)
      (contDiff_coeff_outerPoly β v b) m) m

/-- The rescaled polynomial, evaluated at a fixed point, converges as `ε → 0` to `c_tan` times
the value of the tangent polynomial: its coefficients are polynomial in `ε` and its degree is
bounded. This is `rescaledPoly_zero` made into a limit, which is the form in which the tangent
cone of paper Theorem 7.1 (`Geometry/Singularities.lean`) is read off. -/
theorem tendsto_eval_rescaledPoly (hn : n ≤ #(block α a) + #(block β b)) (z : ℝ) :
    Filter.Tendsto (fun ε ↦ (rescaledPoly α β u v a b ε).eval z) (𝓝 (0 : ℝ))
      (𝓝 (tangentConst α β a b * (tangentPoly α β u v a b).eval z)) := by
  have hjoint := Polynomial.contDiffAt_eval_of_coeff (𝕜 := ℝ) (n := ω) (y₀ := (0 : ℝ))
    (fun m ↦ (contDiff_coeff_rescaledPoly α β u v a b m).contDiffAt)
    (natDegree_rescaledPoly_le α β u v a b) z
  have hcont : Filter.Tendsto (fun p : ℝ × ℝ ↦ (rescaledPoly α β u v a b p.1).eval p.2)
      (𝓝 ((0 : ℝ), z)) (𝓝 ((rescaledPoly α β u v a b 0).eval z)) := hjoint.continuousAt
  have hpair : Filter.Tendsto (fun ε : ℝ ↦ (ε, z)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ), z)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hval : (rescaledPoly α β u v a b 0).eval z
      = tangentConst α β a b * (tangentPoly α β u v a b).eval z := by
    rw [rescaledPoly_zero α β u v a b hn, eval_smul, smul_eq_mul]
  rw [← hval]
  exact hcont.comp hpair

end FiniteFree
