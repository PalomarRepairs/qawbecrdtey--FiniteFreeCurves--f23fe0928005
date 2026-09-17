module

public import FiniteFreeCurves.Polynomial.SmoothRoots
public import FiniteFreeCurves.Convolution.RealRooted
public import FiniteFreeCurves.Convolution.Atoms

@[expose] public section

/-!
# The root map `Ω` and its Jacobian `J`

Paper eq. (22), book §4.4.1: the ordered root map sends a pair of root vectors to the sorted
root vector of the convolution,

  `Ω(α, β) = roots↑(P_α ⊞[n] P_β)`   (`rootMap`),

and its Jacobian is `J = DΩ(α, β) : ℝⁿ ⊕ ℝⁿ → ℝⁿ` (`jacobian`). Walsh's theorem, through
`Convolution/RealRooted.lean`, is what makes `Ω` a root vector at all: `P_{Ω(α,β)} = P_α ⊞[n] P_β`
(`rootPoly_rootMap`).

`jacobian α β` is Mathlib's Fréchet derivative `fderiv` of the map `(α, β) ↦ Ω(α, β)` on
`(Fin n → ℝ) × (Fin n → ℝ)`. This makes it a total definition, equal to `0` wherever `Ω` is not
differentiable; the theorem `hasFDerivAt_rootMap` says that under the paper's standing hypothesis
"the output is simple" it is the genuine derivative, and `contDiffAt_rootMap` that `Ω` is in fact
analytic there. Both come from `Polynomial/SmoothRoots.lean` applied to the family
`(α, β) ↦ P_α ⊞[n] P_β`, whose coefficients are polynomial in `(α, β)`
(`contDiff_coeff_rootPoly`, `contDiff_coeff_conv`) and whose degree is `n` everywhere
(`natDegree_rootPoly_conv`). Fujie's theorem, through `Convolution/Atoms.lean`, supplies the
hypothesis whenever one input is simple (`simpleRooted_conv_of_injective_left`), which is the
paper's remark that `J` exists even when the other input has repeated coordinates.

The last section records how `Ω` and `J` behave under the two symmetries that cost nothing at the
level of polynomials: swapping the inputs (`rootMap_comm`, `jacobian_swap`) and permuting the
coordinates of an input (`rootMap_comp_perm_left`, `jacobian_comp_perm_left`). The Jacobian
identities are the chain rule along the corresponding linear isomorphisms of `ℝⁿ ⊕ ℝⁿ`; they let
statements proved for increasingly ordered inputs (as the heat flow of `Score/Transport.lean`
produces them) be transported to merely injective inputs.
-/

open Polynomial Filter Topology
open scoped ContDiff

namespace FiniteFree

variable {n : ℕ}

/-! ### The coefficients of `P_α ⊞[n] P_β` are polynomial in `(α, β)` -/

/-- Each coefficient of `P_α` is an analytic (indeed polynomial) function of `α`. -/
theorem contDiff_coeff_rootPoly (m : ℕ) :
    ContDiff ℝ ω (fun α : Fin n → ℝ ↦ (rootPoly α).coeff m) := by
  induction n generalizing m with
  | zero =>
    simp only [rootPoly, Finset.univ_eq_empty, Finset.prod_empty]
    exact contDiff_const
  | succ n ih =>
    have htail : ContDiff ℝ ω (fun α : Fin (n + 1) → ℝ ↦ fun i : Fin n ↦ α i.succ) :=
      contDiff_pi.2 fun i ↦ contDiff_apply ℝ ℝ i.succ
    have h0 : ContDiff ℝ ω (fun α : Fin (n + 1) → ℝ ↦ α 0) := contDiff_apply ℝ ℝ 0
    simp_rw [rootPoly_succ, sub_mul, coeff_sub, coeff_C_mul]
    cases m with
    | zero =>
      simp only [coeff_X_mul_zero, zero_sub]
      exact (h0.mul ((ih 0).comp htail)).neg
    | succ m =>
      simp only [coeff_X_mul]
      exact ((ih m).comp htail).sub (h0.mul ((ih (m + 1)).comp htail))

/-- Each coefficient of `P_α ⊞[n] P_β` is an analytic (indeed polynomial) function of `(α, β)`:
the coefficient formula is a finite sum of products of coefficients of `P_α` and `P_β`. -/
theorem contDiff_coeff_conv (m : ℕ) :
    ContDiff ℝ ω
      (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ (rootPoly w.1 ⊞[n] rootPoly w.2).coeff m) := by
  rcases le_or_gt m n with hm | hm
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k ≤ n ∧ m = n - k := ⟨n - m, by lia, by lia⟩
    simp_rw [coeff_conv _ _ hk]
    refine ContDiff.sum fun ij _ ↦ ?_
    exact (contDiff_const.mul ((contDiff_coeff_rootPoly _).comp contDiff_fst)).mul
      ((contDiff_coeff_rootPoly _).comp contDiff_snd)
  · simp_rw [coeff_conv_of_lt _ _ hm]
    exact contDiff_const

/-! ### The root map -/

/-- The ordered root map `Ω(α, β) = roots↑(P_α ⊞[n] P_β)` (paper eq. (22)). -/
noncomputable def rootMap (α β : Fin n → ℝ) : Fin n → ℝ :=
  sortedRoots n (rootPoly α ⊞[n] rootPoly β)

/-- Walsh's theorem in root-map form: `P_{Ω(α,β)} = P_α ⊞[n] P_β`. -/
theorem rootPoly_rootMap (α β : Fin n → ℝ) :
    rootPoly (rootMap α β) = rootPoly α ⊞[n] rootPoly β :=
  rootPoly_sortedRoots_conv α β

/-- `Ω` is symmetric in its two arguments. -/
theorem rootMap_comm (α β : Fin n → ℝ) : rootMap α β = rootMap β α := by
  rw [rootMap, rootMap, conv_comm]

/-- `Ω` does not see the order of the coordinates of its left argument. -/
theorem rootMap_comp_perm_left (α β : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    rootMap (α ∘ σ) β = rootMap α β := by
  rw [rootMap, rootMap, rootPoly_comp_perm]

/-- `Ω` does not see the order of the coordinates of its right argument. -/
theorem rootMap_comp_perm_right (α β : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    rootMap α (β ∘ σ) = rootMap α β := by
  rw [rootMap, rootMap, rootPoly_comp_perm]

/-- `Ω(α, β)` is increasingly ordered. -/
theorem monotone_rootMap (α β : Fin n → ℝ) : Monotone (rootMap α β) :=
  sortedRoots_monotone (((realRooted_rootPoly_conv α β).natDegree_eq_card_roots).symm.trans
    (natDegree_rootPoly_conv α β)).ge

/-- `Ω(α, β)` is strictly increasing when the output is simple-rooted. -/
theorem strictMono_rootMap {α β : Fin n → ℝ} (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    StrictMono (rootMap α β) :=
  (strictMono_sortedRoots_iff (natDegree_rootPoly_conv α β) h.realRooted).2 h.nodup

/-- Fujie's theorem in root-vector form: a simple left input makes the output simple. -/
theorem simpleRooted_conv_of_injective_left {α : Fin n → ℝ} (hα : Function.Injective α)
    (β : Fin n → ℝ) : SimpleRooted (rootPoly α ⊞[n] rootPoly β) :=
  ((simpleRooted_rootPoly_iff α).2 hα).conv_of_left (realRooted_rootPoly β) (natDegree_rootPoly α)
    (natDegree_rootPoly β)

/-- Fujie's theorem in root-vector form: a simple right input makes the output simple. -/
theorem simpleRooted_conv_of_injective_right (α : Fin n → ℝ) {β : Fin n → ℝ}
    (hβ : Function.Injective β) : SimpleRooted (rootPoly α ⊞[n] rootPoly β) := by
  rw [conv_comm]
  exact simpleRooted_conv_of_injective_left hβ α

/-! ### The Jacobian -/

/-- The Jacobian `J = DΩ(α, β)` of the root map (paper eq. (22)), as the Fréchet derivative of
`(α, β) ↦ Ω(α, β)`. Total: it is `0` where `Ω` is not differentiable, and `hasFDerivAt_rootMap`
says it is the true derivative when the output is simple-rooted. -/
noncomputable def jacobian (α β : Fin n → ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
  fderiv ℝ (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootMap w.1 w.2) (α, β)

/-- Near a pair with simple-rooted output, the output stays simple-rooted. -/
theorem eventually_simpleRooted_conv {α β : Fin n → ℝ}
    (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    ∀ᶠ w in 𝓝 (α, β), SimpleRooted (rootPoly w.1 ⊞[n] rootPoly w.2) :=
  eventually_simpleRooted (P := fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootPoly w.1 ⊞[n] rootPoly w.2)
    (by simp) (fun m ↦ (contDiff_coeff_conv m).contDiffAt) (fun w ↦ natDegree_rootPoly_conv _ _) h

/-- `Ω` is analytic at a pair with simple-rooted output. -/
theorem contDiffAt_rootMap {α β : Fin n → ℝ} (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    ContDiffAt ℝ ω (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootMap w.1 w.2) (α, β) :=
  contDiffAt_sortedRoots (P := fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootPoly w.1 ⊞[n] rootPoly w.2)
    (by simp) (fun m ↦ (contDiff_coeff_conv m).contDiffAt) (fun w ↦ natDegree_rootPoly_conv _ _) h

/-- Paper eq. (22): at a pair with simple-rooted output, `J` is the derivative of `Ω`. -/
theorem hasFDerivAt_rootMap {α β : Fin n → ℝ} (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) :
    HasFDerivAt (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootMap w.1 w.2) (jacobian α β) (α, β) :=
  ((contDiffAt_rootMap h).differentiableAt (by simp)).hasFDerivAt

/-- The one fact behind every symmetry of `J`: a continuous linear substitution `T` of the
velocity that leaves `Ω` unchanged passes through the Jacobian, `J(T w₀) ∘ T = J w₀`. Swapping the
two inputs and permuting the coordinates of one of them are the instances used below. -/
theorem jacobian_comp_of_rootMap_comp {α β : Fin n → ℝ}
    (T : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ))
    (hT : ∀ w : (Fin n → ℝ) × (Fin n → ℝ), rootMap (T w).1 (T w).2 = rootMap w.1 w.2)
    (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β))
    (h' : SimpleRooted (rootPoly (T (α, β)).1 ⊞[n] rootPoly (T (α, β)).2))
    (w : (Fin n → ℝ) × (Fin n → ℝ)) :
    jacobian (T (α, β)).1 (T (α, β)).2 (T w) = jacobian α β w := by
  have hc := (hasFDerivAt_rootMap h').comp (α, β) (T.hasFDerivAt (x := (α, β)))
  have heq : (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ rootMap w.1 w.2) ∘ ⇑T =
      fun w ↦ rootMap w.1 w.2 := funext hT
  rw [heq] at hc
  rw [(hasFDerivAt_rootMap h).unique hc]
  rfl

/-- Permuting the coordinates of an input, as a continuous linear map on the velocity space. -/
noncomputable def compPerm (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (σ i)

@[simp]
theorem compPerm_apply (σ : Equiv.Perm (Fin n)) (u : Fin n → ℝ) : compPerm σ u = u ∘ σ := rfl

/-- Swapping the inputs swaps the arguments of `J`. -/
theorem jacobian_swap {α β : Fin n → ℝ} (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β))
    (u v : Fin n → ℝ) : jacobian α β (u, v) = jacobian β α (v, u) :=
  (jacobian_comp_of_rootMap_comp
    (ContinuousLinearEquiv.prodComm ℝ (Fin n → ℝ) (Fin n → ℝ)).toContinuousLinearMap
    (fun w ↦ rootMap_comm w.2 w.1) h
    (show SimpleRooted (rootPoly β ⊞[n] rootPoly α) by rwa [conv_comm]) (u, v)).symm

/-- Permuting the coordinates of the left input permutes the left argument of `J`. -/
theorem jacobian_comp_perm_left {α β : Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) (u v : Fin n → ℝ) :
    jacobian (α ∘ σ) β (u ∘ σ, v) = jacobian α β (u, v) :=
  jacobian_comp_of_rootMap_comp ((compPerm σ).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ)))
    (fun w ↦ rootMap_comp_perm_left w.1 w.2 σ) h
    (show SimpleRooted (rootPoly (α ∘ σ) ⊞[n] rootPoly β) by rwa [rootPoly_comp_perm]) (u, v)

/-- Permuting the coordinates of the right input permutes the right argument of `J`. -/
theorem jacobian_comp_perm_right {α β : Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    (h : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) (u v : Fin n → ℝ) :
    jacobian α (β ∘ σ) (u, v ∘ σ) = jacobian α β (u, v) :=
  jacobian_comp_of_rootMap_comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap (compPerm σ))
    (fun w ↦ rootMap_comp_perm_right w.1 w.2 σ) h
    (show SimpleRooted (rootPoly α ⊞[n] rootPoly (β ∘ σ)) by rwa [rootPoly_comp_perm]) (u, v)

end FiniteFree
