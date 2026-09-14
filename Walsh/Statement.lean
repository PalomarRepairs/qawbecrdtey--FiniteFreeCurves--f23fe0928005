module

public import Walsh.Coincidence
public import FiniteFreeCurves.Polynomial.RootVector
public import FiniteFreeCurves.Convolution.Def
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Walsh's theorem: `⊞[n]` preserves real-rootedness

The single statement of the Walsh subproject (book, chapter on Walsh's theorem, §"The
interface"): if `p` and `q` are real-rooted of degree `n`, then so is `p ⊞[n] q`. It is stated
once, here, in the namespace `FiniteFree` and in the main library's vocabulary; the consumers in
`FiniteFreeCurves/` refer to this declaration and to nothing else in `Walsh/`.

The proof is Walsh's own (1922), through the coincidence theorem of `Walsh/Coincidence.lean`.
Over `ℂ`, a root `x` of `P_α ⊞[n] P_β` with `α, β` real satisfies, for every `ε > 0`, the two
conclusions of the coincidence theorem for the half-planes `{im z > -ε}` and `{im z < ε}`:
`x = ζ + βⱼ` with `im ζ > -ε`, and `x = ζ' + βⱼ'` with `im ζ' < ε`. Hence `im x = 0`, every
complex root of `P_α ⊞[n] P_β` is real, and the polynomial splits over `ℝ`
(`Polynomial.Splits.of_splits_map_of_injective`). The general statement reduces to root
vectors by writing `p = C a · P_α` and `q = C b · P_β` and using bilinearity.

No hypothesis `Monic` is needed (the book's planned statement carried one): only the degrees
enter, because scaling a polynomial by a nonzero constant changes neither its roots nor the
convolution up to the same constant.
-/

open Polynomial FiniteFree

namespace Walsh

/-- Walsh's theorem for root vectors: `P_α ⊞[n] P_β` is real-rooted for all `α, β ∈ ℝⁿ`. The
main library restates this under its own name in `Convolution/RealRooted.lean`; this is the
subproject's internal form. -/
theorem realRooted_rootPoly_conv {n : ℕ} (α β : Fin n → ℝ) :
    RealRooted (rootPoly α ⊞[n] rootPoly β) := by
  refine Splits.of_splits_map_of_injective (i := Complex.ofRealHom) Complex.ofReal_injective
    (IsAlgClosed.splits _) fun x hx ↦ ?_
  rw [map_conv, map_rootPoly, map_rootPoly] at hx
  set α' : Fin n → ℂ := fun i ↦ Complex.ofRealHom (α i) with hα'
  set β' : Fin n → ℂ := fun i ↦ Complex.ofRealHom (β i) with hβ'
  have hne : rootPoly α' ⊞[n] rootPoly β' ≠ 0 :=
    (conv_monic (rootPoly_monic α') (rootPoly_monic β') (natDegree_rootPoly α')
      (natDegree_rootPoly β')).ne_zero
  have hx' : (rootPoly α' ⊞[n] rootPoly β').eval x = 0 := (mem_roots hne).1 hx
  -- for a real direction `u`, the roots lie in every half-plane `{im (u z) > -ε}`
  have hstep : ∀ u : ℂ, u ≠ 0 → (∀ i, (u * α' i).im = 0) → (∀ j, (u * β' j).im = 0) →
      0 ≤ (u * x).im := by
    intro u hu hαu hβu
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨ζ, hζ, hev⟩ := Walsh.exists_eval_sub_eq_zero hu (c := -ε)
      (fun i ↦ by rw [hαu]; linarith) (natDegree_rootPoly β').le hx'
    rw [eval_rootPoly, Finset.prod_eq_zero_iff] at hev
    obtain ⟨j, _, hj⟩ := hev
    have hxζ : x = ζ + β' j := by linear_combination hj
    rw [hxζ, mul_add, Complex.add_im, hβu]
    linarith
  have h1 := hstep 1 one_ne_zero (fun i ↦ by simp [hα']) (fun j ↦ by simp [hβ'])
  have h2 := hstep (-1) (by simp) (fun i ↦ by simp [hα']) (fun j ↦ by simp [hβ'])
  simp only [one_mul, neg_mul, Complex.neg_im] at h1 h2
  exact ⟨x.re, Complex.ext (by simp) (by simp; linarith)⟩

end Walsh

namespace FiniteFree

/-- Walsh's theorem: finite free convolution preserves real-rootedness.
Stated once, here; every consumer refers to this declaration. -/
theorem RealRooted.conv {n : ℕ} {p q : ℝ[X]} (hp : RealRooted p) (hq : RealRooted q)
    (hpn : p.natDegree = n) (hqn : q.natDegree = n) : RealRooted (p ⊞[n] q) := by
  rw [← C_leadingCoeff_mul_rootPoly_sortedRoots hpn hp,
    ← C_leadingCoeff_mul_rootPoly_sortedRoots hqn hq, C_mul_conv, conv_C_mul, ← mul_assoc,
    ← C_mul]
  exact (Splits.C _).mul (Walsh.realRooted_rootPoly_conv _ _)

end FiniteFree
