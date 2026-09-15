module

public import FiniteFreeCurves.Convolution.Multiplicity
public import Fujie.Descent

@[expose] public section

/-!
# The base case: a double root of `p ⊞[n] q` is an atom

Fix `q` real-rooted of degree `n` and `c`. This file proves that if `c` is a root of
`p ⊞[n] q` of multiplicity `≥ 2`, then `c = a + b` for roots `a` of `p` and `b` of `q` with
multiplicities adding up to at least `n + 2` — assuming the same statement for roots of
multiplicity `≥ 3` (which `Fujie/Derivative.lean` supplies by differentiating). The argument
is an induction on the *excess multiplicity* `n - #{distinct roots of p}`
(`exists_atom_of_two_le_of_three`), following `Fuj26`, Appendix A, with the case split
(book, chapter on Fujie's theorem, §"The double-root case"):

* If `c` has multiplicity exactly two, Laguerre's inequality gives `Φ(P) = 0` for the cofactor
  `P` of every root of `p` (`evalConv_cofactor_eq_zero`).
* **All roots simple** (`false_of_forall_rootMultiplicity_le_one`, case "1" of `Fuj26`): then
  `Φ` kills `p` and all its cofactors, hence (span lemma) every polynomial of degree `≤ n`,
  in particular `(X - a)^n`; but `Φ((X - a)^n) = q(c - a) ≠ 0` for a suitable `a`.
* **A repeated root `α` with `Ψ(P) = 0`**: the one-root descent, `descent_one`.
* **All repeated roots have `Ψ ≠ 0`, and some other root `β` has `Ψ ≠ 0` too**: the
  two-root descent, `descent_two`.
* **The worst case** (`exists_atom_of_unique_bad`, case "3" of `Fuj26`): a unique repeated
  root `α`, of multiplicity `m`, and all the other roots simple with `(Φ, Ψ)` vanishing on
  their cofactors. The span lemma gives `(Φ, Ψ)((X - α)^m h) = 0` for every `h` of degree
  `≤ n - m`. With `h = (X - α)^{n-m}` this says `c` is a double root of
  `(X - α)^n ⊞[n] q = q(X - α)`, so `b = c - α` is a root of `q` of multiplicity `k ≥ 2`. If
  `m + k ≥ n + 2` we are done; `m + k = n + 1` contradicts part (i); and if `m + k ≤ n`, the
  polynomial `r = (X - α)^{n-k} (X - α - 1)^k` is of the form `(X - α)^m h`, so `Φ(r) = 0`,
  whereas part (i) says `c = α + b` is not a root of `r ⊞[n] q` at all.
-/

open Polynomial Finset FiniteFree

namespace Fujie

variable {n : ℕ}

/-- A polynomial with a root of multiplicity `≥ 2` is nonzero. -/
theorem ne_zero_of_two_le_rootMultiplicity {f : ℝ[X]} {c : ℝ} (h : 2 ≤ f.rootMultiplicity c) :
    f ≠ 0 := by
  rintro rfl
  rw [rootMultiplicity_zero] at h
  exact absurd h (by norm_num)

/-- The left input of a convolution with a repeated root is nonzero. -/
theorem left_ne_zero_of_two_le_rootMultiplicity_conv {p q : ℝ[X]} {c : ℝ}
    (h : 2 ≤ (p ⊞[n] q).rootMultiplicity c) : p ≠ 0 := by
  rintro rfl
  rw [zero_conv] at h
  exact ne_zero_of_two_le_rootMultiplicity h rfl

/-- The right input of a convolution with a repeated root is nonzero. -/
theorem right_ne_zero_of_two_le_rootMultiplicity_conv {p q : ℝ[X]} {c : ℝ}
    (h : 2 ≤ (p ⊞[n] q).rootMultiplicity c) : q ≠ 0 := by
  rintro rfl
  rw [conv_zero] at h
  exact ne_zero_of_two_le_rootMultiplicity h rfl

/-- `β` is a root of `(X - β) Q`. -/
theorem isRoot_X_sub_C_mul (Q : ℝ[X]) (β : ℝ) : ((X - C β) * Q).IsRoot β := by
  rw [IsRoot, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]

/-- The cofactor of a root of multiplicity `≥ 2` still has that root. -/
theorem isRoot_cofactor_of_two_le {p P : ℝ[X]} (hp0 : p ≠ 0) {α : ℝ} (hP : p = (X - C α) * P)
    (h : 2 ≤ p.rootMultiplicity α) : P.IsRoot α := by
  have hP0 : P ≠ 0 := fun h ↦ hp0 (by rw [hP, h, mul_zero])
  have := rootMultiplicity_mul (hP ▸ hp0) (x := α)
  rw [← hP, rootMultiplicity_X_sub_C_self] at this
  exact (rootMultiplicity_pos hP0).1 (by lia)

/-- The cofactor at `α` of `p` has every root of `p` other than `α`. -/
theorem isRoot_cofactor_of_ne {p P : ℝ[X]} {α β : ℝ} (hP : p = (X - C α) * P)
    (hβ : p.IsRoot β) (hne : β ≠ α) : P.IsRoot β := by
  have := hβ.eq_zero
  rw [hP, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at this
  exact this.resolve_left hne

/-- Case "1" of `Fuj26`: `p` with only simple roots cannot give a double root of exact
multiplicity two. -/
theorem false_of_forall_rootMultiplicity_le_one {q : ℝ[X]} (hq : RealRooted q)
    (hqn : q.natDegree = n) {p : ℝ[X]} (hp : RealRooted p) (hpn : p.natDegree = n) {c : ℝ}
    (h2 : 2 ≤ (p ⊞[n] q).rootMultiplicity c) (h3 : ¬ 3 ≤ (p ⊞[n] q).rootMultiplicity c)
    (hs : ∀ β, p.rootMultiplicity β ≤ 1) : False := by
  have hp0 : p ≠ 0 := left_ne_zero_of_two_le_rootMultiplicity_conv h2
  have hq0 : q ≠ 0 := right_ne_zero_of_two_le_rootMultiplicity_conv h2
  have hne : p ⊞[n] q ≠ 0 := ne_zero_of_two_le_rootMultiplicity h2
  obtain ⟨α, -, hα⟩ := Set.infinite_univ.exists_notMem_finset
    (p.roots.toFinset ∪ q.roots.toFinset.image fun b ↦ c - b)
  have hαp : ¬ p.IsRoot α := fun h ↦
    hα (Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mem_roots hp0).2 h)))
  have hαq : q.eval (c - α) ≠ 0 := fun h ↦ hα (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨c - α, Multiset.mem_toFinset.2 ((mem_roots hq0).2 h), by ring⟩))
  set s := p.roots.toFinset.erase α with hs_def
  have hs' : ∀ β, β ≠ α → p.rootMultiplicity β ≤ 1 := fun β _ ↦ hs β
  have hm : p.rootMultiplicity α = 0 := rootMultiplicity_eq_zero hαp
  have hcard : s.card = n := by
    rw [hs_def, Finset.erase_eq_of_notMem
      (fun h ↦ hαp ((mem_roots hp0).1 (Multiset.mem_toFinset.1 h))),
      card_roots_toFinset_eq_natDegree hp hs, hpn]
  have hrep := eq_smul_pow_mul_nodal hp α hs'
  rw [hm, pow_zero, one_mul] at hrep
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
  -- the span lemma with `g = 1`: `p = lc • nodal s` and `lc ≠ 0`, so `Φ` kills `nodal s`
  have hΦ := map_mul_eq_zero_of_natDegree_le (evalConv n q c) 1 s
    (by have h0 : (p ⊞[n] q).eval c = 0 :=
          ((one_lt_rootMultiplicity_iff_isRoot hne).1 (Nat.succ_le_iff.1 h2)).1
        rw [← evalConv_apply, hrep, map_smul, smul_eq_zero] at h0
        rw [one_mul]
        exact h0.resolve_left hlc)
    (fun γ hγ ↦ by
      have hcof := eq_X_sub_C_mul_of_mem_erase hp α hs' hγ
      rw [hm, pow_zero, one_mul] at hcof
      have h0 := evalConv_cofactor_eq_zero hq hqn hp hpn h2 h3 hcof
      rw [← evalConv_apply, map_smul, smul_eq_zero] at h0
      rw [one_mul]
      exact h0.resolve_left hlc)
    (h := (X - C α) ^ n)
    (by rw [(monic_X_sub_C α).natDegree_pow, natDegree_X_sub_C, mul_one, hcard])
  rw [one_mul, evalConv_apply, eval_pow_X_sub_C_conv α hqn.le] at hΦ
  exact hαq hΦ

/-- Case "3" of `Fuj26`: a unique repeated root `α`, every other root simple with `(Φ, Ψ)`
vanishing on its cofactor. Then `α + (c - α)` is the atom. -/
theorem exists_atom_of_unique_bad {q : ℝ[X]} (hqn : q.natDegree = n)
    {p : ℝ[X]} (hp : RealRooted p) (hpn : p.natDegree = n) {c : ℝ}
    (h2 : 2 ≤ (p ⊞[n] q).rootMultiplicity c) {α : ℝ} (hα : 2 ≤ p.rootMultiplicity α)
    (hs : ∀ β, β ≠ α → p.rootMultiplicity β ≤ 1)
    (hgood : ∀ β, β ≠ α → ∀ Q, p = (X - C β) * Q → evalConvPair n q c Q = 0) :
    ∃ a b, a + b = c ∧ n + 2 ≤ p.rootMultiplicity a + q.rootMultiplicity b := by
  have hp0 : p ≠ 0 := left_ne_zero_of_two_le_rootMultiplicity_conv h2
  have hq0 : q ≠ 0 := right_ne_zero_of_two_le_rootMultiplicity_conv h2
  have hne : p ⊞[n] q ≠ 0 := ne_zero_of_two_le_rootMultiplicity h2
  set m := p.rootMultiplicity α with hm_def
  set s := p.roots.toFinset.erase α with hs_def
  have hrep := eq_smul_pow_mul_nodal hp α hs
  have hn : n = m + s.card := hpn ▸ natDegree_eq_rootMultiplicity_add_card hp hp0 α hs
  have hK : evalConvPair n q c p = 0 :=
    (two_le_rootMultiplicity_iff_evalConvPair hpn.le hne c).1 h2
  have hdeg : ∀ j, ((X - C α) ^ j).natDegree = j := fun j ↦ by
    rw [(monic_X_sub_C α).natDegree_pow, natDegree_X_sub_C, mul_one]
  -- the span lemma: `(Φ, Ψ)` kills `(X - α)^m h` for every `h` of degree `≤ #s = n - m`
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
  have hspan : ∀ h : ℝ[X], h.natDegree ≤ s.card →
      evalConvPair n q c ((X - C α) ^ m * h) = 0 := by
    intro h hh
    refine map_mul_eq_zero_of_natDegree_le (evalConvPair n q c) ((X - C α) ^ m) s ?_ ?_ hh
    · have h0 := hK
      rw [hrep, map_smul, smul_eq_zero] at h0
      exact h0.resolve_left hlc
    · intro γ hγ
      have h0 := hgood γ (Finset.mem_erase.1 hγ).1 _ (eq_X_sub_C_mul_of_mem_erase hp α hs hγ)
      rw [map_smul, smul_eq_zero] at h0
      exact h0.resolve_left hlc
  -- (1) `c - α` is a root of `q` of multiplicity `≥ 2`
  have hk : 2 ≤ q.rootMultiplicity (c - α) := by
    have h1 := hspan ((X - C α) ^ (n - m)) (by rw [hdeg]; lia)
    rw [← pow_add, show m + (n - m) = n by lia] at h1
    have hne' : (X - C α) ^ n ⊞[n] q ≠ 0 :=
      conv_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero α)) hq0 (hdeg n) hqn
    have := (two_le_rootMultiplicity_iff_evalConvPair (hdeg n).le hne' c).2 h1
    rwa [pow_X_sub_C_conv α hqn.le, rootMultiplicity_taylor, ← sub_eq_add_neg] at this
  set k := q.rootMultiplicity (c - α) with hk_def
  rcases le_or_gt (n + 2) (m + k) with hle | hlt
  · exact ⟨α, c - α, by ring, hle⟩
  obtain hlt' | hle' := n.lt_or_ge (m + k)
  · -- (2) `m + k = n + 1`: `c` would be a simple root, by part (i)
    have := rootMultiplicity_conv_add hp0 hq0 hpn.le hqn.le (a := α) (b := c - α) (by lia)
    rw [show α + (c - α) = c by ring] at this
    lia
  · -- (3) `m + k ≤ n`: `r = (X - α)^{n-k} (X - α - 1)^k` contradicts part (i)
    set r := (X - C α) ^ (n - k) * (X - C (α + 1)) ^ k with hr_def
    have hr : r = (X - C α) ^ m * ((X - C α) ^ (n - k - m) * (X - C (α + 1)) ^ k) := by
      rw [hr_def, ← mul_assoc, ← pow_add, show m + (n - k - m) = n - k by lia]
    have hdeg2 : ∀ i j, ((X - C α) ^ i * (X - C (α + 1)) ^ j).natDegree = i + j := fun i j ↦ by
      rw [((monic_X_sub_C _).pow _).natDegree_mul ((monic_X_sub_C _).pow _),
        (monic_X_sub_C _).natDegree_pow, (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C,
        natDegree_X_sub_C, mul_one, mul_one]
    have hΦr : (r ⊞[n] q).eval c = 0 := by
      have := hspan ((X - C α) ^ (n - k - m) * (X - C (α + 1)) ^ k) (by rw [hdeg2]; lia)
      rw [← hr, evalConvPair_eq_zero_iff] at this
      exact this.left
    have hr0 : r ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _))
    have hrn : r.natDegree = n := by rw [hr_def, hdeg2]; lia
    have hrα : r.rootMultiplicity α = n - k := by
      rw [hr_def, rootMultiplicity_mul hr0, rootMultiplicity_X_sub_C_pow,
        rootMultiplicity_eq_zero, add_zero]
      rw [IsRoot, eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero _ (by linarith)
    have := rootMultiplicity_conv_add hr0 hq0 hrn.le hqn.le (a := α) (b := c - α)
      (by rw [hrα, ← hk_def, Nat.sub_add_cancel (hqn ▸ rootMultiplicity_le_natDegree hq0 (c - α))])
    rw [show α + (c - α) = c by ring, hrα, ← hk_def, show n - k + k - n = 0 by lia] at this
    exact (conv_ne_zero hr0 hq0 hrn hqn (rootMultiplicity_eq_zero_iff.1 this hΦr)).elim

/-- The base case, by induction on the excess multiplicity `n - #{distinct roots of p}`:
assuming the atom statement for roots of multiplicity `≥ 3` (hypothesis `H3`), every root of
`p ⊞[n] q` of multiplicity `≥ 2` is an atom with total multiplicity `≥ n + 2`. -/
theorem exists_atom_of_two_le_of_three {q : ℝ[X]} (hq : RealRooted q) (hqn : q.natDegree = n)
    (c : ℝ)
    (H3 : ∀ p : ℝ[X], RealRooted p → p.natDegree = n → 3 ≤ (p ⊞[n] q).rootMultiplicity c →
      ∃ a b, a + b = c ∧ n + 2 ≤ p.rootMultiplicity a + q.rootMultiplicity b) (e : ℕ) :
    ∀ p : ℝ[X], RealRooted p → p.natDegree = n → n - p.roots.toFinset.card = e →
      2 ≤ (p ⊞[n] q).rootMultiplicity c →
      ∃ a b, a + b = c ∧ n + 2 ≤ p.rootMultiplicity a + q.rootMultiplicity b := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro p hp hpn he h2
  by_cases h3 : 3 ≤ (p ⊞[n] q).rootMultiplicity c
  · exact H3 p hp hpn h3
  have hp0 : p ≠ 0 := left_ne_zero_of_two_le_rootMultiplicity_conv h2
  have hq0 : q ≠ 0 := right_ne_zero_of_two_le_rootMultiplicity_conv h2
  have hne : p ⊞[n] q ≠ 0 := ne_zero_of_two_le_rootMultiplicity h2
  have hK : evalConvPair n q c p = 0 :=
    (two_le_rootMultiplicity_iff_evalConvPair hpn.le hne c).1 h2
  -- the induction hypothesis in the form the descents use
  have IH : ∀ p' : ℝ[X], RealRooted p' → p'.natDegree = n →
      p.roots.toFinset.card < p'.roots.toFinset.card → evalConvPair n q c p' = 0 →
      ∃ a b, a + b = c ∧ n + 2 ≤ p'.rootMultiplicity a + q.rootMultiplicity b := by
    intro p' hp' hpn' hcard hK'
    have hp'0 : p' ≠ 0 := by
      rintro rfl
      simp at hcard
    have hne' := conv_ne_zero hp'0 hq0 hpn' hqn
    have hle : p'.roots.toFinset.card ≤ n :=
      le_trans (Multiset.toFinset_card_le (m := p'.roots)) (hpn' ▸ card_roots' p')
    exact ih (n - p'.roots.toFinset.card) (by lia) p' hp' hpn' rfl
      ((two_le_rootMultiplicity_iff_evalConvPair hpn'.le hne' c).2 hK')
  -- a repeated root with a good cofactor: one-root descent
  by_cases hA : ∃ α P, p = (X - C α) * P ∧ P.IsRoot α ∧ evalConvPair n q c P = 0
  · obtain ⟨α, P, hP, hPα, hgood⟩ := hA
    exact descent_one hq0 hqn hp hpn hp0 hK hP hPα hgood IH
  push Not at hA
  -- all roots simple: impossible
  by_cases hsimple : ∀ β, p.rootMultiplicity β ≤ 1
  · exact (false_of_forall_rootMultiplicity_le_one hq hqn hp hpn h2 h3 hsimple).elim
  push Not at hsimple
  obtain ⟨α, hα⟩ := hsimple
  have hαroot : p.IsRoot α := (rootMultiplicity_pos hp0).1 (by lia)
  obtain ⟨P, hP⟩ := dvd_iff_isRoot.2 hαroot
  have hPα : P.IsRoot α := isRoot_cofactor_of_two_le hp0 hP hα
  have hbadα := hA α P hP hPα
  -- a second bad root: two-root descent
  by_cases hB : ∃ β, β ≠ α ∧ ∃ Q, p = (X - C β) * Q ∧ evalConvPair n q c Q ≠ 0
  · obtain ⟨β, hβα, Q, hQ, hbadβ⟩ := hB
    have hPβ : P.IsRoot β := isRoot_cofactor_of_ne hP (hQ ▸ isRoot_X_sub_C_mul Q β) hβα
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hPβ
    have hQR : Q = (X - C α) * R :=
      mul_left_cancel₀ (X_sub_C_ne_zero β) (by rw [← hQ, hP, hR]; ring)
    have hΦP := evalConv_cofactor_eq_zero hq hqn hp hpn h2 h3 hP
    have hΦQ := evalConv_cofactor_eq_zero hq hqn hp hpn h2 h3 hQ
    have hA' : (P.derivative ⊞[n] q).eval c ≠ 0 := fun h ↦
      hbadα ((evalConvPair_eq_zero_iff _ _ _).2 ⟨hΦP, h⟩)
    have hB' : (Q.derivative ⊞[n] q).eval c ≠ 0 := fun h ↦
      hbadβ ((evalConvPair_eq_zero_iff _ _ _).2 ⟨hΦQ, h⟩)
    rw [hR] at hΦP hA'
    rw [hQR] at hΦQ hB'
    have hRα : R.IsRoot α := isRoot_cofactor_of_ne hR hPα hβα.symm
    exact descent_two hq0 hqn hp hpn hp0 hK (by rw [hP, hR]) hRα (Ne.symm hβα) hΦP hΦQ hA' hB' IH
  push Not at hB
  -- the worst case: `α` is the only repeated root and every other cofactor is good
  have hs : ∀ β, β ≠ α → p.rootMultiplicity β ≤ 1 := by
    intro β hβ
    by_contra hcon
    push Not at hcon
    have hβroot : p.IsRoot β := (rootMultiplicity_pos hp0).1 (by lia)
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hβroot
    exact hA β Q hQ (isRoot_cofactor_of_two_le hp0 hQ hcon) (hB β hβ Q hQ)
  exact exists_atom_of_unique_bad hqn hp hpn h2 hα hs hB

end Fujie
