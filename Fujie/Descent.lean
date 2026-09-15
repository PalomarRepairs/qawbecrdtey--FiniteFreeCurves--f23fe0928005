module

public import Fujie.Pencil

@[expose] public section

/-!
# The two descent steps

Fix `q` real-rooted of degree `n` and `c`, and let `p` be real-rooted of degree `n` with
`(Φ, Ψ)(p) = 0`, i.e. `c` a root of `p ⊞[n] q` of multiplicity `≥ 2` (`Fujie/Pencil.lean`).
The proof of Fujie's theorem (book, chapter on Fujie's theorem, §"The descent") replaces `p`
by a real-rooted `p'` of the same degree with *more distinct roots* and still `(Φ, Ψ)(p') = 0`,
and transfers the conclusion back through `exists_atom_of_factor`. Two constructions:

* `descent_one` (case "2b" of `Fuj26`, Appendix A): `p = (X - α) P` with `α` a repeated root
  (`P(α) = 0`) and `(Φ, Ψ)(P) = 0`. Then `p' = (X - α - t) P = p - t P` works for every `t` with
  `α + t` not a root of `p`.
* `descent_two` (case "2c"): `p = (X - α)(X - β) R` with `α` repeated, `α ≠ β`, and the
  cofactors `P = (X - β) R`, `Q = (X - α) R` both "bad": `Φ(P) = Φ(Q) = 0` but
  `A := Ψ(P) ≠ 0`, `B := Ψ(Q) ≠ 0`. Then `h := B P - A Q` has `(Φ, Ψ)(h) = 0`, so
  `p' = p - t h = R · Q_t` with `Q_t = (X - α)(X - β) - t (B (X - β) - A (X - α))` has
  `(Φ, Ψ)(p') = 0` for every `t`. For `t > 0` small the discriminant of the quadratic `Q_t`,
  `(α - β)² + 2t(α - β)(A + B) + t²(B - A)²`, is positive, and all but finitely many `t` keep
  the two roots of `Q_t` away from the roots of `R`; such a `t` gives two new simple roots.
  (`Fuj26` chooses one parameter as a rational function of the other; the symmetric choice
  through the kernel of `Ψ` keeps the family linear in `t`.)
-/

open Polynomial Finset FiniteFree

namespace Fujie

variable {n : ℕ}

/-- The one-root descent: from a repeated root `α` of `p = (X - α) P` whose cofactor satisfies
`(Φ, Ψ)(P) = 0`. -/
theorem descent_one {q : ℝ[X]} (hq0 : q ≠ 0) (hqn : q.natDegree = n) {c : ℝ} {p : ℝ[X]}
    (hp : RealRooted p) (hpn : p.natDegree = n) (hp0 : p ≠ 0)
    (hK : evalConvPair n q c p = 0) {α : ℝ} {P : ℝ[X]} (hP : p = (X - C α) * P)
    (hPα : P.IsRoot α) (hgood : evalConvPair n q c P = 0)
    (IH : ∀ p' : ℝ[X], RealRooted p' → p'.natDegree = n →
      p.roots.toFinset.card < p'.roots.toFinset.card → evalConvPair n q c p' = 0 →
      ∃ a b, a + b = c ∧ n + 2 ≤ p'.rootMultiplicity a + q.rootMultiplicity b) :
    ∃ a b, a + b = c ∧ n + 2 ≤ p.rootMultiplicity a + q.rootMultiplicity b := by
  have hP0 : P ≠ 0 := fun h ↦ hp0 (by rw [hP, h, mul_zero])
  obtain ⟨t, -, ht⟩ := Set.infinite_univ.exists_notMem_finset (p.roots.toFinset.image (· - α))
  have hnot : ¬ p.IsRoot (α + t) := fun h ↦
    ht (Finset.mem_image.mpr ⟨α + t, Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr h), by ring⟩)
  have hPnot : ¬ P.IsRoot (α + t) := fun h ↦ hnot (by
    change p.eval (α + t) = 0
    rw [hP, eval_mul, h.eq_zero, mul_zero])
  set p' := (X - C (α + t)) * P with hp'
  have hp'eq : p' = p - t • P := by rw [hp', hP, C_add, smul_eq_C_mul]; ring
  have hK' : evalConvPair n q c p' = 0 := by
    rw [hp'eq, map_sub, hK, map_smul, hgood, smul_zero, sub_zero]
  have hp'r : RealRooted p' := realRooted_X_sub_C_mul hp hP _
  have hp'n : p'.natDegree = n := (natDegree_X_sub_C_mul_eq hp0 hP _).trans hpn
  have hcard : p.roots.toFinset.card < p'.roots.toFinset.card := by
    rw [hP, roots_mul (hP ▸ hp0), hp', roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hP0),
      roots_X_sub_C, roots_X_sub_C, Multiset.toFinset_add, Multiset.toFinset_add,
      Multiset.toFinset_singleton, Multiset.toFinset_singleton, ← Finset.insert_eq,
      ← Finset.insert_eq, Finset.insert_eq_of_mem (Multiset.mem_toFinset.2 ((mem_roots hP0).2 hPα)),
      Finset.card_insert_of_notMem (fun h ↦ hPnot ((mem_roots hP0).1 (Multiset.mem_toFinset.1 h)))]
    exact Nat.lt_succ_self _
  refine exists_atom_of_factor hq0 hqn hP hp' (X_sub_C_ne_zero α) hP0 (fun _ ha ↦ ?_)
    (fun _ ↦ ?_) (IH p' hp'r hp'n hcard hK')
  · rw [root_X_sub_C] at ha
    rwa [← ha]
  · rw [rootMultiplicity_X_sub_C]
    split_ifs <;> lia

/-- The two-root descent: `p = (X - α)((X - β) R)` with `α` a repeated root, `α ≠ β`, and both
cofactors `(X - β) R`, `(X - α) R` killed by `Φ` but not by `Ψ`. -/
theorem descent_two {q : ℝ[X]} (hq0 : q ≠ 0) (hqn : q.natDegree = n) {c : ℝ} {p : ℝ[X]}
    (hp : RealRooted p) (hpn : p.natDegree = n) (hp0 : p ≠ 0)
    (hK : evalConvPair n q c p = 0) {α β : ℝ} {R : ℝ[X]}
    (hpR : p = (X - C α) * ((X - C β) * R)) (hRα : R.IsRoot α) (hαβ : α ≠ β)
    (hΦP : (((X - C β) * R) ⊞[n] q).eval c = 0) (hΦQ : (((X - C α) * R) ⊞[n] q).eval c = 0)
    (hA : (((X - C β) * R).derivative ⊞[n] q).eval c ≠ 0)
    (hB : (((X - C α) * R).derivative ⊞[n] q).eval c ≠ 0)
    (IH : ∀ p' : ℝ[X], RealRooted p' → p'.natDegree = n →
      p.roots.toFinset.card < p'.roots.toFinset.card → evalConvPair n q c p' = 0 →
      ∃ a b, a + b = c ∧ n + 2 ≤ p'.rootMultiplicity a + q.rootMultiplicity b) :
    ∃ a b, a + b = c ∧ n + 2 ≤ p.rootMultiplicity a + q.rootMultiplicity b := by
  set A := (((X - C β) * R).derivative ⊞[n] q).eval c with hAdef
  set B := (((X - C α) * R).derivative ⊞[n] q).eval c with hBdef
  have hR0 : R ≠ 0 := fun h ↦ hp0 (by rw [hpR, h, mul_zero, mul_zero])
  -- the direction `h = B P - A Q` lies in the kernel of `(Φ, Ψ)`
  have hKh : evalConvPair n q c (B • ((X - C β) * R) - A • ((X - C α) * R)) = 0 := by
    rw [map_sub, map_smul, map_smul]
    have e1 : evalConvPair n q c ((X - C β) * R) = (0, A) :=
      Prod.ext (show evalConv n q c _ = 0 by rw [evalConv_apply]; exact hΦP) rfl
    have e2 : evalConvPair n q c ((X - C α) * R) = (0, B) :=
      Prod.ext (show evalConv n q c _ = 0 by rw [evalConv_apply]; exact hΦQ) rfl
    rw [e1, e2, Prod.ext_iff]
    simp [mul_comm]
  -- the choice of `t`
  set M := |2 * (α - β) * (A + B)| + (B - A) ^ 2 with hM
  have hM0 : 0 < M + 1 := by positivity
  have hε : 0 < (α - β) ^ 2 / (M + 1) := by positivity
  set bad : Finset ℝ := R.roots.toFinset.image
    fun γ ↦ (γ - α) * (γ - β) / (B * (γ - β) - A * (γ - α)) with hbad
  obtain ⟨t, ⟨ht0, htε⟩, htbad⟩ := (Set.Ioo_infinite hε).exists_notMem_finset bad
  -- the quadratic factor and its roots
  set S := α + β + t * (B - A) with hS
  set Pr := α * β + t * (B * β - A * α) with hPr
  set disc := S ^ 2 - 4 * Pr with hdisc
  have hdisc0 : 0 < disc := by
    have e : disc = (α - β) ^ 2 + t * (2 * (α - β) * (A + B)) + t ^ 2 * (B - A) ^ 2 := by
      rw [hdisc, hS, hPr]; ring
    have e2 : -|2 * (α - β) * (A + B)| ≤ 2 * (α - β) * (A + B) := neg_abs_le _
    have e3 : t * (M + 1) < (α - β) ^ 2 := (lt_div_iff₀ hM0).1 htε
    have e4 : -(t * M) ≤ t * (2 * (α - β) * (A + B)) := by
      rw [hM]; nlinarith [sq_nonneg (B - A), abs_nonneg (2 * (α - β) * (A + B))]
    have e5 : 0 ≤ t ^ 2 * (B - A) ^ 2 := by positivity
    linarith
  set s := disc.sqrt with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hdisc0
  set r₁ := (S + s) / 2 with hr₁
  set r₂ := (S - s) / 2 with hr₂
  have hr12 : r₁ ≠ r₂ := by rw [hr₁, hr₂]; intro h; linarith
  set Qt : ℝ[X] := (X - C α) * (X - C β) - t • (B • (X - C β) - A • (X - C α)) with hQt
  have hfac : (X - C r₁) * (X - C r₂) = Qt := by
    have h1 : r₁ + r₂ = S := by rw [hr₁, hr₂]; ring
    have h2 : r₁ * r₂ = Pr := by
      have : r₁ * r₂ = (S ^ 2 - s * s) / 4 := by rw [hr₁, hr₂]; ring
      rw [this, hs, Real.mul_self_sqrt hdisc0.le, hdisc]; ring
    rw [show (X - C r₁) * (X - C r₂) = X ^ 2 - (r₁ + r₂) • X + C (r₁ * r₂) by
      simp only [C_add, C_mul, smul_eq_C_mul]; ring, h1, h2, hQt, hS, hPr]
    simp only [C_add, C_mul, C_sub, smul_eq_C_mul]
    ring
  -- the roots of `Qt` avoid the roots of `R`
  have hQtR : ∀ γ, R.IsRoot γ → Qt.eval γ ≠ 0 := by
    intro γ hγ hev
    have hev' : (γ - α) * (γ - β) - t * (B * (γ - β) - A * (γ - α)) = 0 := by
      rw [hQt] at hev
      simpa using hev
    by_cases hd : B * (γ - β) - A * (γ - α) = 0
    · rw [hd, mul_zero, sub_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hev'
      obtain rfl | rfl := hev'
      · rw [sub_self, mul_zero, sub_zero, mul_eq_zero, sub_eq_zero] at hd
        exact hd.elim hB hαβ
      · rw [sub_self, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero, sub_eq_zero] at hd
        exact hd.elim hA hαβ.symm
    · apply htbad
      rw [hbad, Finset.mem_image]
      refine ⟨γ, Multiset.mem_toFinset.2 ((mem_roots hR0).2 hγ), ?_⟩
      rw [div_eq_iff hd]
      linarith
  have hr₁R : ¬ R.IsRoot r₁ := fun h ↦ hQtR r₁ h (by rw [← hfac]; simp)
  have hr₂R : ¬ R.IsRoot r₂ := fun h ↦ hQtR r₂ h (by rw [← hfac]; simp)
  -- the new polynomial
  set p' := (X - C r₁) * ((X - C r₂) * R) with hp'
  have hp'eq : p' = p - t • (B • ((X - C β) * R) - A • ((X - C α) * R)) := by
    rw [hp', hpR, ← mul_assoc, hfac, hQt]
    simp only [smul_eq_C_mul]
    ring
  have hK' : evalConvPair n q c p' = 0 := by
    rw [hp'eq, map_sub, hK, map_smul, hKh, smul_zero, sub_zero]
  have hRr : RealRooted R :=
    splits_X_sub_C_mul_iff.mp (splits_X_sub_C_mul_iff.mp (hpR ▸ hp))
  have hp'r : RealRooted p' := splits_X_sub_C_mul_iff.mpr (splits_X_sub_C_mul_iff.mpr hRr)
  have hp'n : p'.natDegree = n := by
    rw [← hpn, hp', hpR, (monic_X_sub_C _).natDegree_mul' (mul_ne_zero (X_sub_C_ne_zero _) hR0),
      (monic_X_sub_C _).natDegree_mul' (mul_ne_zero (X_sub_C_ne_zero _) hR0),
      (monic_X_sub_C _).natDegree_mul' hR0, (monic_X_sub_C _).natDegree_mul' hR0,
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have hcard : p.roots.toFinset.card < p'.roots.toFinset.card := by
    have hβR : (X - C β) * R ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) hR0
    have hr₂R' : (X - C r₂) * R ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) hR0
    rw [hpR, roots_mul (hpR ▸ hp0), roots_mul hβR, hp',
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hr₂R'), roots_mul hr₂R']
    simp only [roots_X_sub_C, Multiset.toFinset_add, Multiset.toFinset_singleton,
      ← Finset.insert_eq]
    rw [Finset.insert_eq_of_mem (s := insert β R.roots.toFinset)
        (Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 ((mem_roots hR0).2 hRα))),
      Finset.card_insert_of_notMem (a := r₁) ?_, Finset.card_insert_of_notMem (a := r₂) ?_]
    · have := R.roots.toFinset.card_insert_le β
      lia
    · exact fun h ↦ hr₂R ((mem_roots hR0).1 (Multiset.mem_toFinset.1 h))
    · intro h
      refine (Finset.mem_insert.mp h).elim hr12 fun h ↦ ?_
      exact hr₁R ((mem_roots hR0).mp (Multiset.mem_toFinset.mp h))
  refine exists_atom_of_factor hq0 hqn (R := (X - C α) * (X - C β)) (Q := (X - C r₁) * (X - C r₂))
    (by rw [hpR]; ring) (by rw [hp']; ring) (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
    hR0 (fun a ha ↦ ?_) (fun a ↦ ?_) (IH p' hp'r hp'n hcard hK')
  · suffices h : a = r₁ ∨ a = r₂ by obtain rfl | rfl := h <;> assumption
    have := ha.eq_zero
    rw [eval_mul, mul_eq_zero, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C,
      sub_eq_zero, sub_eq_zero] at this
    exact this
  · rw [rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
    split_ifs with h1 h2 <;> lia

end Fujie
