module

public import Walsh.Laguerre
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Polarization and the Grace–Walsh–Szegő theorem for half-planes

The symmetric multi-affine *polarization* of a polynomial `g` of degree `≤ n` is the function
`z ↦ ∑ₖ g.coeff k · eₖ(z) / C(n,k)` of `z ∈ ℂⁿ`, where `eₖ` is the `k`-th elementary symmetric
polynomial; it is the unique symmetric multi-affine function whose restriction to the diagonal
`z = (ζ, …, ζ)` is `g(ζ)`. Since `eₖ(z) = (-1)ᵏ · coeff (n-k)` of `P_z = ∏ᵢ (X - zᵢ)`, the
polarization is a linear functional of the polynomial `P_z`, and this file works with that
functional directly, as the *pairing*

  `pair n g P = ∑ₖ g.coeff k · (-1)ᵏ · P.coeff (n - k) / C(n,k)`,

so that no elementary symmetric polynomials appear. The two structural facts are

* `pair_X_sub_C_pow`: on the diagonal, `pair n g ((X - C ζ) ^ n) = g.eval ζ`;
* `pair_X_sub_C_mul`: splitting off one variable, `pair (n+1) g ((X - C w) * P)` equals
  `pair n (polar (n+1) w g) P / (n + 1)`, where `polar` is the polar derivative of
  `Walsh/Laguerre.lean`.

The second identity is the inductive step of the classical proof: together with Laguerre's
theorem it gives `pair_ne_zero` (a half-plane-stable `g` has nowhere-vanishing polarization on
`Hⁿ`), and from that the Grace–Walsh–Szegő coincidence theorem for open half-planes
(`exists_pair_eq_eval`): for `z ∈ Hⁿ` there is `ζ ∈ H` with `pair n g P_z = g.eval ζ`. This is
the form of the theorem the coincidence theorem for `⊞[n]` needs (`Walsh/Coincidence.lean`).
-/

open Polynomial Finset
open scoped BigOperators

namespace Walsh

/-- The polarization pairing `⟨g, P⟩ₙ = ∑ₖ g.coeff k · (-1)ᵏ · P.coeff (n-k) / C(n,k)`. For
`P = ∏ᵢ (X - C (z i))` it is the symmetric multi-affine polarization of `g` at `z`. -/
noncomputable def pair (n : ℕ) (g P : ℂ[X]) : ℂ :=
  ∑ k ∈ range (n + 1), g.coeff k * (-1) ^ k * P.coeff (n - k) / (n.choose k : ℂ)

/-- Diagonal restriction: `⟨g, (X - ζ)ⁿ⟩ₙ = g(ζ)` for `g` of degree `≤ n`. -/
theorem pair_X_sub_C_pow {n : ℕ} {g : ℂ[X]} (hg : g.natDegree ≤ n) (ζ : ℂ) :
    pair n g ((X - C ζ) ^ n) = g.eval ζ := by
  rw [pair, eval_eq_sum_range' (n := n + 1) (by lia)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, Nat.sub_sub_self (by lia),
    Nat.choose_symm (by lia)]
  have h1 : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by lia)).ne'
  have h2 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  rw [neg_pow, mul_div_assoc, mul_div_cancel_right₀ _ h1]
  linear_combination (g.coeff k * ζ ^ k) * h2

/-- The pairing is linear in `g`: subtracting a constant. -/
theorem pair_sub_C {n : ℕ} (g P : ℂ[X]) (c : ℂ) :
    pair n (g - C c) P = pair n g P - c * P.coeff n := by
  simp only [pair, coeff_sub, coeff_C, sub_mul, sub_div, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- Splitting off one variable: `⟨g, (X - w) P⟩ₙ₊₁ = ⟨polar (n+1) w g, P⟩ₙ / (n + 1)` for `P`
of degree `≤ n`. This is the inductive step of the Grace–Walsh–Szegő theorem. -/
theorem pair_X_sub_C_mul {n : ℕ} (g : ℂ[X]) {P : ℂ[X]} (hP : P.natDegree ≤ n) (w : ℂ) :
    pair (n + 1) g ((X - C w) * P) = pair n (polar (n + 1) w g) P / (n + 1) := by
  have hPtop : P.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
  -- the three families of terms: `B` from `X · P`, `F` and `E` from `-w · P`
  set B : ℕ → ℂ := fun k ↦ g.coeff k * (-1) ^ k * P.coeff (n - k) / ((n + 1).choose k : ℂ)
    with hB
  set F : ℕ → ℂ := fun k ↦ w * g.coeff k * (-1) ^ k * P.coeff (n - k + 1) / ((n + 1).choose k : ℂ)
    with hF
  set E : ℕ → ℂ := fun k ↦
    w * g.coeff (k + 1) * (-1) ^ k * P.coeff (n - k) / ((n + 1).choose (k + 1) : ℂ) with hE
  have hA : ∀ k ∈ range (n + 1), g.coeff k * (-1) ^ k * ((X - C w) * P).coeff (n + 1 - k) /
      ((n + 1).choose k : ℂ) = B k - F k := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [hB, hF]
    rw [show n + 1 - k = (n - k) + 1 by lia, coeff_X_sub_C_mul]
    ring
  have hlast : g.coeff (n + 1) * (-1) ^ (n + 1) * ((X - C w) * P).coeff (n + 1 - (n + 1)) /
      ((n + 1).choose (n + 1) : ℂ) = E n := by
    simp only [hE]
    rw [Nat.sub_self, Nat.sub_self, mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero,
      Nat.choose_self, pow_succ]
    push_cast
    ring
  calc pair (n + 1) g ((X - C w) * P)
      = ∑ k ∈ range (n + 1), (B k - F k) + E n := by
        rw [pair, Finset.sum_range_succ, hlast, Finset.sum_congr rfl hA]
    _ = ∑ k ∈ range (n + 1), B k - (∑ k ∈ range n, F (k + 1) + F 0) + E n := by
        rw [Finset.sum_sub_distrib, Finset.sum_range_succ' F n]
    _ = ∑ k ∈ range (n + 1), B k + ∑ k ∈ range (n + 1), E k := by
        have hF0 : F 0 = 0 := by simp [hF, hPtop]
        rw [Finset.sum_range_succ E n, hF0, (range n).sum_congr rfl, Finset.sum_neg_distrib]
        · ring
        intro k hk
        rw [Finset.mem_range] at hk
        simp only [hF, hE]
        rw [show n - (k + 1) + 1 = n - k by lia, pow_succ]
        ring
    _ = ∑ k ∈ range (n + 1), (B k + E k) := Finset.sum_add_distrib.symm
    _ = pair n (polar (n + 1) w g) P / (n + 1) := by
        rw [pair, Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        simp only [hB, hE, coeff_polar]
        have hne3 : ((n : ℂ) + 1 - k) ≠ 0 := by
          rw [show ((n : ℂ) + 1 - k) = ((n + 1 - k : ℕ) : ℂ) by
            push_cast [Nat.cast_sub (by lia : k ≤ n + 1)]; ring]
          exact Nat.cast_ne_zero.mpr (by lia)
        have hc1 : ((n + 1).choose k : ℂ) = (n.choose k : ℂ) * (n + 1) / (n + 1 - k) := by
          rw [eq_div_iff hne3]
          have := Nat.choose_mul_succ_eq n k
          rw [show ((n : ℂ) + 1 - k) = ((n + 1 - k : ℕ) : ℂ) by
            push_cast [Nat.cast_sub (by lia : k ≤ n + 1)]; ring]
          exact_mod_cast this.symm
        have hc2 : ((n + 1).choose (k + 1) : ℂ) = (n + 1) * (n.choose k : ℂ) / (k + 1) := by
          rw [eq_div_iff (by exact_mod_cast k.succ_ne_zero)]
          have := (Nat.choose_succ_right_eq (n + 1) k).trans (Nat.choose_mul_succ_eq n k).symm
          rw [mul_comm ((n : ℂ) + 1)]
          exact_mod_cast this
        rw [hc1, hc2]
        push_cast
        field_simp

/-! ### The Grace–Walsh–Szegő theorem for half-planes -/

/-- The polarization of a half-plane-stable polynomial does not vanish on the half-plane:
if `g` has degree `≤ n`, is nonzero and has no root in `H = {z | c < im (u z)}`, and
`z₁, …, zₙ ∈ H`, then `⟨g, ∏ᵢ (X - zᵢ)⟩ₙ ≠ 0`. Induction on `n`, splitting off the last
variable with `pair_X_sub_C_mul` and applying Laguerre's theorem to the polar derivative. -/
theorem pair_ne_zero {u : ℂ} {c : ℝ} :
    ∀ (n : ℕ) (g : ℂ[X]), HalfPlaneStable u c g → g.natDegree ≤ n →
      ∀ z : Fin n → ℂ, (∀ i, c < (u * z i).im) → pair n g (∏ i, (X - C (z i))) ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro g hg hdeg z _
    simpa [pair] using Nat.le_zero.mp hdeg ▸ mt leadingCoeff_eq_zero.mp hg.ne_zero
  | succ n ih =>
    intro g hg hdeg z hz
    rw [Fin.prod_univ_castSucc, mul_comm,
      pair_X_sub_C_mul g (P := ∏ i : Fin n, (X - C (z (Fin.castSucc i)))) ?_ (z (Fin.last n))]
    · refine div_ne_zero (ih _ (hg.polar (by lia) hdeg (hz _)) ?_ _ fun _ ↦ hz _) ?_
      · simpa using natDegree_polar_le hdeg (z (Fin.last n))
      · exact_mod_cast n.succ_ne_zero
    · exact (natDegree_prod_le _ _).trans (by simp)

/-- The Grace–Walsh–Szegő theorem for open half-planes: if `g` has degree `≤ n` and
`z₁, …, zₙ` lie in the open half-plane `H = {z | c < im (u z)}` (with `u ≠ 0`, so that `H` is
nonempty), then the polarization of `g` at `z` is a value of `g` on `H`:
`⟨g, ∏ᵢ (X - zᵢ)⟩ₙ = g(ζ)` for some `ζ ∈ H`. -/
theorem exists_pair_eq_eval {u : ℂ} (hu : u ≠ 0) {c : ℝ} {n : ℕ} {g : ℂ[X]}
    (hg : g.natDegree ≤ n) {z : Fin n → ℂ} (hz : ∀ i, c < (u * z i).im) :
    ∃ ζ : ℂ, c < (u * ζ).im ∧ pair n g (∏ i, (X - C (z i))) = g.eval ζ := by
  set c₀ := pair n g (∏ i, (X - C (z i))) with hc₀
  have hmonic : (∏ i, (X - C (z i))).Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
  have hdeg : (∏ i, (X - C (z i))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _]
    simp
  have hpair : pair n (g - C c₀) (∏ i, (X - C (z i))) = 0 := by
    have h1 := hmonic.coeff_natDegree
    rw [hdeg] at h1
    rw [pair_sub_C, h1, mul_one, sub_self]
  by_cases h0 : g - C c₀ = 0
  · -- `g` is the constant `c₀`; any point of `H` will do
    refine ⟨(c + 1) * Complex.I / u, ?_, ?_⟩
    · simp [mul_div_cancel₀ _ hu]
    · rw [sub_eq_zero.mp h0, eval_C]
  · -- otherwise `g - c₀` must have a root in `H`, by `pair_ne_zero`
    by_contra hcon
    refine pair_ne_zero n (g - C c₀) ⟨h0, fun ζ hζ hev ↦ hcon ⟨ζ, hζ, ?_⟩⟩ ?_ z hz hpair
    · rw [eval_sub, eval_C, sub_eq_zero] at hev
      exact hev.symm
    · exact (natDegree_sub_le _ _).trans (max_le hg (by simp))

end Walsh
