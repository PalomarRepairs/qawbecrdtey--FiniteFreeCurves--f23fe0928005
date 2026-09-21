module

public import FiniteFreeCurves.Polynomial.RealRooted
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Root vectors and the polynomial `P_α`

For a root vector `α : Fin n → ℝ` the paper's equation (22) defines
`P_α(x) = ∏ᵢ (x - αᵢ)`; here it is `FiniteFree.rootPoly α` (book, §2.2.1). The inverse
operation, reading off the increasingly ordered roots of a real-rooted polynomial as a vector,
is `FiniteFree.sortedRoots n p` (book, §2.2.2).

`rootPoly` is defined over an arbitrary commutative ring `R`, not just `ℝ`, and its purely
algebraic properties (monic, degree, roots, evaluation, permutation invariance, behaviour under
`Polynomial.map`) are stated at that generality: the Walsh subproject applies the same
polynomial to complex root vectors, and `map_rootPoly` is how a real `P_α` is transported to
`ℂ`. Only `sortedRoots` and the statements about `RealRooted` are specific to `ℝ`.

Root vectors are plain functions `Fin n → ℝ`, not elements of `EuclideanSpace`; the paper's
norms are written as explicit sums of squares wherever they occur.
-/

open Polynomial

namespace FiniteFree

variable {n : ℕ}

/-! ### The polynomial `P_α` -/

section CommRing

variable {R : Type*} [CommRing R]

/-- `P_α = ∏ᵢ (X - αᵢ)`, the monic polynomial with root vector `α` (paper eq. (22)). -/
noncomputable def rootPoly (α : Fin n → R) : R[X] := ∏ i, (X - C (α i))

/-- `P_α` is monic. -/
theorem rootPoly_monic (α : Fin n → R) : (rootPoly α).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)

/-- `P_α` has degree `n`. -/
theorem natDegree_rootPoly [Nontrivial R] (α : Fin n → R) : (rootPoly α).natDegree = n := by
  simp [rootPoly, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)]

/-- `P_α` as a product over the multiset of coordinates of `α`. -/
theorem rootPoly_eq_multiset_prod (α : Fin n → R) :
    rootPoly α = ((Finset.univ.val.map α).map (X - C ·)).prod := by
  rw [rootPoly, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

/-- The roots of `P_α` are the coordinates of `α`, with multiplicity. -/
theorem roots_rootPoly [IsDomain R] (α : Fin n → R) :
    (rootPoly α).roots = Finset.univ.val.map α := by
  rw [rootPoly_eq_multiset_prod, roots_multiset_prod_X_sub_C]

open Finset in
/-- The multiplicity of `a` as a root of `P_α` is the number of coordinates of `α` equal to
`a`. This is how the *blocks* of a collision are counted in the incidence argument of
`Curve/Collision.lean`. -/
theorem rootMultiplicity_rootPoly [IsDomain R] [DecidableEq R] (α : Fin n → R) (a : R) :
    (rootPoly α).rootMultiplicity a = #{i | α i = a} := by
  rw [← count_roots, roots_rootPoly, Multiset.count_map]
  simp only [eq_comm]
  rfl

/-- Evaluating `P_α`. -/
theorem eval_rootPoly (α : Fin n → R) (x : R) : (rootPoly α).eval x = ∏ i, (x - α i) := by
  simp [rootPoly, eval_prod]

/-- `P_α` does not depend on the order of the coordinates of `α`. -/
theorem rootPoly_comp_perm (α : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    rootPoly (α ∘ σ) = rootPoly α :=
  Equiv.prod_comp σ fun i ↦ X - C (α i)

/-- `P_α` under a ring homomorphism: `map f P_α = P_{f ∘ α}`. -/
theorem map_rootPoly {S : Type*} [CommRing S] (f : R →+* S) (α : Fin n → R) :
    (rootPoly α).map f = rootPoly (fun i ↦ f (α i)) := by
  simp [rootPoly, Polynomial.map_prod]

/-- `∂ P_β = ∑ⱼ ∏_{i ≠ j} (X - βᵢ)`: the derivative of `P_β` is the sum of its cofactors. -/
theorem derivative_rootPoly (β : Fin n → R) :
    derivative (rootPoly β) = ∑ j, ∏ i ∈ Finset.univ.erase j, (X - C (β i)) := by
  simp [rootPoly, derivative_prod_finset]

/-- `∂ P_α` at the root `αᵢ`: only the cofactor of `i` survives, giving `∏_{j ≠ i} (αᵢ - αⱼ)`.
No hypothesis on `α`: with a repeated coordinate the product is `0`, as it should be. -/
theorem eval_derivative_rootPoly (α : Fin n → R) (i : Fin n) :
    (derivative (rootPoly α)).eval (α i) = ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  rw [derivative_rootPoly, eval_finsetSum, Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro j _ hji
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji.symm, Finset.mem_univ _⟩) (by simp)
  · simp

/-- `P_α = (X - α₀) · P_{α'}`, with `α'` the tail of `α`. -/
theorem rootPoly_succ (α : Fin (n + 1) → R) :
    rootPoly α = (X - C (α 0)) * rootPoly (fun i ↦ α i.succ) :=
  Fin.prod_univ_succ _

/-- The top coefficient of `P_α` is `1`. -/
theorem coeff_rootPoly_self [Nontrivial R] (α : Fin n → R) : (rootPoly α).coeff n = 1 := by
  have h := (rootPoly_monic α).coeff_natDegree
  rwa [natDegree_rootPoly] at h

/-- Vieta: the coefficient of `Xⁿ` in `P_α` for `α ∈ Rⁿ⁺¹` is `-∑ᵢ αᵢ`. -/
theorem coeff_rootPoly_succ (α : Fin (n + 1) → R) :
    (rootPoly α).coeff n = -∑ i, α i := by
  simpa [rootPoly] using
    prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (n + 1))) α (by simp)

/-- Vieta: twice the coefficient of `Xⁿ` in `P_α` for `α ∈ Rⁿ⁺²` is `(∑ᵢ αᵢ)² - ∑ᵢ αᵢ²`. -/
theorem two_mul_coeff_rootPoly (α : Fin (n + 2) → R) :
    2 * (rootPoly α).coeff n = (∑ i, α i) ^ 2 - ∑ i, α i ^ 2 := by
  induction n with
  | zero =>
    rw [rootPoly, Fin.prod_univ_two, mul_coeff_zero, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero]
    ring
  | succ n ih =>
    rw [rootPoly_succ, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_rootPoly_succ,
      mul_sub, ih, Fin.sum_univ_succ α, Fin.sum_univ_succ (fun i ↦ α i ^ 2)]
    ring

end CommRing

/-- `P_α` is real-rooted. -/
theorem realRooted_rootPoly (α : Fin n → ℝ) : RealRooted (rootPoly α) := by
  refine splits_iff_card_roots.2 ?_
  simp [roots_rootPoly, natDegree_rootPoly]

/-- `P_α` has pairwise distinct roots iff the coordinates of `α` are pairwise distinct. This
is the form in which a *collision* is recognised: `¬ (rootPoly ρ).roots.Nodup` says that two
coordinates of `ρ` agree. -/
theorem nodup_roots_rootPoly_iff (α : Fin n → ℝ) :
    (rootPoly α).roots.Nodup ↔ Function.Injective α := by
  rw [roots_rootPoly, Fin.univ_val_map, Multiset.coe_nodup, List.nodup_ofFn]

/-- `P_α` is simple-rooted iff the coordinates of `α` are pairwise distinct. -/
theorem simpleRooted_rootPoly_iff (α : Fin n → ℝ) :
    SimpleRooted (rootPoly α) ↔ Function.Injective α :=
  ⟨((nodup_roots_rootPoly_iff α).1 ·.nodup),
    (⟨realRooted_rootPoly α, (nodup_roots_rootPoly_iff α).2 ·⟩)⟩

/-! ### Sorted roots -/

/-- The increasingly ordered roots of `p`, as a vector of length `n`: the `i`-th entry of the
sorted list of roots, with default `0` if there are fewer than `n` roots. -/
noncomputable def sortedRoots (n : ℕ) (p : ℝ[X]) : Fin n → ℝ :=
  ((p.roots.sort (· ≤ ·)).getD · 0)

/-- The sorted root vector is monotone as long as `p` has at least `n` roots. -/
theorem sortedRoots_monotone {p : ℝ[X]} (hn : n ≤ p.roots.card) :
    Monotone (sortedRoots n p) := by
  intro i j hij
  simp_rw [sortedRoots]
  have := Multiset.length_sort (s := p.roots) (· ≤ ·)
  rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ (by lia)]
  exact (Multiset.pairwise_sort p.roots _).sortedLE.getElem_le_getElem_of_le hij

/-- If `p` has exactly `n` roots, the sorted root vector lists them: as a multiset, its
coordinates are `p.roots`. -/
theorem univ_val_map_sortedRoots {p : ℝ[X]} (hn : p.roots.card = n) :
    Finset.univ.val.map (sortedRoots n p) = p.roots := by
  rw [Fin.univ_val_map, ← Multiset.sort_eq p.roots (· ≤ ·)]
  congr 1
  refine List.ext_getElem (by simp [hn]) fun _ _ h ↦ ?_
  simp [sortedRoots, List.getElem?_eq_getElem h]

/-- A real-rooted polynomial of degree `n` is its leading coefficient times `P_α` for its
sorted root vector `α`. -/
theorem leadingCoeff_smul_rootPoly_sortedRoots {p : ℝ[X]} (hn : p.natDegree = n)
    (hr : RealRooted p) : p.leadingCoeff • rootPoly (sortedRoots n p) = p := by
  have hc : p.roots.card = n := hr.natDegree_eq_card_roots.symm.trans hn
  rw [smul_eq_C_mul, rootPoly_eq_multiset_prod, univ_val_map_sortedRoots hc]
  exact hr.eq_prod_roots.symm

/-- A monic real-rooted polynomial of degree `n` is `P_α` for its sorted root vector `α`. -/
theorem rootPoly_sortedRoots {p : ℝ[X]} (hm : p.Monic) (hn : p.natDegree = n)
    (hr : RealRooted p) : rootPoly (sortedRoots n p) = p := by
  simpa [hm.leadingCoeff] using leadingCoeff_smul_rootPoly_sortedRoots hn hr

/-- A monotone vector whose coordinates are exactly the roots of `p`, with multiplicity, is
the sorted root vector of `p`. -/
theorem sortedRoots_eq_of_monotone {p : ℝ[X]} {v : Fin n → ℝ} (hv : Monotone v)
    (h : Finset.univ.val.map v = p.roots) : sortedRoots n p = v := by
  funext i
  have hl : p.roots.sort (· ≤ ·) = List.ofFn v := by
    apply List.Perm.eq_of_sortedLE (Multiset.pairwise_sort _ _).sortedLE hv.sortedLE_ofFn
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← h, Fin.univ_val_map]
  simp [sortedRoots, hl]

/-- Sorting the roots of `P_α` for monotone `α` gives back `α`. -/
theorem sortedRoots_rootPoly {α : Fin n → ℝ} (hα : Monotone α) :
    sortedRoots n (rootPoly α) = α :=
  sortedRoots_eq_of_monotone hα (roots_rootPoly α).symm

/-- Sorting the roots of `P_ρ` sorts the coordinates of `ρ`. Unlike `sortedRoots_rootPoly`
this needs no hypothesis on `ρ`, which is what makes it the right tool for reading a statistic
(the variance, say) off the sorted output of a convolution. -/
theorem sortedRoots_rootPoly_comp_sort (ρ : Fin n → ℝ) :
    sortedRoots n (rootPoly ρ) = ρ ∘ Tuple.sort ρ :=
  sortedRoots_eq_of_monotone (Tuple.monotone_sort ρ)
    (by rw [← roots_rootPoly (ρ ∘ Tuple.sort ρ), rootPoly_comp_perm, roots_rootPoly])

/-- Two root vectors with the same root polynomial differ by a permutation of the
coordinates: `sortedRoots` lists both, in increasing order, by
`sortedRoots_rootPoly_comp_sort`. This is what carries a statistic proved for the *sorted*
root vector of a polynomial — the mean, the variance, the entropy of the roots of `H_{n,τ}`,
say — to every vector with that root polynomial, through the `_comp_perm` invariance lemmas. -/
theorem exists_comp_perm_of_rootPoly_eq {ρ σ : Fin n → ℝ} (h : rootPoly ρ = rootPoly σ) :
    ∃ π : Equiv.Perm (Fin n), ρ = σ ∘ π := by
  have hs : ρ ∘ Tuple.sort ρ = σ ∘ Tuple.sort σ := by
    rw [← sortedRoots_rootPoly_comp_sort, ← sortedRoots_rootPoly_comp_sort, h]
  refine ⟨(Tuple.sort ρ).symm.trans (Tuple.sort σ), funext fun i ↦ ?_⟩
  simpa using congrFun hs ((Tuple.sort ρ).symm i)

/-- The sorted root vector of a real-rooted polynomial of degree `n` is strictly increasing iff
the roots are pairwise distinct. -/
theorem strictMono_sortedRoots_iff {p : ℝ[X]} (hn : p.natDegree = n) (hr : RealRooted p) :
    StrictMono (sortedRoots n p) ↔ p.roots.Nodup := by
  have hc : p.roots.card = n := hr.natDegree_eq_card_roots.symm.trans hn
  rw [← univ_val_map_sortedRoots hc, Fin.univ_val_map, Multiset.coe_nodup, List.nodup_ofFn]
  exact ⟨StrictMono.injective, ((sortedRoots_monotone hc.ge).strictMono_of_injective ·)⟩

end FiniteFree
