module

public import FiniteFreeCurves.Polynomial.RealRooted
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Root vectors and the polynomial `P_α`

For a root vector `α : Fin n → ℝ` the paper's equation (22) defines
`P_α(x) = ∏ᵢ (x - αᵢ)`; here it is `FiniteFree.rootPoly α` (book, §2.2.1). The inverse
operation, reading off the increasingly ordered roots of a real-rooted polynomial as a vector,
is `FiniteFree.sortedRoots n p` (book, §2.2.2).

Root vectors are plain functions `Fin n → ℝ`, not elements of `EuclideanSpace`; the paper's
norms are written as explicit sums of squares wherever they occur.
-/

open Polynomial

namespace FiniteFree

variable {n : ℕ}

/-! ### The polynomial `P_α` -/

/-- `P_α = ∏ᵢ (X - αᵢ)`, the monic polynomial with root vector `α` (paper eq. (22)). -/
noncomputable def rootPoly (α : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (α i))

/-- `P_α` is monic. -/
theorem rootPoly_monic (α : Fin n → ℝ) : (rootPoly α).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)

/-- `P_α` has degree `n`. -/
theorem natDegree_rootPoly (α : Fin n → ℝ) : (rootPoly α).natDegree = n := by
  simp [rootPoly, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (α i)]

/-- The roots of `P_α` are the coordinates of `α`, with multiplicity. -/
theorem roots_rootPoly (α : Fin n → ℝ) :
    (rootPoly α).roots = Finset.univ.val.map α := by
  have h := roots_multiset_prod_X_sub_C (Finset.univ.val.map α)
  rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod] at h
  exact h

/-- `P_α` is real-rooted. -/
theorem realRooted_rootPoly (α : Fin n → ℝ) : RealRooted (rootPoly α) := by
  refine splits_iff_card_roots.2 ?_
  simp [roots_rootPoly, natDegree_rootPoly]

/-- `P_α` is simple-rooted iff the coordinates of `α` are pairwise distinct. -/
theorem simpleRooted_rootPoly_iff (α : Fin n → ℝ) :
    SimpleRooted (rootPoly α) ↔ Function.Injective α := by
  have key : (rootPoly α).roots.Nodup ↔ Function.Injective α := by
    rw [roots_rootPoly, Fin.univ_val_map, Multiset.coe_nodup, List.nodup_ofFn]
  exact ⟨(key.1 ·.nodup), (⟨realRooted_rootPoly α, key.2 ·⟩)⟩

/-- Evaluating `P_α`. -/
theorem eval_rootPoly (α : Fin n → ℝ) (x : ℝ) : (rootPoly α).eval x = ∏ i, (x - α i) := by
  simp [rootPoly, eval_prod]

/-- `P_α` does not depend on the order of the coordinates of `α`. -/
theorem rootPoly_comp_perm (α : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    rootPoly (α ∘ σ) = rootPoly α :=
  Equiv.prod_comp σ fun i ↦ X - C (α i)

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
  rw [List.getD_eq_getElem _ _ (by lia), List.getD_eq_getElem _ _ (by grind)]
  exact (Multiset.pairwise_sort p.roots _).sortedLE.getElem_le_getElem_of_le hij

/-- If `p` has exactly `n` roots, the sorted root vector lists them: as a multiset, its
coordinates are `p.roots`. -/
theorem univ_val_map_sortedRoots {p : ℝ[X]} (hn : p.roots.card = n) :
    Finset.univ.val.map (sortedRoots n p) = p.roots := by
  rw [Fin.univ_val_map, ← Multiset.sort_eq p.roots (· ≤ ·)]
  congr 1
  refine List.ext_getElem (by simp [hn]) fun _ _ h ↦ ?_
  simp [sortedRoots, List.getElem?_eq_getElem h]

/-- A monic real-rooted polynomial of degree `n` is `P_α` for its sorted root vector `α`. -/
theorem rootPoly_sortedRoots {p : ℝ[X]} (hm : p.Monic) (hn : p.natDegree = n)
    (hr : RealRooted p) : rootPoly (sortedRoots n p) = p := by
  have hc : p.roots.card = n := hr.natDegree_eq_card_roots.symm.trans hn
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (hc.trans hn.symm)
  rw [hm.leadingCoeff, C_1, one_mul, ← univ_val_map_sortedRoots hc, Multiset.map_map,
    ← Finset.prod_eq_multiset_prod] at h
  exact h

/-- Sorting the roots of `P_α` for monotone `α` gives back `α`. -/
theorem sortedRoots_rootPoly {α : Fin n → ℝ} (hα : Monotone α) :
    sortedRoots n (rootPoly α) = α := by
  funext i
  have hl : (rootPoly α).roots.sort (· ≤ ·) = List.ofFn α := by
    apply List.Perm.eq_of_sortedLE (Multiset.pairwise_sort _ _).sortedLE hα.sortedLE_ofFn
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, roots_rootPoly, Fin.univ_val_map]
  simp [sortedRoots, hl]

/-- The sorted root vector of a real-rooted polynomial of degree `n` is strictly increasing iff
the roots are pairwise distinct. -/
theorem strictMono_sortedRoots_iff {p : ℝ[X]} (hn : p.natDegree = n) (hr : RealRooted p) :
    StrictMono (sortedRoots n p) ↔ p.roots.Nodup := by
  have hc : p.roots.card = n := hr.natDegree_eq_card_roots.symm.trans hn
  rw [← univ_val_map_sortedRoots hc, Fin.univ_val_map, Multiset.coe_nodup, List.nodup_ofFn]
  exact ⟨StrictMono.injective, ((sortedRoots_monotone hc.ge).strictMono_of_injective ·)⟩

end FiniteFree
