module

public import Mathlib.Combinatorics.Enumerative.Composition

@[expose] public section

/-!
# Locating an index in a composition

Destined for `Mathlib/Combinatorics/Enumerative/Composition.lean`, the home of
`Composition.index` and of `Composition.mem_range_embedding_iff` /
`Composition.mem_range_embedding_iff'`, which are what the two proofs use; the merge would cost
no new import.

Mathlib records the two bounds `c.sizeUpTo (c.index i) ≤ i < c.sizeUpTo (c.index i + 1)`
(`Composition.sizeUpTo_index_le`, `Composition.lt_sizeUpTo_index_succ`) but not that they
*characterise* `c.index i`, nor that a block contains as many indices as its size. Both are one
step from the range description of `Composition.embedding`. `Composition.val_index_eq_of` is
the first one with the block named by a natural number rather than by an element of
`Fin c.length`, which is the form a concrete computation wants. `Composition.monotone_index`
is the third: the blocks are consecutive, so a larger index lies in a later block, which is
what makes a family constant on each block and increasing across blocks *monotone*.
-/

namespace Composition

variable {n : ℕ} (c : Composition n)

/-- The block of an index is characterised by the two bounds `c.sizeUpTo j ≤ i` and
`i < c.sizeUpTo (j + 1)`: the converse of `Composition.sizeUpTo_index_le` and
`Composition.lt_sizeUpTo_index_succ` taken together. -/
theorem index_eq_of {i : Fin n} {j : Fin c.length} (h1 : c.sizeUpTo j ≤ (i : ℕ))
    (h2 : (i : ℕ) < c.sizeUpTo ((j : ℕ) + 1)) : c.index i = j :=
  (c.mem_range_embedding_iff'.1 (c.mem_range_embedding_iff.2 ⟨h1, h2⟩)).symm

/-- `Composition.index_eq_of` with the block named by a natural number: the value of
`c.index i` is `k` as soon as `k` is a block and `c.sizeUpTo k ≤ i < c.sizeUpTo (k + 1)`. -/
theorem val_index_eq_of (i : Fin n) (k : ℕ) (hk : k < c.length) (h1 : c.sizeUpTo k ≤ (i : ℕ))
    (h2 : (i : ℕ) < c.sizeUpTo (k + 1)) : (c.index i : ℕ) = k :=
  congrArg Fin.val (c.index_eq_of (j := ⟨k, hk⟩) h1 h2)

/-- The blocks of a composition are consecutive, so the block of an index is monotone in the
index. -/
theorem monotone_index : Monotone c.index := by
  intro i j hij
  by_contra h
  push Not at h
  have h1 : c.sizeUpTo ((c.index j : ℕ) + 1) ≤ c.sizeUpTo (c.index i) :=
    c.monotone_sizeUpTo (by lia)
  have h2 := c.sizeUpTo_index_le i
  have h3 : (j : ℕ) < c.sizeUpTo ((c.index j : ℕ) + 1) := by
    simpa [Fin.succ] using c.lt_sizeUpTo_index_succ j
  have h4 : (i : ℕ) ≤ (j : ℕ) := hij
  lia

open Finset in
/-- The `j`-th block of a composition of `n` contains exactly `c.blocksFun j` indices. -/
theorem card_index_eq (j : Fin c.length) : #{i : Fin n | c.index i = j} = c.blocksFun j := by
  have h : ({i | c.index i = j} : Finset (Fin n)) = univ.map (c.embedding j).toEmbedding := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    rw [eq_comm, ← c.mem_range_embedding_iff']
    exact Set.mem_range
  rw [h, card_map, card_univ, Fintype.card_fin]

end Composition
