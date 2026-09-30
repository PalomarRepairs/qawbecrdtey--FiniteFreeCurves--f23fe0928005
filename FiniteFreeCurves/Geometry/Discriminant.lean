module

public import FiniteFreeCurves.Tangent.Discriminant
public import ToMathlib.Algebra.Order.BigOperators.Ring.Finset
public import ToMathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Paper Corollary 7.7: the sharp gap of non-real discriminant zeros

Book, ch. 16. At a real collision fiber of the curve `C_w` the discriminant
`D_w(y, t) = Disc_x h_w` vanishes to order `∑ⱼ rⱼ (rⱼ - 1)`, where `(r₁, …, r_κ)` are the
multiplicities of the repeated roots of the fiber. Since `D_w` has total degree `n(n-1)` and
Lemma 3.3 (`Curve/Collision.lean`) allows at most one real collision, the number of *non-real*
projective zeros of `D_w` is `n(n-1) - ∑ⱼ rⱼ(rⱼ-1)`, and Corollary 7.7 says that for `n ≥ 3`
and `w` outside the split locus this is at least `2n - 2`, with equality exactly for the
multiplicity pattern `(n-1, 1)`.

What is formalized here is that *combinatorial core*, and it is stated without introducing a
new notion of composition: `Tangent/` already carries the quantity `∑ⱼ rⱼ(rⱼ-1)` as
`collisionPairs` (`Tangent/Discriminant.lean`), the number of ordered pairs `i ≠ j` of
coordinates of the output root vector with `γ i = γ j`. The four statements are

* `collisionPairs_le`: at most `n(n-1)` ordered pairs altogether;
* `collisionPairs_eq_iff_const`: all of them collide exactly when the fiber is a single
  `n`-fold root;
* `collisionPairs_le_of_not_const`: paper eq. (92) maximised — a fiber with at least two
  distinct roots has at most `(n-1)(n-2)` colliding pairs;
* `collisionPairs_eq_iff`: equality holds exactly for the pattern `(n-1, 1)`.

`two_mul_sub_two_le` records the count as the paper writes it, as arithmetic on
`collisionPairs`.

## The route

Writing `m x` for the multiplicity `#{i | γ i = x}` of a value, the pairs at the coordinate `i`
are the coordinates carrying the value `γ i`, minus `i` itself, so summing fiberwise over the
values actually attained gives

  `collisionPairs γ + n = ∑_{x ∈ image γ} (m x)²`,   `∑_{x ∈ image γ} m x = n`.

The discrete convexity that finishes it — natural weights at least `1` on a finset with at
least two elements and total `N` satisfy `∑ (m x)² ≤ (N-1)² + 1`, with equality only for the
pattern `(N-1, 1)` — is `Finset.sum_sq_le_of_one_le` and
`Finset.exists_eq_sub_one_of_sum_sq_eq` in `ToMathlib/`. The fiberwise identities used along
the way stay `private` here: each is one step from a Mathlib lemma
(`Finset.card_eq_sum_card_image`, `Finset.sum_fiberwise_of_maps_to'`,
`Finset.card_erase_of_mem`) specialised to a map out of a `Fintype`, with a single consumer, so
they earn no name of their own in `ToMathlib/`.

Every statement holds for every `n`, with `ℕ` truncated subtraction doing the right thing at
the small values: for `n ≤ 1` a configuration is constant (vacuously so for `n = 0`), both
sides of `collisionPairs_eq_iff_const` are true, and `n * (n - 1) = 0`. In particular the
paper's `3 ≤ n` is *not* a hypothesis of `collisionPairs_eq_iff` or of `two_mul_sub_two_le`:
non-constancy already forces `2 ≤ n`, and at `n = 2` both statements are true, degenerately —
the pattern `(1, 1)` is the pattern `(n-1, 1)` there, and `2n - 2 = 2 = n(n-1)`. The `n = 2`
case needs no separate argument, because `Finset.exists_eq_sub_one_of_sum_sq_eq` carries no
lower bound on the total either.

## Out of scope

That `n(n-1) - collisionPairs γ` counts the *zeros of the binary form* `Disc_x h_w` is not
formalized: this library's discriminant is the gap product `gapDisc` of the roots, not the
polynomial in the coefficients that is Mathlib's `Polynomial.discr`, and the identity between the
two is not stated (book, ch. 7); nor is there a factorization of a binary form over `ℂ`. So neither
the total degree `n(n-1)` of `D_w` nor the order of vanishing at the collision point is available as
a statement about a polynomial. The rationality half of Corollary 7.7 — that the curve `C_w` is
rational exactly in the equality case, which the paper reads off the genus formula — is out of scope
for the same reason, and because the genus of a function field (`FunctionField.genus`,
`ToMathlib/NumberTheory/FunctionField/RiemannRoch.lean`) is not connected to the curves `C_w`, which
this library carries as families of fibers.
-/

open Finset

namespace FiniteFree

variable {n : ℕ} {γ : Fin n → ℝ}

/-! ### Multiplicities -/

/-- The pairs at the coordinate `i` are the coordinates carrying the same value, minus `i`
itself. -/
private theorem card_filter_erase_eq (γ : Fin n → ℝ) (i : Fin n) :
    #{j ∈ univ.erase i | γ i = γ j} = #{j | γ j = γ i} - 1 := by
  have h : {j ∈ univ.erase i | γ i = γ j} = ({j | γ j = γ i} : Finset (Fin n)).erase i := by
    ext j
    rw [mem_filter, mem_erase, mem_erase, mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, mem_univ j, h.2.symm⟩, fun h ↦ ⟨⟨h.1, mem_univ j⟩, h.2.2.symm⟩⟩
  have hi : i ∈ ({j | γ j = γ i} : Finset (Fin n)) := mem_filter.2 ⟨mem_univ i, rfl⟩
  rw [h, card_erase_of_mem hi]

/-- Each value attained is attained at least once. -/
private theorem one_le_card_filter (γ : Fin n → ℝ) (i : Fin n) : 1 ≤ #{j | γ j = γ i} :=
  card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, rfl⟩⟩

/-- The multiplicities of the values actually attained sum to `n`. -/
private theorem sum_card_fiber (γ : Fin n → ℝ) : ∑ x ∈ image γ univ, #{i | γ i = x} = n := by
  rw [← Finset.card_eq_sum_card_image γ univ, card_univ, Fintype.card_fin]

/-- Every value attained is attained at least once, at each index of the image. -/
private theorem one_le_card_filter_of_mem_image (γ : Fin n → ℝ) :
    ∀ x ∈ image γ univ, 1 ≤ #{i | γ i = x} := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  exact one_le_card_filter γ i

/-- `collisionPairs` counted at each coordinate: the pairs at `i` are the coordinates carrying
the value `γ i`, minus `i` itself. -/
private theorem collisionPairs_eq_sum (γ : Fin n → ℝ) :
    collisionPairs γ = ∑ i : Fin n, (#{j | γ j = γ i} - 1) :=
  Finset.sum_congr rfl fun i _ ↦ card_filter_erase_eq γ i

/-- The fiberwise form of `collisionPairs`: counting the ordered pairs at each coordinate and
then grouping the coordinates by their value turns `∑ⱼ rⱼ(rⱼ-1)` into `∑ⱼ rⱼ² - n`. -/
private theorem collisionPairs_add_card (γ : Fin n → ℝ) :
    collisionPairs γ + n = ∑ x ∈ image γ univ, #{i | γ i = x} ^ 2 := by
  have hcp := collisionPairs_eq_sum γ
  have hfib := Finset.sum_fiberwise_of_maps_to'
    (fun i (_ : i ∈ (univ : Finset (Fin n))) ↦ mem_image_of_mem γ (mem_univ i))
    (fun x ↦ #{i | γ i = x})
  calc collisionPairs γ + n
      = (∑ i : Fin n, (#{j | γ j = γ i} - 1)) + ∑ _i : Fin n, 1 := by
        rw [hcp, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    _ = ∑ i : Fin n, ((#{j | γ j = γ i} - 1) + 1) := Finset.sum_add_distrib.symm
    _ = ∑ i : Fin n, #{j | γ j = γ i} :=
        Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (one_le_card_filter γ i)
    _ = ∑ x ∈ image γ univ, ∑ _i ∈ {i | γ i = x}, #{i | γ i = x} := hfib.symm
    _ = ∑ x ∈ image γ univ, #{i | γ i = x} ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_const, smul_eq_mul, ← pow_two]

/-- A configuration that is not constant attains at least two values. -/
private theorem two_le_card_image (hγ : ¬ ∃ c : ℝ, ∀ i, γ i = c) : 2 ≤ #(image γ univ) := by
  by_contra h
  obtain ⟨c, hc⟩ := Finset.card_le_one_iff_subset_singleton.1 (by lia : #(image γ univ) ≤ 1)
  exact hγ ⟨c, fun i ↦ Finset.mem_singleton.1 (hc (mem_image_of_mem γ (mem_univ i)))⟩

/-- A configuration that is not constant has at least two coordinates. This is
`Fintype.two_le_card_of_not_const` (`ToMathlib/Data/Fintype/EquivFin.lean`), which
`Contraction/` already uses, with the hypothesis in the pointwise spelling that the
multiplicity statements of this file want. -/
private theorem two_le_of_not_const (hγ : ¬ ∃ c : ℝ, ∀ i, γ i = c) : 2 ≤ n := by
  simpa using Fintype.two_le_card_of_not_const
    (v := γ) fun ⟨b, hb⟩ ↦ hγ ⟨b, fun i ↦ congrFun hb i⟩

/-! ### The bounds -/

/-- The two truncated-subtraction identities every count of this file reduces to: for `2 ≤ n`
the bound `(n-1)(n-2)` of paper eq. (92) sits `n` below `(n-1)² + 1` and `2n - 2` below the
total `n(n-1)`. Stating them once is what keeps `ℕ`-subtraction out of the four proofs. -/
private theorem bound_arith (hn : 2 ≤ n) :
    (n - 1) ^ 2 + 1 = (n - 1) * (n - 2) + n ∧
      n * (n - 1) = (n - 1) * (n - 2) + (2 * n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by lia⟩
  rw [show k + 2 - 1 = k + 1 from by lia, show k + 2 - 2 = k from by lia,
    show 2 * (k + 2) - 2 = 2 * k + 2 from by lia]
  exact ⟨by ring, by ring⟩

/-- There are at most `n(n-1)` ordered pairs of coordinates altogether. -/
theorem collisionPairs_le (γ : Fin n → ℝ) : collisionPairs γ ≤ n * (n - 1) := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := image γ univ)
    (f := fun x ↦ #{i | γ i = x}) fun _ _ ↦ Nat.zero_le _
  rw [sum_card_fiber γ, ← collisionPairs_add_card γ, pow_two] at h
  rw [Nat.mul_sub, mul_one]
  exact Nat.le_sub_of_add_le h

/-- The key inequality behind paper eq. (92): with at least two distinct values, the sum of the
squared multiplicities is at most `(n-1)² + 1`. -/
private theorem collisionPairs_add_card_le (hγ : ¬ ∃ c : ℝ, ∀ i, γ i = c) :
    collisionPairs γ + n ≤ (n - 1) ^ 2 + 1 := by
  have h := Finset.sum_sq_le_of_one_le (one_le_card_filter_of_mem_image γ)
    (two_le_card_image hγ)
  rwa [sum_card_fiber γ, ← collisionPairs_add_card γ] at h

/-- Paper eq. (92), maximised: a non-constant configuration has at most `(n-1)(n-2)` colliding
ordered pairs. -/
theorem collisionPairs_le_of_not_const (hγ : ¬ ∃ c : ℝ, ∀ i, γ i = c) :
    collisionPairs γ ≤ (n - 1) * (n - 2) := by
  have hb := collisionPairs_add_card_le hγ
  have hn := two_le_of_not_const hγ
  rw [(bound_arith hn).1] at hb
  lia

/-- All `n(n-1)` pairs collide exactly when the configuration is constant — the fiber is a
single `n`-fold root. -/
theorem collisionPairs_eq_iff_const (γ : Fin n → ℝ) :
    collisionPairs γ = n * (n - 1) ↔ ∃ c : ℝ, ∀ i, γ i = c := by
  constructor
  · intro heq
    by_contra hγ
    have hle := collisionPairs_le_of_not_const hγ
    have hn := two_le_of_not_const hγ
    rw [(bound_arith hn).2] at heq
    lia
  · rintro ⟨c, hc⟩
    have hstep : ∀ i : Fin n, #{j ∈ univ.erase i | γ i = γ j} = n - 1 := fun i ↦ by
      rw [filter_true_of_mem fun j _ ↦ by rw [hc i, hc j], card_erase_of_mem (mem_univ i),
        card_univ, Fintype.card_fin]
    rw [collisionPairs, Finset.sum_congr rfl fun i (_ : i ∈ univ) ↦ hstep i, Finset.sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul]

/-- Equality holds exactly for the composition `(n-1, 1)`: one value taken `n - 1` times.
The paper's `3 ≤ n` is not needed: at `n = 2` both sides hold, the pattern `(1, 1)` being the
pattern `(n-1, 1)` there. -/
theorem collisionPairs_eq_iff (hγ : ¬ ∃ c : ℝ, ∀ i, γ i = c) :
    collisionPairs γ = (n - 1) * (n - 2) ↔ ∃ a : ℝ, #{i | γ i = a} = n - 1 := by
  have hn2 := two_le_of_not_const hγ
  constructor
  · intro heq
    have hsq : ∑ x ∈ image γ univ, #{i | γ i = x} ^ 2
        = (∑ x ∈ image γ univ, #{i | γ i = x} - 1) ^ 2 + 1 := by
      rw [sum_card_fiber γ, ← collisionPairs_add_card γ, heq]
      exact ((bound_arith hn2).1).symm
    obtain ⟨x, -, hx⟩ := Finset.exists_eq_sub_one_of_sum_sq_eq
      (one_le_card_filter_of_mem_image γ) (two_le_card_image hγ) hsq
    exact ⟨x, by rwa [sum_card_fiber γ] at hx⟩
  · rintro ⟨a, ha⟩
    have hcompl : #({i | γ i = a} : Finset (Fin n))ᶜ = 1 := by
      rw [card_compl, Fintype.card_fin, ha]; lia
    have hcp := collisionPairs_eq_sum γ
    have hin : ∀ i ∈ ({i | γ i = a} : Finset (Fin n)), #{j | γ j = γ i} - 1 = n - 2 := by
      intro i hi
      have hγi : γ i = a := (mem_filter.1 hi).2
      have hcard : #{j | γ j = γ i} = #{j | γ j = a} := by
        congr 1
        ext j
        simp only [mem_filter, mem_univ, true_and, hγi]
      rw [hcard, ha]
      lia
    have hout : ∀ i ∈ ({i | γ i = a} : Finset (Fin n))ᶜ, #{j | γ j = γ i} - 1 = 0 := by
      intro i hi
      have hγi : γ i ≠ a := by simpa using hi
      have hsub : ({j | γ j = γ i} : Finset (Fin n)) ⊆ ({i | γ i = a} : Finset (Fin n))ᶜ := by
        intro j hj
        have hj' : γ j = γ i := (mem_filter.1 hj).2
        simp only [mem_compl, mem_filter, mem_univ, true_and, hj']
        exact hγi
      have h1 : #{j | γ j = γ i} ≤ 1 := by
        have := card_le_card hsub
        rwa [hcompl] at this
      lia
    calc collisionPairs γ
        = ∑ i : Fin n, (#{j | γ j = γ i} - 1) := hcp
      _ = (∑ i ∈ ({i | γ i = a} : Finset (Fin n)), (#{j | γ j = γ i} - 1))
            + ∑ i ∈ ({i | γ i = a} : Finset (Fin n))ᶜ, (#{j | γ j = γ i} - 1) :=
          (Finset.sum_add_sum_compl _ _).symm
      _ = (n - 1) * (n - 2) := by
          rw [Finset.sum_congr rfl hin, Finset.sum_congr rfl hout, Finset.sum_const,
            Finset.sum_const_zero, ha, smul_eq_mul, add_zero]

/-- Paper Corollary 7.7, the count: at a fiber that is not a single `n`-fold root the
discriminant has at least `2n - 2` zeros away from the collision, i.e.
`n(n-1) - ∑ⱼ rⱼ(rⱼ-1) ≥ 2n - 2`. -/
theorem two_mul_sub_two_le (hγ : ¬ ∃ c : ℝ, ∀ i, γ i = c) :
    2 * n - 2 ≤ n * (n - 1) - collisionPairs γ := by
  have hle := collisionPairs_le_of_not_const hγ
  have hn := two_le_of_not_const hγ
  have hsub : n * (n - 1) - (n - 1) * (n - 2) = 2 * n - 2 := by
    have := (bound_arith hn).2
    lia
  rw [← hsub]
  exact Nat.sub_le_sub_left hle _

end FiniteFree
