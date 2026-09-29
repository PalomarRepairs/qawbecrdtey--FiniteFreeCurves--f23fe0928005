module

public import ToMathlib.NumberTheory.FunctionField.Incidence
public import ToMathlib.RingTheory.Derivation.Basic

@[expose] public section

/-!
# The rigidity at the good point of the count

Destined for a new file `Mathlib/NumberTheory/FunctionField/Rigidity.lean`, above
`Mathlib/NumberTheory/FunctionField/Incidence.lean` and `Mathlib/RingTheory/Derivation/Basic.lean`.
Being a new file it costs no import of an existing one.

The count of the divisibility of `Pic⁰` is dominant at its **good point**: `A = nB₀ + R₀` with
`B₀`, `R₀` disjoint sums of `g` distinct places, `ℓ(B₀) = ℓ(R₀) = 1`, a section `f₀` of `A` with
`D₀ = nB₀ + div f₀` effective and away from `B₀` and `R₀`, and the chart `D₊(t)` of a section `t`
of `A` vanishing at none of these places. A first-order deformation of `(b₀, r₀)` with `d₀` fixed,
along which `1 + εη` keeps vanishing on `nB + R` and `f₀ + εη'` on `R + D₀`, moves no point and
moves neither section: that is what this file proves, in the form the σ-lemma
(`Algebra.TensorProduct.one_tmul_add_eps_tmul_mem_prod_pow_pointIdeal_iff`) delivers it, with the
deformation given by a derivation `δ` of the chart ring.

* `FunctionField.le_ord_and_iff_of_le_ord`: **the local lemma**. At a `k`-point `x` of the chart
  with uniformizer `π`, for `y` of order `e ≥ 1` and `z ∈ F` with `z y + δ y` vanishing to order
  `e` at `x`, the
  function `z` has at most a simple pole at `x`, and it is regular there exactly when the tangent
  vector `x ∘ δ` vanishes on `π`: writing `y ≡ a π ^ e` modulo `𝔪 ^ (e + 1)` with `x a ≠ 0`,
  `δ y ≡ e a π ^ (e - 1) δ π` modulo `𝔪 ^ e` (`Derivation.mem_pow_of_mem_pow_succ`,
  `Ideal.pow_le_span_singleton_pow_sup_pow_succ`).
* `FunctionField.forall_apply_eq_zero_of_apply_eq_zero`: a tangent vector vanishing on a
  uniformizer vanishes.
* `FunctionField.rigidity`: **the rigidity**. From the two vanishing conditions, `η'` vanishes on
  `D₀` (the tangent vectors at `d₀` are zero), so `η' / f₀ ∈ L(R₀) = k` and the tangent vectors at
  `r₀` vanish; then `η` has at most simple poles at `b₀` and none at `r₀`, so `η ∈ L(B₀) = k` and
  the tangent vectors at `b₀` vanish — because at `b₀` the pole order `n` of the section comes
  out as the factor `n` of `ord (δ (1/t))`, and `n ≠ 0` in characteristic zero.
-/

open FunctionField

namespace FunctionField

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]
  [CharZero k] [IsAlgClosed k] {A : Divisor k F} (hA : 0 < Divisor.deg A) (s : F)

/-! ### Orders at the place of a `k`-point of the chart -/

/-- The order at the place of a `k`-point `x` of a function of the chart is at least `n` exactly
when the function lies in `(ker x) ^ n`. -/
theorem mem_ker_pow_iff_le_ord (x : regularAway k A s →ₐ[k] k) {b : regularAway k A s} (hb : b ≠ 0)
    (n : ℕ) : b ∈ RingHom.ker x ^ n ↔ (n : ℤ) ≤ (pointPlace hA s x).ord (b : F) :=
  have := isDedekindDomain_regularAway hA s
  have := isFractionRing_regularAway hA s
  Place.mem_asIdeal_pow_iff (kerHeightOneSpectrum hA s x) hb n

/-- A function of the chart is regular at the place of a `k`-point. -/
theorem zero_le_ord_pointPlace (x : regularAway k A s →ₐ[k] k) (b : regularAway k A s) :
    0 ≤ (pointPlace hA s x).ord (b : F) :=
  (Place.ord_nonneg_iff _).2 ((regularAway_le_toSubalgebra_iff s).2 (pointPlace_ord_add hA s x) b.2)

/-- Membership in the maximal ideal of a `k`-point, in terms of the order at its place. -/
theorem mem_ker_iff_one_le_ord (x : regularAway k A s →ₐ[k] k) {b : regularAway k A s}
    (hb : b ≠ 0) : b ∈ RingHom.ker x ↔ 1 ≤ (pointPlace hA s x).ord (b : F) := by
  have := mem_ker_pow_iff_le_ord hA s x hb 1
  rwa [pow_one, Nat.cast_one] at this

include hA in
/-- A uniformizer at a `k`-point: an element of `ker x ∖ (ker x) ^ 2`. -/
theorem exists_mem_ker_notMem_ker_sq (x : regularAway k A s →ₐ[k] k) :
    ∃ π ∈ RingHom.ker x, π ∉ RingHom.ker x ^ 2 := by
  have := isDedekindDomain_regularAway hA s
  obtain ⟨π, hπ, hπ2⟩ := (RingHom.ker x).exists_mem_pow_notMem_pow_succ (ker_ne_bot hA s x)
    (RingHom.ker_ne_top x) 1
  exact ⟨π, by simpa using hπ, hπ2⟩

omit [CharZero k] [IsAlgClosed k] in
/-- The order of `η / t` at a place where the section `t` of `A` has its extremal order. -/
theorem ord_div_eq {t : F} (ht0 : t ≠ 0) {p : Place k F} (hp : p.ord t + A p = 0) {η : F}
    (hη : η ≠ 0) : p.ord (η / t) = p.ord η + A p := by
  rw [div_eq_mul_inv, p.ord_mul hη (inv_ne_zero ht0), p.ord_inv]; lia

/-! ### The local lemma -/

/-- **The local lemma of the rigidity computation.** Let `x` be a `k`-point of the chart with
uniformizer `π`, `δ` a derivation of the chart ring, `y` a function with `ord_x y = e ≥ 1`, and
`z ∈ F` with `z y + δ y` vanishing to order `e` at `x` (or zero). Then `z` has at most a simple
pole at `x`, and it is regular there exactly when the tangent vector `x ∘ δ` vanishes on `π`.
Indeed `δ y ≡ e a π ^ (e - 1) δ π`
modulo `𝔪 ^ e`, where `y ≡ a π ^ e` modulo `𝔪 ^ (e + 1)` with `a` a unit at `x`, so `δ y` has
order exactly `e - 1` when `x (δ π) ≠ 0` (here `e ≠ 0` in `k`) and order at least `e` otherwise. -/
theorem le_ord_and_iff_of_le_ord (x : regularAway k A s →ₐ[k] k) {π : regularAway k A s}
    (hπ : π ∈ RingHom.ker x) (hπ2 : π ∉ RingHom.ker x ^ 2)
    (δ : Derivation k (regularAway k A s) (regularAway k A s))
    {y : regularAway k A s} {e : ℕ} (he : 1 ≤ e) (hy : (pointPlace hA s x).ord (y : F) = e)
    {z : F} (hz : z * y + δ y ∈ (pointPlace hA s x).poleSpace (-e)) :
    -1 ≤ (pointPlace hA s x).ord z ∧ (0 ≤ (pointPlace hA s x).ord z ↔ x (δ π) = 0) := by
  have := isDedekindDomain_regularAway hA s
  have := isFractionRing_regularAway hA s
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  set p := pointPlace hA s x with hp
  set 𝔪 := RingHom.ker x with h𝔪def
  have hy0 : y ≠ 0 := fun h ↦ by rw [h] at hy; simp at hy; lia
  have hπ0 : π ≠ 0 := fun h ↦ hπ2 (h ▸ zero_mem _)
  -- `y = a π ^ e + m` with `m ∈ 𝔪 ^ (e + 1)` and `x a ≠ 0`
  have : 𝔪.IsPrime := RingHom.ker_isPrime x
  have h𝔪 : Ideal.span {π} ⊔ 𝔪 ^ 2 = 𝔪 :=
    Ideal.span_singleton_sup_sq_eq_of_notMem (ker_ne_bot hA s x) hπ hπ2
  have hye : y ∈ 𝔪 ^ e := (mem_ker_pow_iff_le_ord hA s x hy0 e).2 hy.ge
  obtain ⟨u, hu, m, hm, hsum⟩ := Submodule.mem_sup.1
    (Ideal.pow_le_span_singleton_pow_sup_pow_succ h𝔪 e hye)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  have hxa : x a ≠ 0 := by
    intro hxa
    have : y ∈ 𝔪 ^ (e + 1) := by
      rw [← hsum]
      refine add_mem ?_ hm
      rw [pow_succ']
      exact Ideal.mul_mem_mul hxa (Ideal.pow_mem_pow hπ e)
    have := (mem_ker_pow_iff_le_ord hA s x hy0 (e + 1)).1 this
    push_cast at this
    lia
  -- `δ y = W + r` with `W = e a π ^ (e - 1) δ π` and `r ∈ 𝔪 ^ e`
  set W : regularAway k A s := (e : regularAway k A s) * a * π ^ (e - 1) * δ π with hW
  have hr : δ y - W ∈ 𝔪 ^ e := by
    have hδy : δ y = π ^ e * δ a + W + δ m := by
      rw [← hsum, Derivation.map_add, Derivation.leibniz, Derivation.leibniz_pow, hW, smul_eq_mul,
        smul_eq_mul, nsmul_eq_mul]
      ring
    have : δ y - W = π ^ e * δ a + δ m := by rw [hδy]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπ e))
      (δ.mem_pow_of_mem_pow_succ hm)
  -- the orders of the pieces
  have hπ1 : p.ord π = 1 := by
    have h1 := (mem_ker_iff_one_le_ord hA s x hπ0).1 hπ
    have h2 := (mem_ker_pow_iff_le_ord hA s x hπ0 2).not.1 hπ2
    push_cast at h2
    lia
  have ha0 : p.ord a = 0 := by
    have ha : a ≠ 0 := fun h ↦ hxa (by rw [h, map_zero])
    have h1 := (mem_ker_iff_one_le_ord hA s x ha).not.1 fun h ↦ hxa (RingHom.mem_ker.1 h)
    have h2 := zero_le_ord_pointPlace hA s x a
    lia
  have hcast : ((e : regularAway k A s) : F) = (e : F) :=
    map_natCast (algebraMap (regularAway k A s) F) e
  have he0 : (e : F) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  have hWF : (W : F) = (e : F) * a * (π : F) ^ (e - 1) * (δ π : F) := by
    rw [hW, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow, hcast]
  -- `z y + W` has order at least `e`
  have hmem : ∀ b : regularAway k A s, b ∈ 𝔪 ^ e → (b : F) ∈ p.poleSpace (-e) := fun b hb ↦ by
    rw [Place.mem_poleSpace_iff, neg_neg]
    rcases eq_or_ne b 0 with rfl | hb0
    · exact Or.inl rfl
    · exact Or.inr ((mem_ker_pow_iff_le_ord hA s x hb0 e).1 hb)
  have hzW : z * y + W ∈ p.poleSpace (-e) := by
    have h2 := hmem _ hr
    have : z * y + (W : F) = (z * y + δ y) - ((δ y - W : regularAway k A s) : F) := by
      push_cast; ring
    rw [this]
    exact sub_mem hz h2
  by_cases hδπ : x (δ π) = 0
  · -- `W ∈ 𝔪 ^ e`, so `z y` has order at least `e` and `z` is regular
    have hWe : W ∈ 𝔪 ^ e := by
      have : δ π ∈ 𝔪 := hδπ
      rw [hW, show e = (e - 1) + 1 by lia, pow_succ, Nat.add_sub_cancel]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hπ _)) this
    have hzy : z * y ∈ p.poleSpace (-e) := by
      have := sub_mem hzW (hmem W hWe)
      rwa [add_sub_cancel_right] at this
    rw [Place.mem_poleSpace_iff, neg_neg] at hzy
    rcases hzy with hzy | hzy
    · have : z = 0 := (mul_eq_zero.1 hzy).resolve_right (Subtype.val_injective.ne hy0)
      simp [this, hδπ]
    · have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzy; lia
      rw [p.ord_mul hz0 (Subtype.val_injective.ne hy0), hy] at hzy
      exact ⟨by lia, iff_of_true (by lia) hδπ⟩
  · -- `ord W = e - 1` exactly, so `z` has a simple pole
    have hδπ0 : δ π ≠ 0 := fun h ↦ hδπ (by rw [h, map_zero])
    have hδπ1 : p.ord (δ π) = 0 := by
      have h1 := (mem_ker_iff_one_le_ord hA s x hδπ0).not.1 fun h ↦ hδπ (RingHom.mem_ker.1 h)
      have h2 := zero_le_ord_pointPlace hA s x (δ π)
      lia
    have ha : (a : F) ≠ 0 := fun h ↦ hxa (by rw [(Subtype.ext h : a = 0), map_zero])
    have hW0 : (W : F) ≠ 0 := by
      rw [hWF]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero he0 ha)
        (pow_ne_zero _ (Subtype.val_injective.ne hπ0))) (Subtype.val_injective.ne hδπ0)
    have hWord : p.ord W = e - 1 := by
      rw [hWF, p.ord_mul (mul_ne_zero (mul_ne_zero he0 ha)
        (pow_ne_zero _ (Subtype.val_injective.ne hπ0))) (Subtype.val_injective.ne hδπ0),
        p.ord_mul (mul_ne_zero he0 ha) (pow_ne_zero _ (Subtype.val_injective.ne hπ0)),
        p.ord_mul he0 ha, p.ord_pow, hπ1, ha0, hδπ1, ← map_natCast (algebraMap k F) e,
        Place.ord_algebraMap]
      push_cast [Nat.cast_sub he]
      ring
    have hz0 : z ≠ 0 := fun h ↦ by
      rw [h, zero_mul, zero_add, Place.mem_poleSpace_iff, neg_neg, hWord] at hzW
      rcases hzW with h | h
      · exact hW0 h
      · lia
    have hzy0 : z * y ≠ 0 := mul_ne_zero hz0 (Subtype.val_injective.ne hy0)
    have hzy : p.ord (z * y) = p.ord z + e := by
      rw [p.ord_mul hz0 (Subtype.val_injective.ne hy0), hy]
    -- `ord (z y) = e - 1`
    have key : p.ord (z * y) = e - 1 := by
      rcases eq_or_ne (z * y + W) 0 with h0 | h0
      · have : z * y = -(W : F) := eq_neg_of_add_eq_zero_left h0
        rw [this, Place.ord_neg, hWord]
      · rw [Place.mem_poleSpace_iff, neg_neg] at hzW
        rcases hzW with h | h
        · exact (h0 h).elim
        rcases lt_trichotomy (p.ord (z * y)) (p.ord W) with hlt | heq | hgt
        · rw [p.ord_add_eq_of_lt hzy0 hW0 hlt] at h; lia
        · rw [heq, hWord]
        · rw [add_comm, p.ord_add_eq_of_lt hW0 hzy0 hgt, hWord] at h; lia
    rw [hzy] at key
    exact ⟨by lia, iff_of_false (by lia) hδπ⟩

include hA in
/-- A tangent vector at a `k`-point vanishing on a uniformizer vanishes: `𝔪 = (π) + 𝔪 ^ 2` and a
derivation maps `𝔪 ^ 2` into `𝔪`. -/
theorem forall_apply_eq_zero_of_apply_eq_zero (x : regularAway k A s →ₐ[k] k)
    {π : regularAway k A s} (hπ : π ∈ RingHom.ker x) (hπ2 : π ∉ RingHom.ker x ^ 2)
    (δ : Derivation k (regularAway k A s) (regularAway k A s)) (h : x (δ π) = 0) (a) :
    x (δ a) = 0 := by
  have := isDedekindDomain_regularAway hA s
  have : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  have h𝔪 : Ideal.span {π} ⊔ RingHom.ker x ^ 2 = RingHom.ker x :=
    Ideal.span_singleton_sup_sq_eq_of_notMem (ker_ne_bot hA s x) hπ hπ2
  have ha : a - algebraMap k _ (x a) ∈ Ideal.span {π} ⊔ RingHom.ker x ^ 2 := by
    rw [h𝔪]; exact x.sub_algebraMap_mem_ker a
  obtain ⟨u, hu, m, hm, hsum⟩ := Submodule.mem_sup.1 ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  have hδa : δ a = b * δ π + π * δ b + δ m := by
    have : a = algebraMap k _ (x a) + (b * π + m) := by rw [hsum]; ring
    rw [this, Derivation.map_add, Derivation.map_algebraMap, Derivation.map_add,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, zero_add]
  have hδm : x (δ m) = 0 := by
    have := δ.mem_pow_of_mem_pow_succ (e := 1) (by simpa using hm)
    rwa [pow_one, RingHom.mem_ker] at this
  rw [hδa, map_add, map_add, map_mul, map_mul, h, RingHom.mem_ker.1 hπ, hδm]
  ring

/-! ### The rigidity -/

omit [CharZero k] [IsAlgClosed k] in
/-- The places of `D₀ = nB₀ + div f₀` avoid `B₀`, where `f₀` has pole order exactly `n`. -/
theorem notMem_range_of_ord_eq_neg {n g : ℕ} {b₀ : Fin g → Place k F}
    (hb₀ : Function.Injective b₀) {f₀ : F} (hf₀b : ∀ i, (b₀ i).ord f₀ = -n)
    {d₀ : Fin (n * g) → Place k F} (hd₀ : sumPlaces d₀ = n • sumPlaces b₀ + divisor k f₀) (l) :
    d₀ l ∉ Set.range b₀ := by
  rintro ⟨i, hi⟩
  have := hd₀ ▸ one_le_sumPlaces_apply d₀ l
  rw [← hi, Finsupp.add_apply, Finsupp.smul_apply, sumPlaces_apply_of_injective hb₀,
    divisor_apply, hf₀b] at this
  simp at this

omit [CharZero k] [IsAlgClosed k] in
/-- The places of `D₀ = nB₀ + div f₀` avoid `R₀`, where `f₀` has order zero and `R₀` is disjoint
from `B₀`. -/
theorem notMem_range_of_ord_eq_zero {n g : ℕ} {b₀ r₀ : Fin g → Place k F}
    (hbr : ∀ i j, b₀ i ≠ r₀ j) {f₀ : F} (hf₀r : ∀ j, (r₀ j).ord f₀ = 0)
    {d₀ : Fin (n * g) → Place k F} (hd₀ : sumPlaces d₀ = n • sumPlaces b₀ + divisor k f₀) (l) :
    d₀ l ∉ Set.range r₀ := by
  rintro ⟨j, hj⟩
  have := hd₀ ▸ one_le_sumPlaces_apply d₀ l
  rw [← hj, Finsupp.add_apply, Finsupp.smul_apply, sumPlaces_apply_of_notMem
    (by rintro ⟨i, hi⟩; exact hbr i j hi), divisor_apply, hf₀r] at this
  simp at this

omit [Algebra.IsFunctionField k F] [CharZero k] [IsAlgClosed k] in
/-- The places of the good point are pairwise distinct, except for repetitions inside `d₀`. -/
theorem append_eq_append_cases {n g : ℕ} {b₀ r₀ : Fin g → Place k F}
    (hb₀ : Function.Injective b₀) (hr₀ : Function.Injective r₀) (hbr : ∀ i j, b₀ i ≠ r₀ j)
    {d₀ : Fin (n * g) → Place k F} (hdb : ∀ l, d₀ l ∉ Set.range b₀)
    (hdr : ∀ l, d₀ l ∉ Set.range r₀) {i i' : Fin (g + g + n * g)}
    (h : Fin.append (Fin.append b₀ r₀) d₀ i = Fin.append (Fin.append b₀ r₀) d₀ i') :
    i = i' ∨ ∃ l l', i = Fin.natAdd (g + g) l ∧ i' = Fin.natAdd (g + g) l' := by
  induction i using Fin.addCases with
  | left i₁ =>
    induction i' using Fin.addCases with
    | left i₁' =>
      left
      simp only [Fin.append_left] at h
      congr 1
      induction i₁ using Fin.addCases with
      | left ib =>
        induction i₁' using Fin.addCases with
        | left ib' => simp only [Fin.append_left] at h; rw [hb₀ h]
        | right jr' => simp only [Fin.append_left, Fin.append_right] at h; exact (hbr ib jr' h).elim
      | right jr =>
        induction i₁' using Fin.addCases with
        | left ib' =>
          simp only [Fin.append_left, Fin.append_right] at h; exact (hbr ib' jr h.symm).elim
        | right jr' => simp only [Fin.append_right] at h; rw [hr₀ h]
    | right l' =>
      simp only [Fin.append_left, Fin.append_right] at h
      induction i₁ using Fin.addCases with
      | left ib => simp only [Fin.append_left] at h; exact (hdb l' ⟨ib, h⟩).elim
      | right jr => simp only [Fin.append_right] at h; exact (hdr l' ⟨jr, h⟩).elim
  | right l =>
    induction i' using Fin.addCases with
    | left i₁' =>
      simp only [Fin.append_left, Fin.append_right] at h
      induction i₁' using Fin.addCases with
      | left ib => simp only [Fin.append_left] at h; exact (hdb l ⟨ib, h.symm⟩).elim
      | right jr => simp only [Fin.append_right] at h; exact (hdr l ⟨jr, h.symm⟩).elim
    | right l' => exact Or.inr ⟨l, l', rfl, rfl⟩

/-- A function of the chart lying in a product of powers of the maximal ideals of `k`-points
vanishes at every place of the chart to the order of the corresponding divisor there. -/
theorem mem_poleSpace_of_mem_prod_pow_ker {N : ℕ} (w : Fin N → (regularAway k A s →ₐ[k] k))
    (e : Fin N → ℕ) {b : regularAway k A s} (hb : b ∈ ∏ i, RingHom.ker (w i) ^ e i)
    {p : Place k F} (hp : p.ord s + A p = 0) :
    (b : F) ∈ p.poleSpace (-((∑ i, Finsupp.single (pointPlace hA s (w i)) (e i : ℤ)) p)) := by
  rw [Place.mem_poleSpace_iff, neg_neg]
  rcases eq_or_ne b 0 with rfl | hb0
  · exact Or.inl rfl
  · exact Or.inr ((mem_prod_pow_ker_iff_ord hA s w e hb0).1 hb p hp)

/-- The `k`-point of the chart at a place depends only on the place. -/
theorem pointAt_congr {p q : Place k F} (h : p = q) (hp : p.ord s + A p = 0) :
    pointAt s hp = pointAt s (h ▸ hp) := by
  subst h; rfl

include hA in
/-- **The rigidity at the good point.** Let `A = nB₀ + R₀` with `B₀`, `R₀` disjoint sums of `g`
distinct places with `ℓ(B₀) = ℓ(R₀) = 1`, `f₀` a section of `A` with exact pole order `n` on `B₀`
and no zero or pole on `R₀`, `D₀ = nB₀ + div f₀` the effective divisor of the tuple `d₀`, and `t`
a section of `A` vanishing at none of these places, with chart ring `O`. For a derivation `δ` of
`O` and sections `η`, `η'` of `A`, if `η/t + δ(1/t)` vanishes on `nB₀ + R₀` and `η'/t + δ(f₀/t)`
on `R₀ + D₀` (the two conditions the σ-lemma produces from a first-order deformation of the good
point with `d₀` fixed), and the tangent vectors of `δ` at `d₀` vanish, then the tangent vectors
of `δ` at `b₀` and `r₀` vanish and `η`, `η'/f₀` are constants. -/
theorem rigidity {n g : ℕ} (hn : n ≠ 0)
    {b₀ r₀ : Fin g → Place k F} (hb₀ : Function.Injective b₀) (hr₀ : Function.Injective r₀)
    (hbr : ∀ i j, b₀ i ≠ r₀ j) (hℓB : riemannRochDim k (sumPlaces b₀) = 1)
    (hℓR : riemannRochDim k (sumPlaces r₀) = 1)
    (hAeq : A = n • sumPlaces b₀ + sumPlaces r₀)
    {f₀ : F} (hf₀ : f₀ ≠ 0) (hf₀b : ∀ i, (b₀ i).ord f₀ = -n) (hf₀r : ∀ j, (r₀ j).ord f₀ = 0)
    {d₀ : Fin (n * g) → Place k F} (hd₀ : sumPlaces d₀ = n • sumPlaces b₀ + divisor k f₀)
    {t : F} (ht0 : t ≠ 0)
    (htb : ∀ i, (b₀ i).ord t + A (b₀ i) = 0) (htr : ∀ j, (r₀ j).ord t + A (r₀ j) = 0)
    (htd : ∀ l, (d₀ l).ord t + A (d₀ l) = 0)
    (δ : Derivation k (regularAway k A t) (regularAway k A t))
    {η η' : F} (hη : η ∈ riemannRochSpace k A) (hη' : η' ∈ riemannRochSpace k A)
    {s₁ u : regularAway k A t} (hs₁ : (s₁ : F) = 1 / t) (hu : (u : F) = f₀ / t)
    (h₁b : ∀ i, η / t + δ s₁ ∈ (b₀ i).poleSpace (-n))
    (h₁r : ∀ j, η / t + δ s₁ ∈ (r₀ j).poleSpace (-1))
    (h₂r : ∀ j, η' / t + δ u ∈ (r₀ j).poleSpace (-1))
    (h₂d : ∀ l, η' / t + δ u ∈ (d₀ l).poleSpace (-((n • sumPlaces b₀ + divisor k f₀) (d₀ l))))
    (hδd : ∀ l a, pointAt t (htd l) (δ a) = 0) :
    (∀ i a, pointAt t (htb i) (δ a) = 0) ∧ (∀ j a, pointAt t (htr j) (δ a) = 0) ∧
      (∃ c : k, η = algebraMap k F c) ∧ ∃ c : k, η' = algebraMap k F c * f₀ := by
  -- the values of the divisors at the places involved
  have hAb : ∀ i, A (b₀ i) = n := fun i ↦ by
    rw [hAeq, Finsupp.add_apply, Finsupp.smul_apply, sumPlaces_apply_of_injective hb₀,
      sumPlaces_apply_of_notMem (by rintro ⟨j, hj⟩; exact hbr i j hj.symm)]
    simp
  have hAr : ∀ j, A (r₀ j) = 1 := fun j ↦ by
    rw [hAeq, Finsupp.add_apply, Finsupp.smul_apply, sumPlaces_apply_of_injective hr₀,
      sumPlaces_apply_of_notMem (by rintro ⟨i, hi⟩; exact hbr i j hi)]
    simp
  have hD₀ : ∀ l, 1 ≤ (n • sumPlaces b₀ + divisor k f₀) (d₀ l) := fun l ↦
    hd₀ ▸ one_le_sumPlaces_apply d₀ l
  have hdb := notMem_range_of_ord_eq_neg hb₀ hf₀b hd₀
  have hdr := notMem_range_of_ord_eq_zero hbr hf₀r hd₀
  have hAd : ∀ l, A (d₀ l) = 0 := fun l ↦ by
    rw [hAeq, Finsupp.add_apply, Finsupp.smul_apply, sumPlaces_apply_of_notMem (hdb l),
      sumPlaces_apply_of_notMem (hdr l)]
    simp
  have hf₀d : ∀ l, (d₀ l).ord f₀ = (n • sumPlaces b₀ + divisor k f₀) (d₀ l) := fun l ↦ by
    rw [Finsupp.add_apply, Finsupp.smul_apply, sumPlaces_apply_of_notMem (hdb l), divisor_apply]
    simp
  -- the places of the points, and uniformizers
  have hpb : ∀ i, pointPlace hA t (pointAt t (htb i)) = b₀ i := fun i ↦ pointPlace_pointAt hA t _
  have hpr : ∀ j, pointPlace hA t (pointAt t (htr j)) = r₀ j := fun j ↦ pointPlace_pointAt hA t _
  have hpd : ∀ l, pointPlace hA t (pointAt t (htd l)) = d₀ l := fun l ↦ pointPlace_pointAt hA t _
  choose πb hπb hπb2 using fun i ↦ exists_mem_ker_notMem_ker_sq hA t (pointAt t (htb i))
  choose πr hπr hπr2 using fun j ↦ exists_mem_ker_notMem_ker_sq hA t (pointAt t (htr j))
  choose πd hπd hπd2 using fun l ↦ exists_mem_ker_notMem_ker_sq hA t (pointAt t (htd l))
  -- the orders of `1 / t` and `f₀ / t`
  have hs₁ord : ∀ p : Place k F, p.ord t + A p = 0 → p.ord (s₁ : F) = A p := fun p hp ↦ by
    rw [hs₁, one_div, Place.ord_inv]; lia
  have huord : ∀ p : Place k F, p.ord t + A p = 0 → p.ord (u : F) = p.ord f₀ + A p := fun p hp ↦
    by rw [hu]; exact ord_div_eq ht0 hp hf₀
  have hηs₁ : η * (s₁ : F) = η / t := by rw [hs₁, mul_one_div]
  have hη'u : η' / f₀ * (u : F) = η' / t := by rw [hu]; field_simp
  -- the local lemma at the four kinds of places
  have Lb : ∀ i, -1 ≤ (b₀ i).ord η ∧ (0 ≤ (b₀ i).ord η ↔ pointAt t (htb i) (δ (πb i)) = 0) :=
    fun i ↦ by
      have := le_ord_and_iff_of_le_ord hA t _ (hπb i) (hπb2 i) δ (y := s₁) (e := n)
        (Nat.one_le_iff_ne_zero.2 hn) (by rw [hpb, hs₁ord _ (htb i), hAb]) (z := η)
        (by rw [hpb, hηs₁]; exact h₁b i)
      rwa [hpb] at this
  have Lr : ∀ j, -1 ≤ (r₀ j).ord η ∧ (0 ≤ (r₀ j).ord η ↔ pointAt t (htr j) (δ (πr j)) = 0) :=
    fun j ↦ by
      have := le_ord_and_iff_of_le_ord hA t _ (hπr j) (hπr2 j) δ (y := s₁) (e := 1) le_rfl
        (by rw [hpr, hs₁ord _ (htr j), hAr]; rfl) (z := η)
        (by rw [hpr, hηs₁, Nat.cast_one]; exact h₁r j)
      rwa [hpr] at this
  have Lr' : ∀ j, -1 ≤ (r₀ j).ord (η' / f₀) ∧
      (0 ≤ (r₀ j).ord (η' / f₀) ↔ pointAt t (htr j) (δ (πr j)) = 0) := fun j ↦ by
    have := le_ord_and_iff_of_le_ord hA t _ (hπr j) (hπr2 j) δ (y := u) (e := 1) le_rfl
      (by rw [hpr, huord _ (htr j), hAr, hf₀r]; rfl) (z := η' / f₀)
      (by rw [hpr, hη'u, Nat.cast_one]; exact h₂r j)
    rwa [hpr] at this
  have Ld : ∀ l, 0 ≤ (d₀ l).ord (η' / f₀) := fun l ↦ by
    set e := ((n • sumPlaces b₀ + divisor k f₀) (d₀ l)).toNat with he
    have he' : (e : ℤ) = (n • sumPlaces b₀ + divisor k f₀) (d₀ l) :=
      Int.toNat_of_nonneg (by have := hD₀ l; lia)
    have := le_ord_and_iff_of_le_ord hA t _ (hπd l) (hπd2 l) δ (y := u) (e := e)
      (by have := hD₀ l; lia) (by rw [hpd, huord _ (htd l), hAd, hf₀d, he']; ring)
      (z := η' / f₀) (by rw [hpd, hη'u, he']; exact h₂d l)
    rw [hpd] at this
    exact this.2.2 (hδd l _)
  -- `η'` vanishes on `D₀`, so `η' / f₀ ∈ L(R₀) = k`
  have hη'D : η' ∈ riemannRochSpace k (A - (n • sumPlaces b₀ + divisor k f₀)) := by
    rcases eq_or_ne η' 0 with rfl | hη'0
    · exact zero_mem _
    rw [mem_riemannRochSpace_iff_of_ne_zero hη'0]
    intro p
    rw [Finsupp.sub_apply]
    by_cases hp : p ∈ Set.range d₀
    · obtain ⟨l, rfl⟩ := hp
      have h1 := Ld l
      rw [div_eq_mul_inv, (d₀ l).ord_mul hη'0 (inv_ne_zero hf₀), Place.ord_inv, hf₀d] at h1
      rw [hAd]
      lia
    · have h0 : (n • sumPlaces b₀ + divisor k f₀) p = 0 := by
        rw [← hd₀]; exact sumPlaces_apply_of_notMem hp
      have := (mem_riemannRochSpace_iff_of_ne_zero hη'0).1 hη' p
      rw [h0]; lia
  have hη'R : η' / f₀ ∈ riemannRochSpace k (sumPlaces r₀) := by
    have h := (mul_mem_riemannRochSpace_iff hf₀ (A - (n • sumPlaces b₀ + divisor k f₀))).1
      (by rwa [mul_div_cancel₀ _ hf₀])
    convert h using 2
    rw [hAeq]; abel
  obtain ⟨c', hc'⟩ := exists_eq_algebraMap_of_riemannRochDim_eq_one (sumPlaces_nonneg r₀) hℓR hη'R
  -- hence the tangent vectors at `R₀` vanish, and `η` has no pole there
  have hτr : ∀ j, pointAt t (htr j) (δ (πr j)) = 0 := fun j ↦
    (Lr' j).2.1 (by rw [hc', Place.ord_algebraMap])
  have hηr : ∀ j, 0 ≤ (r₀ j).ord η := fun j ↦ (Lr j).2.2 (hτr j)
  -- so `η ∈ L(B₀) = k`, and the tangent vectors at `B₀` vanish
  have hηB : η ∈ riemannRochSpace k (sumPlaces b₀) := by
    rcases eq_or_ne η 0 with rfl | hη0
    · exact zero_mem _
    rw [mem_riemannRochSpace_iff_of_ne_zero hη0]
    intro p
    by_cases hpb' : p ∈ Set.range b₀
    · obtain ⟨i, rfl⟩ := hpb'
      rw [sumPlaces_apply_of_injective hb₀]
      have := (Lb i).1; lia
    · rw [sumPlaces_apply_of_notMem hpb']
      by_cases hpr' : p ∈ Set.range r₀
      · obtain ⟨j, rfl⟩ := hpr'
        have := hηr j; lia
      · have hA0 : A p = 0 := by
          rw [hAeq, Finsupp.add_apply, Finsupp.smul_apply, sumPlaces_apply_of_notMem hpb',
            sumPlaces_apply_of_notMem hpr']
          simp
        have := (mem_riemannRochSpace_iff_of_ne_zero hη0).1 hη p
        rw [hA0] at this; lia
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_riemannRochDim_eq_one (sumPlaces_nonneg b₀) hℓB hηB
  have hτb : ∀ i, pointAt t (htb i) (δ (πb i)) = 0 := fun i ↦
    (Lb i).2.1 (by rw [hc, Place.ord_algebraMap])
  refine ⟨fun i ↦ forall_apply_eq_zero_of_apply_eq_zero hA t _ (hπb i) (hπb2 i) δ (hτb i),
    fun j ↦ forall_apply_eq_zero_of_apply_eq_zero hA t _ (hπr j) (hπr2 j) δ (hτr j),
    ⟨c, hc⟩, ⟨c', ?_⟩⟩
  rw [← hc', div_mul_cancel₀ _ hf₀]

end FunctionField
