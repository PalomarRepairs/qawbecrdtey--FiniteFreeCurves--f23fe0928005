module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ToMathlib.Algebra.Polynomial.Taylor
public import ToMathlib.RingTheory.AdicCompletion.Completeness
public import ToMathlib.RingTheory.PowerSeries.Expand
public import ToMathlib.RingTheory.PowerSeries.Inverse
public import ToMathlib.RingTheory.PowerSeries.Order
public import ToMathlib.RingTheory.PowerSeries.WeierstrassPreparation

@[expose] public section

/-!
# The Newton–Puiseux theorem

Over an algebraically closed field `K` of characteristic zero, a monic polynomial in `Y` with
coefficients in `K⟦X⟧` acquires a root in `K⟦X⟧` after the ramified substitution `X ↦ X ^ e`,
and then splits into linear factors.

Destined for a new file of Mathlib, say `Mathlib/RingTheory/PowerSeries/NewtonPuiseux.lean`;
Mathlib has neither Puiseux series nor Newton polygons. The
merge costs nothing beyond the two imports of the statement itself,
`Mathlib/RingTheory/PowerSeries/Expand.lean` for the substitution and
`Mathlib/FieldTheory/IsAlgClosed/Basic.lean`.

* `Polynomial.newtonShift f hq p`: the Newton substitution `X ↦ X ^ q`, `Y ↦ X ^ p * Y`, divided
  by `X ^ (n * p)`. It is defined over any commutative ring, and
  `Polynomial.map_expand_comp` is the identity it satisfies when the divisions are exact.
* `Polynomial.Monic.exists_isRoot_map_expand`: the theorem, in root form.
* `Polynomial.Monic.exists_map_expand_eq_prod`: the theorem, in splitting form.

The proof is an induction on the degree with three moves: a Tschirnhaus shift
(`Polynomial.coeff_taylor_natDegree_sub_one`) removing the second coefficient, the Newton
substitution at a vertex of the Newton polygon, and Hensel's factorization lemma
(`Polynomial.Monic.exists_monic_mul_of_notMem_maximalIdeal`) splitting off a factor of the
multiplicity of a root of the reduction, which the first two moves force to be smaller than the
degree.

Stating the theorem with `PowerSeries.expand` rather than with a field of Puiseux series is what
keeps it elementary: no new object is built, and no valuation and no Newton polygon appear as
objects. The ingredients are `PowerSeries.order`, `PowerSeries.divXPow` and Hensel.
-/

open scoped PowerSeries

namespace Polynomial

section CommRing

variable {K : Type*} [CommRing K]

section NewtonShift

variable (f : K⟦X⟧[X]) {q : ℕ} (hq : q ≠ 0) (p : ℕ)

/-- The Newton substitution. `newtonShift f hq p` is the polynomial obtained from `f` by
substituting `X ^ q` for `X` in the coefficients, `X ^ p * Y` for the variable `Y`, and dividing
by `X ^ (n * p)`, where `n` is the degree of `f`. The division is exact exactly when `p / q` is
at most the slope `(f.coeff j).order / (n - j)` of every side of the Newton polygon, which is
the hypothesis of `Polynomial.map_expand_comp`. -/
noncomputable def newtonShift : K⟦X⟧[X] :=
  ∑ j ∈ Finset.range (f.natDegree + 1),
    monomial j ((PowerSeries.expand q hq (f.coeff j)).divXPow ((f.natDegree - j) * p))

/-- The coefficients of the Newton substitution below the degree. -/
theorem coeff_newtonShift {j : ℕ} (hj : j ≤ f.natDegree) :
    (newtonShift f hq p).coeff j
      = (PowerSeries.expand q hq (f.coeff j)).divXPow ((f.natDegree - j) * p) := by
  simp only [newtonShift, finsetSum_coeff, coeff_monomial_apply]
  rw [Finset.sum_ite_eq' (Finset.range (f.natDegree + 1)) j,
    ite_eq_left (Finset.mem_range.2 (by lia))]

/-- The Newton substitution has no coefficients above the degree of `f`. -/
theorem coeff_newtonShift_of_lt {j : ℕ} (hj : f.natDegree < j) :
    (newtonShift f hq p).coeff j = 0 := by
  simp only [newtonShift, finsetSum_coeff, coeff_monomial_apply]
  rw [Finset.sum_ite_eq' (Finset.range (f.natDegree + 1)) j,
    ite_eq_right (by simp only [Finset.mem_range]; lia)]

/-- The Newton substitution does not raise the degree. -/
theorem natDegree_newtonShift_le : (newtonShift f hq p).natDegree ≤ f.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hi ↦ coeff_newtonShift_of_lt f hq p hi

/-- At the top degree the Newton substitution divides by `X ^ 0`, so it leaves the leading
coefficient alone. -/
theorem coeff_newtonShift_natDegree (hf : f.Monic) :
    (newtonShift f hq p).coeff f.natDegree = 1 := by
  rw [coeff_newtonShift f hq p le_rfl, Nat.sub_self, Nat.zero_mul, PowerSeries.divXPow_zero,
    hf.coeff_natDegree, map_one]

/-- The Newton substitution of a monic polynomial is monic. -/
theorem monic_newtonShift (hf : f.Monic) : (newtonShift f hq p).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (natDegree_newtonShift_le f hq p)
    (coeff_newtonShift_natDegree f hq p hf)

/-- The Newton substitution of a monic polynomial has the same degree. -/
theorem natDegree_newtonShift [Nontrivial K] (hf : f.Monic) :
    (newtonShift f hq p).natDegree = f.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_newtonShift_le f hq p)
    (by rw [coeff_newtonShift_natDegree f hq p hf]; exact one_ne_zero)

/-- What the Newton substitution computes: `f(X ^ q, X ^ p * Y) = X ^ (n * p) * newtonShift f`,
provided the divisions defining the right-hand side are exact. -/
theorem map_expand_comp
    (h : ∀ j ≤ f.natDegree,
      (((f.natDegree - j) * p : ℕ) : ℕ∞) ≤ (PowerSeries.expand q hq (f.coeff j)).order) :
    (f.map (PowerSeries.expand (R := K) q hq : K⟦X⟧ →+* K⟦X⟧)).comp (C (PowerSeries.X ^ p) * X)
      = C (PowerSeries.X ^ (f.natDegree * p)) * newtonShift f hq p := by
  rw [comp_eq_sum_left, sum_over_range' _ (by simp) (f.natDegree + 1)
    (Nat.lt_succ_of_le natDegree_map_le), newtonShift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hb := PowerSeries.X_pow_mul_divXPow (h j hjn)
  have hexp : (f.natDegree - j) * p + p * j = f.natDegree * p := by
    rw [mul_comm p j, ← Nat.add_mul, Nat.sub_add_cancel hjn]
  have key : PowerSeries.expand q hq (f.coeff j) * PowerSeries.X ^ (p * j)
      = PowerSeries.X ^ (f.natDegree * p)
        * (PowerSeries.expand q hq (f.coeff j)).divXPow ((f.natDegree - j) * p) := by
    conv_lhs => rw [← hb]
    rw [← hexp, pow_add]
    ring
  simp only [coeff_map, RingHom.coe_coe]
  rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_monomial, ← C_mul_X_pow_eq_monomial,
    ← pow_mul, key]

/-- A root of the Newton substitution is, after the substitution `X ↦ X ^ e` that produced it,
a root of the polynomial one started from. -/
theorem isRoot_map_expand_of_newtonShift
    (h : ∀ j ≤ f.natDegree,
      (((f.natDegree - j) * p : ℕ) : ℕ∞) ≤ (PowerSeries.expand q hq (f.coeff j)).order)
    {e : ℕ} (he : e ≠ 0) {w : K⟦X⟧}
    (hw : ((newtonShift f hq p).map
      (PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧)).IsRoot w) :
    (f.map (PowerSeries.expand (R := K) (e * q) (mul_ne_zero he hq) : K⟦X⟧ →+* K⟦X⟧)).IsRoot
      (PowerSeries.X ^ (e * p) * w) := by
  have hcomp := congrArg (Polynomial.map (PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧))
    (map_expand_comp f hq p h)
  rw [Polynomial.map_comp, Polynomial.map_map, Polynomial.map_mul, Polynomial.map_mul,
    map_C, map_C, map_X] at hcomp
  simp only [map_pow, RingHom.coe_coe, PowerSeries.expand_X, ← pow_mul] at hcomp
  rw [PowerSeries.expand_comp_expand] at hcomp
  have hw' : ((newtonShift f hq p).map
      (PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧)).eval w = 0 := hw
  have hev := congrArg (Polynomial.eval w) hcomp
  rw [eval_comp] at hev
  simp only [eval_mul, eval_pow, eval_C, eval_X, hw', mul_zero] at hev
  exact hev

end NewtonShift

end CommRing

section Descent

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- One step of the Newton–Puiseux descent. The polynomial has already been put in Tschirnhaus
form, that is, its second coefficient has been shifted away; `ih` is the induction hypothesis on
the degree. Choosing a vertex of the Newton polygon and substituting turns the reduction modulo
`X` into a polynomial that is not a power of a single linear factor, so Hensel's lemma splits
off a monic factor of strictly smaller positive degree. -/
private theorem exists_isRoot_map_expand_step (n : ℕ)
    (ih : ∀ m < n, ∀ g : K⟦X⟧[X], g.Monic → g.natDegree = m → 0 < m →
      ∃ (e : ℕ) (he : e ≠ 0) (y : K⟦X⟧),
        (g.map (PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧)).IsRoot y)
    (f : K⟦X⟧[X]) (hf : f.Monic) (hfn : f.natDegree = n) (hn : 0 < n)
    (h1 : f.coeff (n - 1) = 0) :
    ∃ (e : ℕ) (he : e ≠ 0) (y : K⟦X⟧),
      (f.map (PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧)).IsRoot y := by
  classical
  by_cases h0 : f.coeff 0 = 0
  · exact ⟨1, one_ne_zero, 0, by rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_map, h0, map_zero]⟩
  -- Choose a vertex of the Newton polygon: an index `j₀ < n` minimising
  -- `order (f.coeff j) / (n - j)` among those with `f.coeff j ≠ 0`.
  obtain ⟨j₀, hj₀S, hj₀min⟩ := ((Finset.range n).filter fun j ↦ f.coeff j ≠ 0).exists_min_image
    (fun j ↦ (((f.coeff j).order.toNat : ℚ)) / ((n - j : ℕ) : ℚ))
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, h0⟩⟩
  have hj₀n : j₀ < n := Finset.mem_range.1 (Finset.mem_filter.1 hj₀S).1
  have hj₀ne : f.coeff j₀ ≠ 0 := (Finset.mem_filter.1 hj₀S).2
  have hq : n - j₀ ≠ 0 := by lia
  -- The Newton substitution is exact: every side of the polygon is at least as steep.
  have hdvd : ∀ j ≤ f.natDegree,
      (((f.natDegree - j) * (f.coeff j₀).order.toNat : ℕ) : ℕ∞)
        ≤ (PowerSeries.expand (n - j₀) hq (f.coeff j)).order := by
    intro j hj
    rw [hfn] at hj
    rw [hfn, PowerSeries.order_expand]
    by_cases hj0 : f.coeff j = 0
    · have htop : (n - j₀) • (⊤ : ℕ∞) = ⊤ := by
        rw [nsmul_eq_mul, ENat.mul_top (by exact_mod_cast hq)]
      rw [hj0, PowerSeries.order_zero, htop]
      exact le_top
    rcases eq_or_lt_of_le hj with rfl | hjlt
    · simp
    have hmin := hj₀min j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjlt, hj0⟩)
    have hpos : ∀ i, i < n → (0 : ℚ) < ((n - i : ℕ) : ℚ) := by
      intro i hi
      exact_mod_cast Nat.sub_pos_of_lt hi
    rw [div_le_div_iff₀ (hpos j₀ hj₀n) (hpos j hjlt)] at hmin
    have hnat : (n - j) * (f.coeff j₀).order.toNat
        ≤ (n - j₀) * (f.coeff j).order.toNat := by
      have := hmin
      rw [← Nat.cast_mul, ← Nat.cast_mul] at this
      have := (Nat.cast_le (α := ℚ)).1 this
      lia
    calc (((n - j) * (f.coeff j₀).order.toNat : ℕ) : ℕ∞)
        ≤ (((n - j₀) * (f.coeff j).order.toNat : ℕ) : ℕ∞) := by exact_mod_cast hnat
      _ = (n - j₀) • (f.coeff j).order := by
          rw [Nat.cast_mul, nsmul_eq_mul, PowerSeries.coe_toNat_order hj0]
  -- Substitute, and reduce modulo `X`.
  set p : ℕ := (f.coeff j₀).order.toNat with hp
  set F : K⟦X⟧[X] := newtonShift f hq p with hF
  have hFm : F.Monic := monic_newtonShift f hq p hf
  have hFn : F.natDegree = n := by rw [hF, natDegree_newtonShift f hq p hf, hfn]
  have hFcoeff : ∀ j ≤ n,
      F.coeff j = (PowerSeries.expand (n - j₀) hq (f.coeff j)).divXPow ((n - j) * p) := by
    intro j hj
    rw [hF, coeff_newtonShift f hq p (by rw [hfn]; exact hj), hfn]
  set G : K[X] := F.map (PowerSeries.constantCoeff (R := K)) with hG
  have hGm : G.Monic := hFm.map _
  have hGn : G.natDegree = n := by rw [hG, hFm.natDegree_map, hFn]
  have hGne : G ≠ 0 := hGm.ne_zero
  have hGn1 : G.coeff (n - 1) = 0 := by
    rw [hG, coeff_map, hFcoeff (n - 1) (by lia), h1, map_zero, PowerSeries.zero_divXPow, map_zero]
  -- At the chosen vertex the reduction does not vanish.
  have hGj₀ : G.coeff j₀ ≠ 0 := by
    rw [hG, coeff_map, hFcoeff j₀ hj₀n.le, PowerSeries.constantCoeff_divXPow,
      PowerSeries.coeff_expand_mul, hp]
    exact PowerSeries.coeff_order hj₀ne
  -- The reduction has a root of multiplicity `m` with `0 < m < n`.
  obtain ⟨a, ha⟩ : ∃ a, G.IsRoot a :=
    IsAlgClosed.exists_root G (by rw [degree_eq_natDegree hGne, hGn]; exact_mod_cast hn.ne')
  set m : ℕ := G.rootMultiplicity a with hm
  have hm1 : 0 < m := (rootMultiplicity_pos hGne).2 ha
  have hmn : m < n := by
    rcases lt_or_ge m n with hlt | hge
    · exact hlt
    exfalso
    obtain ⟨r, hr⟩ : (X - C a) ^ n ∣ G :=
      dvd_trans (pow_dvd_pow _ hge) (pow_rootMultiplicity_dvd G a)
    have hmonic : ((X - C a) ^ n).Monic := (monic_X_sub_C a).pow n
    have hrm : r.Monic := hmonic.of_mul_monic_left (hr ▸ hGm)
    have hrdeg : r.natDegree = 0 := by
      have hd := hGn
      rw [hr, hmonic.natDegree_mul hrm, natDegree_pow, natDegree_X_sub_C, mul_one] at hd
      lia
    have hGeq : G = (X - C a) ^ n := by rw [hr, hrm.natDegree_eq_zero.1 hrdeg, mul_one]
    have ht : taylor a G = X ^ n := by
      rw [hGeq, taylor_apply, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
    have hc1 := coeff_taylor_natDegree_sub_one a G
    rw [hGn, hGm.leadingCoeff, mul_one, hGn1, zero_add, ht, coeff_X_pow,
      ite_eq_right (by lia)] at hc1
    have haz : a = 0 :=
      (mul_eq_zero.1 hc1.symm).resolve_left (Nat.cast_ne_zero.2 hn.ne')
    rw [haz, map_zero, sub_zero] at hGeq
    exact hGj₀ (by rw [hGeq, coeff_X_pow, ite_eq_right (by lia)])
  -- Shift that root to the origin and split off the Hensel factor of degree `m`.
  have hF₃m : (taylor (PowerSeries.C a) F).Monic := by
    rw [taylor_apply]; exact hFm.comp_X_add_C _
  have hred : (taylor (PowerSeries.C a) F).map (PowerSeries.constantCoeff (R := K))
      = taylor a G := by rw [map_taylor, hG, PowerSeries.constantCoeff_C]
  have hGu : (X - C a) ^ m * (G /ₘ (X - C a) ^ m) = G :=
    pow_mul_divByMonic_rootMultiplicity_eq G a
  have htg : taylor a G = taylor a (G /ₘ (X - C a) ^ m) * X ^ m := by
    conv_lhs => rw [← hGu]
    rw [taylor_mul, taylor_apply a ((X - C a) ^ m), pow_comp, sub_comp, X_comp, C_comp,
      add_sub_cancel_right, mul_comm]
  have hu0 : (taylor a (G /ₘ (X - C a) ^ m)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, taylor_eval, zero_add]
    exact eval_divByMonic_pow_rootMultiplicity_ne_zero a hGne
  have hcoe : ∀ i, PowerSeries.constantCoeff ((taylor (PowerSeries.C a) F).coeff i)
      = (taylor a G).coeff i := fun i ↦ by rw [← hred, coeff_map]
  obtain ⟨P, Q, hP, hPn, hQ, hPQ⟩ := Monic.exists_monic_mul_of_notMem_maximalIdeal hF₃m
    (m := m)
    (fun i hi ↦ by
      rw [PowerSeries.mem_maximalIdeal_iff, hcoe, htg, coeff_mul_X_pow', ite_eq_right (by lia)])
    (by
      rw [PowerSeries.mem_maximalIdeal_iff, hcoe, htg, coeff_mul_X_pow', ite_eq_left le_rfl,
        Nat.sub_self]
      exact hu0)
  -- Recurse on the factor and transport the root back.
  obtain ⟨e, he, y, hy⟩ := ih m hmn P hP hPn hm1
  have hy' : (P.map (PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧)).eval y = 0 := hy
  have hyF : ((taylor (PowerSeries.C a) F).map
      (PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧)).IsRoot y := by
    rw [IsRoot, hPQ, Polynomial.map_mul, eval_mul, hy', zero_mul]
  have hwF := isRoot_map_of_taylor _ hyF
  rw [hF] at hwF
  exact ⟨e * (n - j₀), mul_ne_zero he hq, _, isRoot_map_expand_of_newtonShift f hq p hdvd he hwF⟩

/-- The Newton–Puiseux descent, by strong induction on the degree: a Tschirnhaus shift removes
the second coefficient, and `Polynomial.exists_isRoot_map_expand_step` does the rest. -/
private theorem exists_isRoot_map_expand_aux (n : ℕ) : ∀ f : K⟦X⟧[X], f.Monic →
    f.natDegree = n → 0 < n → ∃ (e : ℕ) (he : e ≠ 0) (y : K⟦X⟧),
      (f.map (PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧)).IsRoot y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hfn hn
    have hnK : ((n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    set c : K⟦X⟧ := -(PowerSeries.C ((n : K)⁻¹) * f.coeff (n - 1)) with hc
    have hgm : (taylor c f).Monic := by rw [taylor_apply]; exact hf.comp_X_add_C c
    have hgn : (taylor c f).natDegree = n := by rw [natDegree_taylor, hfn]
    have hgc : (taylor c f).coeff (n - 1) = 0 := by
      have h1 := coeff_taylor_natDegree_sub_one c f
      rw [hfn, hf.leadingCoeff, mul_one] at h1
      have hinv : ((n : ℕ) : K⟦X⟧) * PowerSeries.C ((n : K)⁻¹) = 1 := by
        rw [← map_natCast (PowerSeries.C (R := K)) n, ← map_mul, mul_inv_cancel₀ hnK, map_one]
      rw [h1, hc, mul_neg, ← mul_assoc, hinv, one_mul, add_neg_cancel]
    obtain ⟨e, he, y, hy⟩ := exists_isRoot_map_expand_step n ih (taylor c f) hgm hgn hn hgc
    exact ⟨e, he, _, isRoot_map_of_taylor _ hy⟩

/-- **The Newton–Puiseux theorem**, root form: over an algebraically closed field of
characteristic zero, a monic polynomial of positive degree with coefficients in `K⟦X⟧` has a root
in `K⟦X⟧` after the ramified substitution `X ↦ X ^ e`, for some `e ≠ 0`. Equivalently, it has a
root which is a Puiseux series. -/
theorem Monic.exists_isRoot_map_expand {f : K⟦X⟧[X]} (hf : f.Monic) (hd : 0 < f.natDegree) :
    ∃ (e : ℕ) (he : e ≠ 0) (y : K⟦X⟧),
      (f.map (PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧)).IsRoot y :=
  exists_isRoot_map_expand_aux f.natDegree f hf rfl hd

/-- **The Newton–Puiseux theorem**, splitting form: over an algebraically closed field of
characteristic zero, a monic polynomial with coefficients in `K⟦X⟧` splits into linear factors
over `K⟦X⟧` after the ramified substitution `X ↦ X ^ e`, for some `e ≠ 0`. -/
theorem Monic.exists_map_expand_eq_prod {n : ℕ} {f : K⟦X⟧[X]} (hf : f.Monic)
    (hfn : f.natDegree = n) :
    ∃ (e : ℕ) (he : e ≠ 0) (y : Fin n → K⟦X⟧),
      f.map (PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧) = ∏ i, (X - C (y i)) := by
  induction n generalizing f with
  | zero =>
    refine ⟨1, one_ne_zero, ![], ?_⟩
    rw [hf.natDegree_eq_zero.1 hfn, Polynomial.map_one, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    obtain ⟨e₁, he₁, y₀, hy₀⟩ := hf.exists_isRoot_map_expand (by rw [hfn]; exact n.succ_pos)
    have hfm : (f.map (PowerSeries.expand (R := K) e₁ he₁ : K⟦X⟧ →+* K⟦X⟧)).Monic := hf.map _
    obtain ⟨g, hg⟩ : (X - C y₀) ∣ f.map (PowerSeries.expand (R := K) e₁ he₁ : K⟦X⟧ →+* K⟦X⟧) :=
      dvd_iff_isRoot.2 hy₀
    have hgm : g.Monic := (monic_X_sub_C y₀).of_mul_monic_left (hg ▸ hfm)
    have hgn : g.natDegree = n := by
      have hd : (f.map
          (PowerSeries.expand (R := K) e₁ he₁ : K⟦X⟧ →+* K⟦X⟧)).natDegree = n + 1 := by
        rw [hf.natDegree_map, hfn]
      rw [hg, (monic_X_sub_C y₀).natDegree_mul hgm, natDegree_X_sub_C] at hd
      lia
    obtain ⟨e₂, he₂, y, hy⟩ := ih hgm hgn
    refine ⟨e₂ * e₁, mul_ne_zero he₂ he₁,
      Fin.cons ((PowerSeries.expand (R := K) e₂ he₂ : K⟦X⟧ →+* K⟦X⟧) y₀) y, ?_⟩
    rw [← PowerSeries.expand_comp_expand he₂ he₁, ← Polynomial.map_map, hg, Polynomial.map_mul,
      Polynomial.map_sub, map_X, map_C, hy, Fin.prod_univ_succ, Fin.cons_zero]
    simp

end Descent

end Polynomial
