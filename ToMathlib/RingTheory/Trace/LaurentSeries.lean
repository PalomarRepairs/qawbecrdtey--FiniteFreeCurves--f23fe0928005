module

public import ToMathlib.RingTheory.LaurentSeries
public import ToMathlib.RingTheory.LaurentSeries.Positivity
public import ToMathlib.RingTheory.Trace.Basic

@[expose] public section

/-!
# The trace form over `ℝ⸨X⸩` of a form nonnegative at every real point

For `f ∈ ℝ[x][t]` monic, the trace form of `ℝ[x][t]/(f)` takes values in `ℝ[x]`, and it can be
evaluated at a real point `a`, where it becomes the trace form of the fiber `ℝ[t]/(f(a, t))`.
`AdjoinRoot.nonneg_toLex_trace_mul_self` transfers its positivity from those points to the
Laurent series field: if the form is positive semidefinite at every real point then it is
positive semidefinite over `ℝ⸨X⸩`, ordered lexicographically.

The point is that only finitely many coefficients matter. Multiplying by a power of `x`, which
is a square, makes the argument a polynomial over `ℝ⟦x⟧`; truncating its coefficients at order
`M` changes the trace by a multiple of `x ^ M`, because the trace commutes with the reduction
modulo `x ^ M` (`AdjoinRoot.map_trace_mk`); and a truncation is a polynomial, where the
hypothesis applies. So the value is approximated to every order by polynomials nonnegative on
`ℝ`, which is `LaurentSeries.nonneg_toLex_ofPowerSeries`.

Destined for a new file `Mathlib/RingTheory/Trace/LaurentSeries.lean`. The merge costs the trace
formula of `ToMathlib/RingTheory/Trace/Basic.lean` and the positivity transfer of
`ToMathlib/RingTheory/LaurentSeries/Positivity.lean`.
-/

open Polynomial

open scoped LaurentSeries PowerSeries

namespace AdjoinRoot

variable {f : ℝ[X][X]}

/-- **Positivity of the trace form over `ℝ⸨X⸩`.** If the trace form of `ℝ[x][t]/(f)` is positive
semidefinite at every real point, then the trace form of `ℝ⸨X⸩[t]/(f)` is positive semidefinite
for the lexicographic order. -/
theorem nonneg_toLex_trace_mul_self (hf : f.Monic)
    (hpos : ∀ (a : ℝ) (g : ℝ[X][X]),
      0 ≤ (Algebra.trace ℝ[X] (AdjoinRoot f) (mk f g * mk f g)).eval a)
    (x : AdjoinRoot (f.map (algebraMap ℝ[X] ℝ⸨X⸩))) :
    0 ≤ toLex (Algebra.trace ℝ⸨X⸩ (AdjoinRoot (f.map (algebraMap ℝ[X] ℝ⸨X⸩))) (x * x)) := by
  classical
  have hcomp : (algebraMap ℝ[X] ℝ⸨X⸩ : ℝ[X] →+* ℝ⸨X⸩)
      = (algebraMap ℝ⟦X⟧ ℝ⸨X⸩).comp (algebraMap ℝ[X] ℝ⟦X⟧) := rfl
  have hf₀ : (f.map (algebraMap ℝ[X] ℝ⟦X⟧)).Monic := hf.map _
  have hfmap : (f.map (algebraMap ℝ[X] ℝ⟦X⟧)).map (algebraMap ℝ⟦X⟧ ℝ⸨X⸩)
      = f.map (algebraMap ℝ[X] ℝ⸨X⸩) := by rw [Polynomial.map_map, ← hcomp]
  -- The trace of an argument whose coefficients are power series, by approximation.
  have key : ∀ h : ℝ⟦X⟧[X], 0 ≤ toLex (Algebra.trace ℝ⸨X⸩
      (AdjoinRoot ((f.map (algebraMap ℝ[X] ℝ⟦X⟧)).map (algebraMap ℝ⟦X⟧ ℝ⸨X⸩)))
      (mk _ (h.map (algebraMap ℝ⟦X⟧ ℝ⸨X⸩)) * mk _ (h.map (algebraMap ℝ⟦X⟧ ℝ⸨X⸩)))) := by
    intro h
    rw [← map_mul, ← Polynomial.map_mul, ← map_trace_mk (algebraMap ℝ⟦X⟧ ℝ⸨X⸩) hf₀]
    refine LaurentSeries.nonneg_toLex_ofPowerSeries fun M ↦ ?_
    -- Reduce modulo `X ^ M`: the trace commutes with the reduction, and every polynomial over
    -- the quotient comes from a polynomial over `ℝ[x]`.
    set I : Ideal ℝ⟦X⟧ := Ideal.span {(PowerSeries.X : ℝ⟦X⟧) ^ M} with hI
    have hsurj : Function.Surjective ((Ideal.Quotient.mk I).comp (algebraMap ℝ[X] ℝ⟦X⟧)) := by
      intro y
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨PowerSeries.trunc M u, ?_⟩
      rw [RingHom.comp_apply, Ideal.Quotient.eq, hI, Ideal.mem_span_singleton,
        PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, sub_eq_zero]
      exact PowerSeries.coeff_coe_trunc_of_lt hm
    obtain ⟨p, hp⟩ : ∃ p : ℝ[X][X],
        p.map ((Ideal.Quotient.mk I).comp (algebraMap ℝ[X] ℝ⟦X⟧))
          = h.map (Ideal.Quotient.mk I) :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun j ↦ hsurj _
    refine ⟨Algebra.trace ℝ[X] (AdjoinRoot f) (mk f (p * p)), fun a ↦ ?_, ?_⟩
    · rw [map_mul]
      exact hpos a p
    · have h₁ : (Ideal.Quotient.mk I)
          (Algebra.trace ℝ⟦X⟧ (AdjoinRoot (f.map (algebraMap ℝ[X] ℝ⟦X⟧))) (mk _ (h * h)))
          = Algebra.trace _ (AdjoinRoot (f.map ((Ideal.Quotient.mk I).comp
              (algebraMap ℝ[X] ℝ⟦X⟧)))) (mk _ ((h * h).map (Ideal.Quotient.mk I))) := by
        rw [map_trace_mk _ hf₀, Polynomial.map_map]
      have h₂ : ((Ideal.Quotient.mk I).comp (algebraMap ℝ[X] ℝ⟦X⟧))
          (Algebra.trace ℝ[X] (AdjoinRoot f) (mk f (p * p)))
          = Algebra.trace _ (AdjoinRoot (f.map ((Ideal.Quotient.mk I).comp
              (algebraMap ℝ[X] ℝ⟦X⟧)))) (mk _ ((p * p).map ((Ideal.Quotient.mk I).comp
              (algebraMap ℝ[X] ℝ⟦X⟧)))) :=
        map_trace_mk _ hf _
      have harg : (h * h).map (Ideal.Quotient.mk I)
          = (p * p).map ((Ideal.Quotient.mk I).comp (algebraMap ℝ[X] ℝ⟦X⟧)) := by
        rw [Polynomial.map_mul, Polynomial.map_mul, hp]
      have hcoe : ∀ q : ℝ[X], (q : ℝ⟦X⟧) = algebraMap ℝ[X] ℝ⟦X⟧ q := fun _ ↦ rfl
      rw [← Ideal.mem_span_singleton, ← hI, ← Ideal.Quotient.eq, h₁, hcoe, ← RingHom.comp_apply,
        h₂, harg]
  -- Clearing the poles of the argument multiplies the trace by a square.
  induction x using AdjoinRoot.induction_on with
  | ih G =>
  rw [← hfmap]
  set P : ℝ⸨X⸩[X] := (f.map (algebraMap ℝ[X] ℝ⟦X⟧)).map (algebraMap ℝ⟦X⟧ ℝ⸨X⸩)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j, 0 ≤ (N : ℤ) + (G.coeff j).order := by
    refine ⟨(Finset.range (G.natDegree + 1)).sup fun j ↦ (G.coeff j).order.natAbs, fun j ↦ ?_⟩
    rcases le_or_gt j G.natDegree with hj | hj
    · have hle : ((G.coeff j).order.natAbs : ℤ)
          ≤ (((Finset.range (G.natDegree + 1)).sup fun j ↦ (G.coeff j).order.natAbs : ℕ) : ℤ) := by
        exact_mod_cast Finset.le_sup (f := fun j ↦ (G.coeff j).order.natAbs)
          (Finset.mem_range.2 (by lia))
      have habs : |(G.coeff j).order| = ((G.coeff j).order.natAbs : ℤ) := Int.abs_eq_natAbs _
      have hneg := neg_abs_le (G.coeff j).order
      lia
    · rw [G.coeff_eq_zero_of_natDegree_lt hj, HahnSeries.order_zero]
      lia
  set s : ℝ⸨X⸩ := HahnSeries.single (N : ℤ) (1 : ℝ) with hs
  obtain ⟨h, hh⟩ : ∃ h : ℝ⟦X⟧[X], h.map (algebraMap ℝ⟦X⟧ ℝ⸨X⸩) = G * Polynomial.C s :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun j ↦ by
      rw [Polynomial.coeff_mul_C]
      exact LaurentSeries.mul_single_mem_range_ofPowerSeries _ (hN j)
  have hsq : (0 : Lex ℝ⸨X⸩) < toLex (s * s) := by
    rw [hs, HahnSeries.single_mul_single, one_mul]
    exact HahnSeries.zero_lt_toLex_iff.2
      ⟨(N : ℤ) + (N : ℤ), fun j hj ↦ by simp [hj.ne], by simp⟩
  have hmk : mk P (h.map (algebraMap ℝ⟦X⟧ ℝ⸨X⸩))
      = algebraMap ℝ⸨X⸩ (AdjoinRoot P) s * mk P G := by
    rw [hh, map_mul, mk_C, AdjoinRoot.algebraMap_eq, mul_comm]
  have hstep : Algebra.trace ℝ⸨X⸩ (AdjoinRoot P)
      (algebraMap ℝ⸨X⸩ (AdjoinRoot P) s * mk P G * (algebraMap ℝ⸨X⸩ (AdjoinRoot P) s * mk P G))
      = s * s * Algebra.trace ℝ⸨X⸩ (AdjoinRoot P) (mk P G * mk P G) := by
    rw [show algebraMap ℝ⸨X⸩ (AdjoinRoot P) s * mk P G
          * (algebraMap ℝ⸨X⸩ (AdjoinRoot P) s * mk P G)
        = algebraMap ℝ⸨X⸩ (AdjoinRoot P) (s * s) * (mk P G * mk P G) by rw [map_mul]; ring,
      ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  have hexpand := key h
  rw [hmk, hstep, toLex_mul] at hexpand
  exact (mul_nonneg_iff_of_pos_left hsq).1 hexpand

end AdjoinRoot
