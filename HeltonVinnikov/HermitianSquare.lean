module

public import HeltonVinnikov.ClassGroup
public import ToMathlib.RingTheory.DedekindDomain.HermitianSquare

@[expose] public section

/-!
# The codifferent of the complexified curve is a Hermitian square

The Hermitian counterpart of `HeltonVinnikov/ClassGroup.lean`, and the point at which the two
routes to a determinantal representation part company. For `f ∈ ℝ[x][t]` monic, irreducible over
`K = ℝ(x)` and real rooted, write `L = K[t]/(f)`, `B` for the integral closure of `ℝ[x]` in `L`,
`Δ = Δ(B|ℝ[x])` for the codifferent, `L(i)` for the complexification and `B[i]` for the integral
closure of `B` in it. The conclusion here is

  `Δ · B[i] = conj I * I`  for some nonzero fractional ideal `I` of `B[i]`

(`exists_conj_mul_eq_complexCodifferent`) — a *Hermitian* square, where the real route needs
`Δ = c I²` with `c` a sum of squares (`exists_spanSingleton_mul_sq_eq_codifferent`) and pays for
it with Hanselka's Theorem 4.1, the 2-divisibility of a class group. **The Hermitian square needs
no such input.**

The reason for the asymmetry is Hanselka's thesis (Konstanz 2015), Theorem 2.4: a divisor class
is in the image of `h = 1 + *` when the divisor is `*`-invariant and even at the `*`-fixed
primes, and for `k = ℂ` the involution is *nontrivial*, so such a divisor is `h(E)` already as a
divisor, with no class group anywhere. For `k = ℝ` the involution is trivial, `h` is
multiplication by `2`, and the class group is unavoidable. The ideal-theoretic content is
`FractionalIdeal.exists_ringEquivOfRingEquiv_mul_eq` in `ToMathlib/`; this module supplies its
three hypotheses for the concrete ring.

* `conjField`, `conj`: the conjugation `i ↦ -i` of `L(i)` over `L`, and its restriction to `B[i]`
  — an involution of `B[i]` fixing `B` pointwise. It is kept as a plain `RingEquiv`, not a
  `Star` instance, because installing `Star` on a ring that already carries `Algebra ℝ` risks the
  instance displacement recorded for `Algebra.complexToReal`.
* `sqrtNegOne`: `i` itself, as an element of `B[i]` — it is integral over `B`, being a root of
  `X² + 1`, and is a unit, since `i · (-i) = 1`. `exists_eq_add_root_mul` is the decomposition
  `L(i) = L ⊕ L i` that goes with it.
* `not_isSquare_neg_one_of_map_conj_eq`: **the `*`-fixed primes are the primes over real points.**
  If `-1` were a square mod the prime `v` of `B` below a `*`-fixed prime `V`, say `-1 ≡ c²`, then
  `(i - c)(i + c) ∈ V`, and whichever factor `x` lies in `V` has `x - conj x = 2i ∈ V`, a unit.
  So `-1` is not a square in the residue field of `v`, and `exists_algebraMap_X_sub_C_mem` puts
  `v` over a real point `x - a`.
* `count_complexCodifferent_eq_zero`: there the order of the codifferent is `0`, because `B | ℝ[x]`
  is unramified over the real points (`RealRootedFamily.not_dvd_differentIdeal`) — so `V` does not
  divide the extended different, `V` lying over `v`.

`complexCodifferent` is defined as `Δ · B[i]`, the extension of the codifferent of `B | ℝ[x]` along
`B ⊆ B[i]`. It is also the codifferent of `B[i] | ℂ[x]`, which is what the Hermitian trace form of
`HeltonVinnikov/HermitianCodifferent.lean` is dual for: the two intermediate differents `𝔡(B[i]|B)`
and `𝔡(ℂ[x]|ℝ[x])` are trivial, both extensions being étale, so
`𝔡(B[i]|ℂ[x]) = 𝔡(B[i]|ℝ[x]) = 𝔡(B|ℝ[x])·B[i]` by transitivity of the different. That identification
needs `ℂ[x]` in the picture and is made in `HeltonVinnikov/ComplexCodifferent.lean`; nothing in this
module depends on it.
-/

namespace HeltonVinnikov

open Polynomial Module FractionalIdeal IsDedekindDomain
open scoped nonZeroDivisors

variable (f : ℝ[X][X]) [Fact (Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))))]
  [Fact (Irreducible (X ^ 2 + 1 : (CurveField f)[X]))]

section Conjugation

theorem root_sq : (AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X])) ^ 2 = -1 :=
  (pow_two _).trans (root_mul_root f)

/-- **`L(i) = L ⊕ L i`.** Every element of the complexification is `u + i v` with `u` and `v` in
`L`: it is `AdjoinRoot` of a monic quadratic (`AdjoinRoot.exists_eq_add_root_mul`). -/
theorem exists_eq_add_root_mul (z : ComplexCurveField f) :
    ∃ u v : CurveField f,
      z = algebraMap (CurveField f) (ComplexCurveField f) u
        + AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X])
          * algebraMap (CurveField f) (ComplexCurveField f) v :=
  AdjoinRoot.exists_eq_add_root_mul (monic_X_pow_add_C 1 two_ne_zero) (by compute_degree!) z

theorem eval₂_neg_root :
    Polynomial.eval₂ (Algebra.ofId (CurveField f) (ComplexCurveField f))
      (-AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X]))
      (X ^ 2 + 1 : (CurveField f)[X]) = 0 := by
  rw [eval₂_add, eval₂_X_pow, eval₂_one, neg_pow, root_sq]
  norm_num

/-- The conjugation of `L(i)` over `L`: the nontrivial `L`-automorphism of `L(i)`, `i ↦ -i`. -/
noncomputable def conjField : ComplexCurveField f ≃ₐ[CurveField f] ComplexCurveField f :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) _ (eval₂_neg_root f))
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) _ (eval₂_neg_root f))
    (AdjoinRoot.algHom_ext (by simp [AdjoinRoot.liftAlgHom_root]))
    (AdjoinRoot.algHom_ext (by simp [AdjoinRoot.liftAlgHom_root]))

@[simp]
theorem conjField_root :
    conjField f (AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X]))
      = -AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X]) := by
  simp [conjField, AdjoinRoot.liftAlgHom_root]

theorem conjField_involutive : Function.Involutive (conjField f) := fun x ↦
  DFunLike.congr_fun
    (AdjoinRoot.algHom_ext (g₁ := (conjField f).toAlgHom.comp (conjField f).toAlgHom)
      (g₂ := AlgHom.id (CurveField f) (ComplexCurveField f)) (by simp)) x

/-- The conjugation of `B[i]` over `B`: the restriction of `conjField` to the integral closure.
Hanselka's `*`. -/
noncomputable def conj : ComplexNormalization f ≃+* ComplexNormalization f :=
  (AlgEquiv.mapIntegralClosure ((conjField f).restrictScalars (Normalization f))).toRingEquiv

@[simp]
theorem coe_conj (x : ComplexNormalization f) :
    (conj f x : ComplexCurveField f) = conjField f (x : ComplexCurveField f) := rfl

theorem conj_involutive : Function.Involutive (conj f) := fun x ↦
  Subtype.ext (by rw [coe_conj, coe_conj, conjField_involutive f])

@[simp]
theorem conj_algebraMap (b : Normalization f) :
    conj f (algebraMap (Normalization f) (ComplexNormalization f) b)
      = algebraMap (Normalization f) (ComplexNormalization f) b :=
  AlgEquiv.commutes _ b

theorem isIntegral_root_X_sq_add_one :
    IsIntegral (Normalization f) (AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X])) :=
  ⟨X ^ 2 + 1, monic_X_pow_add_C 1 two_ne_zero, by
    rw [eval₂_add, eval₂_X_pow, eval₂_one]
    exact add_eq_zero_iff_eq_neg.2 (root_sq f)⟩

/-- `i`, as an element of `B[i]`. -/
noncomputable def sqrtNegOne : ComplexNormalization f :=
  ⟨AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X]), isIntegral_root_X_sq_add_one f⟩

@[simp]
theorem coe_sqrtNegOne :
    (sqrtNegOne f : ComplexCurveField f) = AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X]) := rfl

theorem sqrtNegOne_mul_self : sqrtNegOne f * sqrtNegOne f = -1 :=
  Subtype.ext (by simpa using root_mul_root f)

@[simp]
theorem conj_sqrtNegOne : conj f (sqrtNegOne f) = -sqrtNegOne f :=
  Subtype.ext (by simp)

/-- `2i` is a unit of `B[i]`: both factors are. -/
theorem isUnit_two_mul_sqrtNegOne : IsUnit (2 * sqrtNegOne f) := by
  refine IsUnit.mul ?_ (IsUnit.of_mul_eq_one (-sqrtNegOne f) ?_)
  · rw [show (2 : ComplexNormalization f)
      = algebraMap (Normalization f) (ComplexNormalization f) 2 from (map_ofNat _ 2).symm]
    exact (isUnit_two f).map _
  · rw [show sqrtNegOne f * -sqrtNegOne f = -(sqrtNegOne f * sqrtNegOne f) by ring,
      sqrtNegOne_mul_self, neg_neg]

/-- **The conjugation is not the identity**: `i* = -i ≠ i`. This is the whole reason the
Hermitian route needs no class group. Hanselka's map on divisors is `h = 1 + *`; for a
*nontrivial* involution it pairs `P` with `P*` and only halves the order at the fixed primes,
so an invariant divisor even at those primes is `h(E)` on the nose, while for the trivial
involution `h` is multiplication by `2` and 2-divisibility of the class group is unavoidable. -/
theorem conj_sqrtNegOne_ne : conj f (sqrtNegOne f) ≠ sqrtNegOne f := by
  rw [conj_sqrtNegOne]
  intro h
  exact (isUnit_two_mul_sqrtNegOne f).ne_zero (by linear_combination -h)

/-- Conjugation of the fractional ideals of `B[i]`, Hanselka's `I ↦ I*`. -/
noncomputable abbrev conjIdeal :
    FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f) ≃+*
      FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f) :=
  ringEquivOfRingEquiv (ComplexCurveField f) (ComplexCurveField f) (conj f)

end Conjugation

section Codifferent

/-- The codifferent `Δ = Δ(B|ℝ[x])`, extended to the complexified normalization `B[i]`. -/
noncomputable abbrev complexCodifferent :
    FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f) :=
  extendedHom (ComplexCurveField f) (ComplexNormalization f) (codifferent f)

theorem complexCodifferent_ne_zero : complexCodifferent f ≠ 0 := by
  rw [ne_eq, extendedHom_eq_zero_iff]
  exact dual_ne_zero ℝ[X] (RatFunc ℝ) one_ne_zero

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
theorem map_differentIdeal_ne_bot :
    (differentIdeal ℝ[X] (Normalization f)).map
      (algebraMap (Normalization f) (ComplexNormalization f)) ≠ ⊥ := fun h ↦
  differentIdeal_ne_bot ((Ideal.map_eq_bot_iff_of_injective
    (FaithfulSMul.algebraMap_injective (Normalization f) (ComplexNormalization f))).1 h)

/-- `Δ · B[i]` is the inverse of the extended different: the extension of fractional ideals is a
ring homomorphism, and `Δ` is the inverse of the different. -/
theorem complexCodifferent_mul_map_differentIdeal :
    complexCodifferent f * (((differentIdeal ℝ[X] (Normalization f)).map
      (algebraMap (Normalization f) (ComplexNormalization f)) :
        Ideal (ComplexNormalization f)) : FractionalIdeal _ (ComplexCurveField f)) = 1 := by
  have h : codifferent f * (differentIdeal ℝ[X] (Normalization f) :
      FractionalIdeal (Normalization f)⁰ (CurveField f)) = 1 := by
    rw [codifferent_eq_inv_differentIdeal, mul_comm]
    exact coeIdeal_mul_inv _ differentIdeal_ne_bot
  rw [← extendedHom_coeIdeal_eq_map (K := CurveField f)]
  change extendedHom (ComplexCurveField f) (ComplexNormalization f) (codifferent f) * _ = _
  rw [← map_mul, h, map_one]

variable {f}

/-- The extended different is `*`-invariant: it comes from `B`, which `*` fixes pointwise. -/
theorem conjIdeal_coeIdeal_map_differentIdeal :
    conjIdeal f (((differentIdeal ℝ[X] (Normalization f)).map
        (algebraMap (Normalization f) (ComplexNormalization f)) : Ideal _) :
          FractionalIdeal _ (ComplexCurveField f))
      = (((differentIdeal ℝ[X] (Normalization f)).map
          (algebraMap (Normalization f) (ComplexNormalization f)) : Ideal _) :
            FractionalIdeal _ (ComplexCurveField f)) := by
  rw [show conjIdeal f = ringEquivOfRingEquiv (ComplexCurveField f) (ComplexCurveField f) (conj f)
      from rfl, ringEquivOfRingEquiv_coeIdeal, Ideal.map_map,
    show ((conj f : ComplexNormalization f →+* ComplexNormalization f).comp
      (algebraMap (Normalization f) (ComplexNormalization f)))
        = algebraMap (Normalization f) (ComplexNormalization f) from
      RingHom.ext fun b ↦ conj_algebraMap f b]

/-- The extended codifferent is `*`-invariant: it is the inverse of an invariant ideal. -/
theorem conjIdeal_complexCodifferent :
    conjIdeal f (complexCodifferent f) = complexCodifferent f := by
  have h1 := complexCodifferent_mul_map_differentIdeal f
  have h2 : conjIdeal f (complexCodifferent f) * (((differentIdeal ℝ[X] (Normalization f)).map
      (algebraMap (Normalization f) (ComplexNormalization f)) : Ideal _) :
        FractionalIdeal _ (ComplexCurveField f)) = 1 := by
    rw [← conjIdeal_coeIdeal_map_differentIdeal, ← map_mul, h1, map_one]
  exact mul_right_cancel₀ (coeIdeal_ne_zero.2 (map_differentIdeal_ne_bot f)) (h2.trans h1.symm)

end Codifferent

section FixedPrimes

variable {f}

set_option maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow, and the
-- ring-equivalence class of `conj` has to be found afresh at every `map_sub`
set_option synthInstance.maxHeartbeats 1000000 in
/-- **The `*`-fixed primes of `B[i]` lie over the real points of the line.** A prime `V` of `B[i]`
with `V* = V` is inert or ramified over the prime `v` of `B` below it, so `-1` is not a square in
the residue field of `v`: if `-1 ≡ c²` there, then `(i - c)(i + c) ≡ 0`, and whichever factor `x`
lies in `V` has `x - x* = 2i ∈ V`, which is a unit. -/
theorem not_isSquare_neg_one_of_map_conj_eq
    {V : HeightOneSpectrum (ComplexNormalization f)} (hV : V.map (conj f) = V) :
    ¬ IsSquare (-1 : Normalization f ⧸ (V.under (Normalization f)).asIdeal) := by
  rintro ⟨c, hc⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hV' : ∀ y ∈ V.asIdeal, conj f y ∈ V.asIdeal := fun y hy ↦ by
    rw [← hV]; exact Ideal.mem_map_of_mem _ hy
  set d : ComplexNormalization f := algebraMap (Normalization f) (ComplexNormalization f) c with hd
  have hmem : (-1 : Normalization f) - c * c ∈ (V.under (Normalization f)).asIdeal := by
    rw [← Ideal.Quotient.eq, map_neg, map_one, map_mul]
    exact hc
  have hprod : (sqrtNegOne f - d) * (sqrtNegOne f + d) ∈ V.asIdeal := by
    rw [show (sqrtNegOne f - d) * (sqrtNegOne f + d)
        = sqrtNegOne f * sqrtNegOne f - d * d by ring, sqrtNegOne_mul_self, hd, ← map_mul,
      show (-1 : ComplexNormalization f)
        = algebraMap (Normalization f) (ComplexNormalization f) (-1) by rw [map_neg, map_one],
      ← map_sub]
    exact Ideal.mem_comap.1 hmem
  have h2j : 2 * sqrtNegOne f ∈ V.asIdeal := by
    rcases V.isPrime.mem_or_mem hprod with h | h
    · have := sub_mem h (hV' _ h)
      rwa [map_sub, conj_sqrtNegOne, hd, conj_algebraMap, ← hd,
        show sqrtNegOne f - d - (-sqrtNegOne f - d) = 2 * sqrtNegOne f by ring] at this
    · have := sub_mem h (hV' _ h)
      rwa [map_add, conj_sqrtNegOne, hd, conj_algebraMap, ← hd,
        show sqrtNegOne f + d - (-sqrtNegOne f + d) = 2 * sqrtNegOne f by ring] at this
  exact V.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2j (isUnit_two_mul_sqrtNegOne f))

/-- The extended codifferent has order `0` at every `*`-fixed prime of `B[i]`: such a prime lies
over a real point of the line, where `B | ℝ[x]` is unramified
(`RealRootedFamily.not_dvd_differentIdeal`), so it does not divide the extended different. -/
theorem count_complexCodifferent_eq_zero (hf : f.Monic) (hr : RealRootedFamily f)
    {V : HeightOneSpectrum (ComplexNormalization f)} (hV : V.map (conj f) = V) :
    count (ComplexCurveField f) V (complexCodifferent f) = 0 := by
  obtain ⟨a, ha⟩ := exists_algebraMap_X_sub_C_mem (not_isSquare_neg_one_of_map_conj_eq hV)
  have hne := map_differentIdeal_ne_bot (f := f)
  have hdvd : ¬ V.asIdeal ∣ (differentIdeal ℝ[X] (Normalization f)).map
      (algebraMap (Normalization f) (ComplexNormalization f)) := fun h ↦
    hr.not_dvd_differentIdeal hf a (V.under (Normalization f)).asIdeal ha
      (Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.1 (Ideal.le_of_dvd h)))
  have hcount : count (ComplexCurveField f) V
      (((differentIdeal ℝ[X] (Normalization f)).map
        (algebraMap (Normalization f) (ComplexNormalization f)) : Ideal _) :
          FractionalIdeal _ (ComplexCurveField f)) = 0 := by
    rw [count_coeIdeal _ _ hne, Nat.cast_eq_zero]
    by_contra hc
    exact hdvd ((Associates.count_ne_zero_iff_dvd hne V.irreducible).1 hc)
  have h0 := congrArg (count (ComplexCurveField f) V)
    (complexCodifferent_mul_map_differentIdeal f)
  rwa [count_mul _ V (complexCodifferent_ne_zero f) (coeIdeal_ne_zero.2 hne), hcount, add_zero,
    count_one] at h0

/-- **The codifferent of the complexified curve is a Hermitian square.** For `f` monic,
irreducible over `ℝ(x)` and real rooted, the codifferent `Δ = Δ(B|ℝ[x])`, extended to `B[i]`, is
`I* I` for a nonzero fractional ideal `I` of `B[i]` — the Hermitian counterpart of Hanselka's
Corollary 4.2, which, unlike it, needs no class-group divisibility.

It is `FractionalIdeal.exists_ringEquivOfRingEquiv_mul_eq` applied to the conjugation of `B[i]`:
the extended codifferent is `*`-invariant, and its order at a `*`-fixed prime is not merely even
but `0`, those primes lying over the real points of the line, where `B | ℝ[x]` is unramified. No
class group and no divisibility hypothesis enter. -/
theorem exists_conj_mul_eq_complexCodifferent (hf : f.Monic) (hr : RealRootedFamily f) :
    ∃ I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f), I ≠ 0 ∧
      conjIdeal f I * I = complexCodifferent f :=
  exists_ringEquivOfRingEquiv_mul_eq (conj_involutive f) (complexCodifferent_ne_zero f)
    conjIdeal_complexCodifferent
    fun V hV ↦ ⟨0, by rw [count_complexCodifferent_eq_zero hf hr hV]; simp⟩

end FixedPrimes

end HeltonVinnikov
