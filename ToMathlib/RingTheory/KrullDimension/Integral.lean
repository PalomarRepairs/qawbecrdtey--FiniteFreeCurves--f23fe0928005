module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public section

/-!
# Krull dimension along an integral extension

Destined for a new file `Mathlib/RingTheory/KrullDimension/Integral.lean`, above
`Mathlib/RingTheory/Ideal/HasGoingUp.lean` and `Mathlib/RingTheory/KrullDimension/Basic.lean`.
Being a new file it costs no import of an existing one.

* `ringKrullDim_le_of_hasGoingUp`: going up, together with surjectivity of `Spec S → Spec R`,
  lifts a chain of primes of `R` to a chain of the same length in `S`. Stated for
  `Algebra.HasGoingUp` rather than for integral algebras because that is all the proof uses, and
  because going down (`Algebra.HasGoingDown`, e.g. a flat algebra) has the same consequence
  through `Ideal.exists_ltSeries_of_hasGoingDown`.
* `ringKrullDim_le_of_isIntegral`: the other inequality, and it needs no injectivity — two
  comparable primes of `S` contract to two *distinct* comparable primes of `R`
  (`Ideal.IsIntegral.under_lt_under`), so `PrimeSpectrum.comap` is strictly monotone.
* `ringKrullDim_eq_of_isIntegral`: **the Krull dimension is invariant along an injective integral
  ring extension.**

The statement is an equality in every dimension, with no hypothesis on zero divisors, and
`Ring.KrullDimLE n R ↔ Ring.KrullDimLE n S` is one rewrite away from it.
-/

open Order

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- If `S` has the going-up property over `R` and every prime of `R` is the contraction of a prime
of `S`, then every chain of primes of `R` lifts to a chain of the same length in `S`. -/
theorem ringKrullDim_le_of_hasGoingUp [Algebra.HasGoingUp R S]
    (h : Function.Surjective (PrimeSpectrum.comap (algebraMap R S))) :
    ringKrullDim R ≤ ringKrullDim S := by
  rw [ringKrullDim, ringKrullDim, Order.krullDim]
  refine iSup_le fun l ↦ ?_
  obtain ⟨P, hP⟩ := h l.head
  have : P.asIdeal.IsPrime := P.isPrime
  have : P.asIdeal.LiesOver (RelSeries.head l).asIdeal := ⟨by rw [← hP]; rfl⟩
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
  exact hlen ▸ L.length_le_krullDim

/-- The Krull dimension does not grow along an integral extension: contraction is strictly
monotone on primes, by incomparability. No injectivity is needed. -/
theorem ringKrullDim_le_of_isIntegral [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    fun _ _ hlt ↦ Ideal.IsIntegral.under_lt_under hlt

/-- **The Krull dimension is invariant along an injective integral ring extension.** -/
theorem ringKrullDim_eq_of_isIntegral [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim R = ringKrullDim S :=
  le_antisymm (ringKrullDim_le_of_hasGoingUp R S (Algebra.IsIntegral.comap_surjective R S))
    (ringKrullDim_le_of_isIntegral R S)
