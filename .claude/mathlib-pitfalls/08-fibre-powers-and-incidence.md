# Pitfalls 8: fibre powers, the ideal of a point, the incidence (G3, G4)

Source: `records/20260922_013530`, follow-ups 17–19.

**Tensor products and ideals**
- `TensorProduct.induction_on` is deprecated; the eliminator has only `tmul` and `add` (`| zero =>`
  is "Invalid alternative name"). `clear` hypotheses mentioning the variable first.
- `Algebra.TensorProduct.liftEquiv` (a pair of commuting maps, `TensorProduct/Maps.lean`) ≠
  `AlgHom.liftEquiv` (`(A →ₐ[R] B) ≃ (S ⊗[R] A →ₐ[S] B)`, `liftEquiv_tmul : s ⊗ₜ a ↦ s • f a`).
- `Algebra.TensorProduct.rightAlgebra` is not global: `attribute [local instance]` it; its
  `algebraMap` unfolds via `RingHom.algebraMap_toAlgebra` to `includeRight`.
- `Algebra.FiniteType B (B ⊗[R] A)` is in `RingTheory/FiniteStability.lean`; `Module.Finite.prod`
  in `RingTheory/Finiteness/Prod.lean`; the tensor/quotient files reach neither.
- `I.map f` (`I : Ideal S`, `f` linear) is `Ideal.map`: write `Submodule.map f I`.
- `RingHom.mem_ker.1` (the map is implicit); `RingHom.ker_isPrime z` is not an instance.
- No `Submodule.smul_eq_mul`: `𝔫 • I` and `𝔫 * I` are defeq (`exact`, `Iff.rfl`). `IsUnit.unit h`
  has `val` defeq `a`. `Ideal.eq_prime_pow_of_succ_lt_of_le` wants `P ^ (i + 1) < I`.
- `nontrivial_of_algebraMap_injective_of_flat_left` takes `R A B`, `Polynomial.not_isField` the
  ring, explicitly; `Module.finitePresentation_of_finite` is no instance.
- `N ≤ (…).restrictScalars R |>.comap ψ` parses as `(N ≤ …).comap`.
- With `Algebra R k := z.toAlgebra`, `IsScalarTower.toAlgHom k R k = z` is
  `AlgHom.ext fun _ ↦ rfl` (`rw` it). `AlgEquiv.coe_algHom` → `coe_toAlgHom`.
- `rw` of an `AlgEquiv`'s definition spelled with `pointIdeal` vs `RingHom.ker (liftEquiv …)`: "not
  type-correct under the `implicit` transparency", `erw` times out; `tensorQuotientEquiv_apply_tmul`,
  `quotientEquivAlgOfEq_mk`, `quotientEquivAlg_mk` are `rfl`, so the computation is `rfl`.

**Categories, schemes, `Over`**
- `braidedAlgSpec` is not found at `R = CommRingCat.of k` (restated in
  `ToMathlib/AlgebraicGeometry/Group/Affine.lean`); `MonoidalCategory (CommAlgCat R)ᵒᵖ` resolves
  to `monoidalCategoryOp`.
- Schemes defined by `def` stop `rw` across a composite ("not type-correct under the `implicit`
  transparency"): `curve` is an `abbrev`; for `(Over.mk f).left` use `change`/`congrArg`.
- Instance search does not see through `Over.Hom.left`: `IsIso e.inv.left` is
  `(Over.forget _).map_isIso _`; `inferInstanceAs` for `IsOpenImmersion (chartι …).left`.
- `(chartPow hs hs0 N).left`'s source is `((algSpec _).obj _).left` (a `PrimeSpectrum` only at
  default transparency): define `chartPowLeft` with the clean source and use it everywhere.
- `@[reducible]` recursive `tensorPow` lets `simp` split `X^{⊗(n+1)}`; `Fin.lastCases` needs
  `Fin.lastCases_last`/`_castSucc` in `simp only`.
- `[MonoidalCategory C]` and `[CartesianMonoidalCategory C]` as section variables are a diamond
  (`linter.overlappingInstances`): separate `variable` for the Cartesian section.
- No `Over.comp_left_apply` (`rfl`); no `Continuous.isClosed_preimage` (`IsClosed.preimage hf h`);
  `IsClosed.exists_closed_singleton` gives `∃ x, x ∈ S ∧ IsClosed {x}`.

**Supports, fibres, finsets**
- `set κ := p.asIdeal.ResidueField` (an `abbrev`) breaks `lia`; `clear_value κ` loses `Semiring κ`:
  `generalize Module.finrank κ ↥(ker f) = a at h1 ⊢`, then `lia`.
- `Module.mem_support_iff_nontrivial_residueField_tensorProduct` in `rw … at` and
  `Module.support_eq_zeroLocus ▸` are stuck at `Module.Finite ?m ?m`: use the term form
  `fun h ↦ hq ((… q).2 h)` and `have … := by rw [Module.support_eq_zeroLocus]; exact …`.
- `(riemannRochSpace_one_smul A).ge hs`, not `(one_smul ℕ A).symm ▸ hs`.
- `h ▸ ⟨_, _⟩` with a set equation: "neither side … mentioned": `(Set.ext_iff.1 h x).1 ⟨_, _⟩`.
- `Finset.prod_fiberwise` needs `Fintype` fibres: `prod_fiberwise_of_maps_to` with `s.image g`.
  `∑ i ∈ s with v i = w, …` in a statement needs `[DecidableEq (HeightOneSpectrum A)]`.
- `inf_prime_pow_eq_prod` → `inf_pow_eq_prod_of_prime`; `HeightOneSpectrum.inf_pow_eq_prod`; both
  want distinct primes.
- `Fin.append_castAdd_natAdd` through `show … from` needs `(f := …)`; `Subtype.ext hzd` against
  `⟨_, _⟩ = d` needs the subtype value explicit.

**Mathlib has / lacks** for this area: `.claude/rules/mathlib-inventory/03-function-fields.md`
(path-scoped; read it when no file it covers has been read).
