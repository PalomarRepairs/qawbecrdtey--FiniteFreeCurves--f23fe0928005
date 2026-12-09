# Pitfalls 0: recurring Lean traps (each bit more than one session)

General elaboration, tactic and syntax traps. The area files `01`–`09` hold only what is specific
to their mathematics; the sessions that found each trap are in `records/`.

**Syntax and placement**
- `set_option … in`, `omit … in`, `include … in`, `open … in` go **before** the docstring (error:
  `unexpected token …; expected 'lemma'`, naming neither). With stacked `set_option`s the comment
  the style linter wants goes right after the `maxHeartbeats` line; `attribute [local instance] …
  in` goes after the `set_option` lines. Two docstrings in a row are a parse error.
- `omit`: "cannot omit referenced section variable" beats the `unusedSectionVars` linter's advice;
  silencing that linter on one theorem can make the next one warn (let the cascade run).
- A theorem not mentioning a section variable does not take it (`include x in` if the proof needs
  it); a section variable used only in a tactic block of a `def` body is not included (make it a
  binder); a section variable with an expensive type is re-elaborated at every declaration under
  the *default* heartbeats, which no `set_option … in` raises (move it into the binders).
- Illegal identifiers: `λ` (always), `π` under `open Real`, `ω` under `open scoped ContDiff`, a
  combining macron (`z̄₀`). Scoped notation: `ℤᵐ⁰` (`open scoped WithZero`), `⟮⟯`
  (`IntermediateField`), `ᵀ` (`Matrix`), `#{i | p i}` (`Finset`), `𝔼` (`BigOperators`), `ℙ`
  (`LinearAlgebra.Projectivization`), `n !` (`Nat`; this project writes `n.factorial`). Inside
  `namespace RatFunc`, `K⟮X⟯` is `RatFunc K` itself.
- Name resolution: a dotted declaration name opens its namespace (in `RatFunc.foo` a bare `X` is
  `RatFunc.X`); inside `namespace Algebra` bare `IsAlgebraic` is the root *element* predicate and
  `botEquiv` is `Algebra.botEquiv`; inside `namespace Algebra.TensorProduct` bare
  `TensorProduct.rid`/`lid` are the `AlgEquiv`s (write `_root_.`); inside `namespace
  PowerSeries`, `C`/`X` are the power-series ones; with `open Polynomial` a bare `mapRingHom` is
  `Polynomial.mapRingHom`; `open Algebra` makes `id` ambiguous; `open Set` + `open Finset` makes
  `mem_Ioi`/`card_le_card` ambiguous; a section variable named `C` shadows `Polynomial.C`.
  `Matrix.{add,smul,sub,neg,zero,one,mul,sum}_apply` are `protected` (v4.36.0): under `open
  Matrix` or `namespace Matrix` the bare name is the root `FunLike` lemma (`IsAddApply`), which
  never fires on a matrix — write `Matrix.add_apply` (symptom: "simp argument is unused").

**`lake build` vs `lake env lean`**
- `lake env lean` does not apply `lakefile.toml`'s `leanOptions` (`relaxedAutoImplicit = false`,
  the linters, `maxSynthPendingDepth = 3`): a file can pass there and fail under `lake build`, or
  the reverse (an elaboration diverging only under one of them). Verify with
  `lake build <Module>`; check heavy statements in a temporary module inside the library.
  `unusedDecidableInType`/`unusedFintypeInType` fire only under `lake build`. A file whose
  `ToMathlib` dependency was never built fails with "object file … does not exist".
- Module system: a Mathlib file's private `import` does not reach its importers (a name it brings
  in is "Unknown constant" until imported publicly). A Mathlib `def` that is not `@[expose]`d
  cannot be unfolded (`unfold`, `change`, `rfl` fail; a plain scratch file is not a faithful
  test) — use its exported equation lemma. A `private` lemma cannot appear in a public `def` body
  ("would need to be public").

**Metavariables**
- `(by tac)` passed to a lemma whose index/bound is still a metavariable sees no goal: name the
  implicit first (`(n := m + k)`, `(x := x)`); also for `have := lemma _ (by lia)` where `_` is fixed
  only later.
- `?_` inside `obtain … := f (fun i ↦ ?_)` or `lemma a ?_ c` is silently absorbed or opens no goal:
  prove the side condition as a `have` first. `IsLocalization.liftAlgHom (fun y ↦ by …)` is "tactic
  execution is stuck": bind the hypothesis first.
- A type variable occurring only in the conclusion stays a metavariable: pass `(F := F)`.
  "typeclass instance problem is stuck" usually means an implicit ring/type must be named.
  `Finset.le_sup`, `sum_le_sum`, `add_sum_erase`, `card_image_le`, `sum_of_support_subset` often
  need `(f := …)`/`(s := …)` — the higher-order pattern gets solved from a side condition otherwise.
- An `Iff` lemma taking its arguments explicitly: `lemma.1 h` is "Invalid projection: Projections
  cannot be used on functions"; write `(lemma x).1 h`.

**`rw`, `set`, `simp`**
- `rw [← h]` rewrites *every* occurrence, including inside dependent arguments (`sortedRoots n Q`,
  proof terms, `Subtype.mk`, `Fin.cons`, `⅟2`, `chart k t`): "motive is not type correct", or a
  silently wrong goal. Fix: state the fact forward (`congrArg`, `calc`, rewrite in a hypothesis),
  or introduce the term opaquely, `obtain ⟨x, hx⟩ : ∃ x, x = e ∧ … := ⟨_, rfl, …⟩` /
  `obtain ⟨Q, hQ⟩ : ∃ Q, ∀ i, Q i = … := ⟨_, fun _ ↦ rfl⟩`.
- `rw` fires on the first instantiation found (`rw [map_mul]` hits one product; a `def` equation
  may hit an argument): use `simp only`, or pin with `rw [show lhs = rhs from rfl]`. `rw` closes a
  goal that became `rfl`, so a following tactic reports "No goals" (the proof got shorter). `rw [←
  lemma]` whose hypotheses occur only in proof arguments leaves them as goals: pass them.
- `set` folds only what is in context now (later `obtain`/`refine` terms are new atoms for `lia`);
  `set x := e` with `e` a type or occurring in hypothesis types makes shadowed copies (`h✝`) and
  divergence; a dozen `set`s make `isDefEq` diverge. Do the unfolding steps first as typed `have`s,
  then `clear_value`, or use `obtain` as above, or a `local notation` for a type.
- `simp` normal forms that stop later lemmas: `map_pow` turns `C (a^2)` into `C a ^ 2`
  (`derivative_C`, `coeff_C` then fail — apply them in `simp only` first); `Fin.natAdd` becomes
  `addNat` (`Fin.append_right` stops firing); `toRingHom` is not simp-normal. A `@[simp]` lemma
  whose LHS mentions `algebraMap` of a `RingHom.toAlgebra` never fires; a `@[simp]` unfolding lemma
  shadows the others for its head. `simpa` may re-simplify the goal past the hypothesis.
- `ext` descends too far: `Matrix _ _ R[X]` (three levels), ring homs into `ℝ⸨X⸩` (two); use
  `Matrix.ext fun i j ↦ ?_`, `RingHom.ext fun x ↦ ?_`. `congr 1` on `p.coeff d = q.coeff d` stops
  at `p.coeff = q.coeff` (`congr 2`).
- `{i | p i}` without a propagated `Finset` expected type is a **`Set`** (inside `⊆`, `#(…)`, either
  side of `have … = …`): ascribe both sides.

**Arithmetic and closing tactics**
- `lia` (never `omega`): `ℕ`/`ℤ` linear only — not `ℝ` (use `linarith`), not a product of two
  atoms (`(n - j) * p + p * j = n * p`, `a + b * c = 0 → a = -b * c`), not `Nat.div`/`Nat.mod`
  with a variable modulus (supply `Nat.div_add_mod`). With `ℕ → ℕ∞ → WithBot ℕ∞` casts finish
  with `norm_cast`, or `generalize` the atoms to naturals first.
- `linarith` parses products into monomials (supply `mul_nonneg …`); `nlinarith [f (by …)]` is a
  parse error (hoist the `by`). `positivity` cannot use `a ≠ 0` (`sq_pos_iff.2`) nor prove
  `¬ a < 0`, but reads `0 < atom` from context (such a `have` is not dead code).
- `field_simp`, `rw`, `congr 1` and `simp` sometimes close a goal, so the next `ring` reports "No
  goals"; a `ring` that only closes via `ring_nf` reports an *info* and the build succeeds.
  `field_simp` clears `(a i)⁻¹` only with `a i ≠ 0` in context. `linear_combination` cannot use
  `R ≠ 0` (multiply through, `mul_left_cancel₀`); read a coefficient off its residual.
- `add_le_add_left h a : _ + a ≤ _ + a`, `add_le_add_right h a : a + _ ≤ a + _` (Mathlib, root;
  Lean core's `Nat.`/`Int.` versions are the other way round). The wrong one has cost a `whnf`
  timeout.

**Timeouts, instances and error messages**
- Elaboration blows up on the size of terms in context, not on the tactic. Cures: introduce the
  term opaquely (`obtain`), name implicits (`charpoly_leftMulMatrix (R := …) (S := …)`), extract a
  lemma, keep a step as `by have := …; exact this` (the term form unifies eagerly). Heartbeats are
  per declaration: read the *first* timeout.
- Instance search does not unfold a `def` (restate with `inferInstanceAs` at the unfolded
  spelling, or make it an `abbrev`); a `have` whose type is a class is a local instance only under
  its own spelling; `‹Nonempty α›` is `assumption` (use `(inferInstance : …)`); a class-valued
  `def` needs `@[instance_reducible]`; an instance introduced in a proof is data (`let`, not
  `have`).
- An error inside `have h : _ := term` aborts the rest: "unsolved goals" at the `by` — read the
  first error. A `def` whose body fails is reported at each use as "Function expected". A missing
  import shows as a field error on the unfolded type (`Function.IsHermitian`) or an autoImplicit
  "Function expected at `Foo`".
- Linters: `show` → `change` (`linter.style.show`); `haveI`/`letI` on a `Prop` goal → `have`/`let`;
  `push_neg` → `push Not`; `Set.mem_setOf_eq` → `change` (or `Set.mem_ofPred_eq`); after a
  renaming `sed`, re-check the 100-column limit.
