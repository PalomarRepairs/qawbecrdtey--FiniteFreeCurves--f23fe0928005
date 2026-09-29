# Lean conventions enforced by `lakefile.toml`

- `weak.linter.mathlibStandardSet = true`: Mathlib's style linters run; fix every warning as an
  error (docstrings on `def`/`theorem`, line length 100, …). Only `weak.linter.style.header` is
  off (no copyright header).
- `relaxedAutoImplicit = false`: only single-letter auto-bound implicits; declare variables.
- `maxSynthPendingDepth = 3`, `pp.unicode.fun = true`.
- **Arithmetic side goals: `lia`, never `omega`.** `lia` is core's `grind` restricted to linear
  integer arithmetic, the house tactic for every `ℕ`/`ℤ` side goal (truncated subtraction
  included). It documents the step as *only* arithmetic, and a later edit that changes the goal's
  character fails loudly. Use `grind` only for a solver `lia` lacks (case splits, congruence
  closure, e-matching) and say which in a comment; no goal in the library needs it so far.
