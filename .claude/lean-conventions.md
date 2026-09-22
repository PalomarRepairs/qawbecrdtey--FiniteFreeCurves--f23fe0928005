# Lean conventions enforced by `lakefile.toml`

- `weak.linter.mathlibStandardSet = true`: Mathlib's style linters run on this project. Treat
  linter warnings as errors to fix (docstrings on `def`/`theorem`, line length 100, no
  trailing `.` in names, etc.).
- `relaxedAutoImplicit = false`: only single-letter auto-bound implicits are allowed. Declare
  variables explicitly.
- `weak.linter.style.header = false`: the one Mathlib style linter that is off, since this is not
  a Mathlib file and carries no copyright header. Every other linter warning is still to be fixed.
- `maxSynthPendingDepth = 3`, `pp.unicode.fun = true`.

**Arithmetic side goals: `lia`, never `omega`.** `lia` is Lean core's thin wrapper around `grind`
with only the linear-integer-arithmetic solver enabled ("Please use `grind` instead if you need
additional capabilities" — `Init/Grind/Tactics.lean`). It is the house tactic for every `ℕ`/`ℤ`
side goal, truncated subtraction included. `omega` is not used in this project. Reach for `grind`
only when a goal needs a solver `lia` does not have — case splitting, congruence closure,
ematching — and say in a comment which one, because as of `records/20260914_082611` no goal in the
library needs it: every arithmetic side goal is `lia` (166 as of `records/20260917_145632`).
The point of the narrow tactic is that it documents the step as *only* arithmetic, and that a
later edit which changes the goal's character fails loudly instead of succeeding slowly.
