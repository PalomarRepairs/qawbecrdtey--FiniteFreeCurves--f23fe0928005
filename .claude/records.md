# Session records (`records/`)

Every Claude Code session writes `records/YYYYMMDD_HHMMSS/` where the timestamp is the time the
session's *first prompt* was sent, in UTC (the machine clock; confirmed by the user). At minimum the
directory contains a `summary.md` covering: the prompt(s) given, what was attempted, what compiled,
open `sorry`s, dead ends and why they failed, and Mathlib lemmas that were searched for and found or
missing. Write it before ending the session, and update it if the session continues (append a
"Follow-up prompt" section per additional prompt). The point is to make the autoformalization
process reproducible and analysable, so record failures as carefully as successes. Existing records
are the first place to look for Mathlib names already confirmed or found missing.
