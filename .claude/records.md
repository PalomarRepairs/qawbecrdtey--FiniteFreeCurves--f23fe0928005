# Session records (`records/`)

Every session writes `records/YYYYMMDD_HHMMSS/summary.md`, timestamped with the UTC time of the
session's *first prompt* (the machine clock). It covers the prompt(s), what was attempted, what
compiled, open `sorry`s, dead ends and why they failed, and the Mathlib names searched for and
found or missing; each further prompt appends a "Follow-up prompt" section. Record failures as
carefully as successes: this is also an autoformalization experiment. Existing records are the
first place to look for a Mathlib name already confirmed or found missing.
