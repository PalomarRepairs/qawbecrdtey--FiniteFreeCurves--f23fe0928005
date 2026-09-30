# `formalization.yaml`

The project's self-report in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml)
standard, **v0.4** (added in `records/20260922_013530`, twenty-seventh follow-up). It states
provenance, intent, process and fidelity, and also things the repository can confirm — the
`sorry` count, the axioms, the headline results, the statement map — which the checker verifies,
so the file is code and goes stale the moment a rename forgets it.

```bash
python3 tools/check-formalization-yaml.py          # schema and static checks, under a second
python3 tools/check-formalization-yaml.py --lean   # also resolves every declaration in Lean
```

- Static mode validates against the **vendored** schema `tools/formalization-yaml/v0.4.schema.json`
  (upstream `99c678e`) with the script's own validator (no network, no `jsonschema`; a schema
  keyword it does not know is refused). It also checks `LICENSE` against `project.license`;
  `status.sorry_count` against `sorry` terms in every tracked or new `.lean` file (comments and
  strings stripped, `comparator/Challenge.lean` exempt); each main result against its `file`, its
  `comparator_theorem` against `comparator/config.json` and `Solution.lean`, and every config
  theorem against the main results; each alignment declaration against its `module`; and every
  `\decl{…}`/`\lean{…}` of the book's statement map (the two tables of Appendix A, generated
  from `alignment` by `papers/tools/gen-statement-map.py`) against `alignment`.
- `--lean` runs `lake env lean` on a generated file importing the five libraries (seconds; it reads
  whatever is built, so **build first**): every named declaration exists in its stated file, each
  main result's axioms are exactly the stated ones, and `status.axioms` covers them all.
- The script was mutation-tested when written (wrong counts, renamed/moved declarations, swapped
  theorems, missing coverage, understated axioms, a real `sorry` in an untracked file were caught;
  a `sorry` in a comment or string was not flagged).

**Rules**
- A change to anything the file states updates it in the same session: renaming, moving, adding
  or removing a declaration named in `status.main_results` or `alignment`; `comparator/config.json`;
  the `sorry` count or axioms; the book's statement map (regenerate it); newly formalizing
  something marked `partial`/`not-formalized`; the license; the models or tools used (`automation`). The checker
  cannot see `automation`, `fidelity`, `sources`, `description`, `scope`: read them when a change
  touches them.
- The checker passes before a session ends, with `--lean` whenever Lean code changed; every code
  review runs it (`CLAUDE.md`).
- **User-owned fields**: `project.authors` stays `["Anonymous"]` until the user fills it in (never
  from git, the paper, records or email); `project.license` is `Apache-2.0` (`LICENSE` is the
  canonical text, appendix unfilled); the paper's `author_endorsement: participated` and
  `review.status: agent-reviewed` are the user's answers; `automation.spend_usd` is omitted as
  unknown — do not estimate it.
- Facts come from their source: the `automation` models are the `message.model` values of this
  project's transcripts in `~/.claude/projects/`, wall time from the first to the last transcript;
  `math.AG` is the paper's arXiv primary category; every name was resolved in Lean before being
  written.
- Extra keys the standard allows and the checker relies on: `result` and `comparator_theorem` on
  each main result; `lean` as a list and `module` as a string or list in `alignment`.
- A new standard version: vendor its schema beside the old one, extend `validate` for new
  keywords, bump `version` (the upstream dispatcher schema is not vendored).
