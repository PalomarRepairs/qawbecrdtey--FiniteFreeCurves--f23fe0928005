#!/usr/bin/env bash
# Run Comparator (https://github.com/leanprover/comparator) over this repository.
#
#   comparator/run.sh                              # the sixteen headline results, config.json
#   comparator/run.sh path/to/other.json           # any other configuration
#
# The two helper binaries are looked for under $COMPARATOR_TOOLS (default: a sibling
# `.comparator-tools/` directory next to the repository), and each can be overridden:
#
#   COMPARATOR_BIN         the `comparator` executable        (built with its own toolchain)
#   COMPARATOR_LEAN4EXPORT the `lean4export` executable       (must be built with Lean 4.34.1,
#                                                              this project's toolchain)
#   COMPARATOR_LANDRUN     the `landrun` sandbox              (falls back to the development
#                                                              shim, with a warning)
#
# See comparator/README.md for how to build them.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(dirname "$here")"
tools="${COMPARATOR_TOOLS:-$(dirname "$root")/.comparator-tools}"

config="${1:-$here/config.json}"
[[ -f "$config" ]] || { echo "run.sh: no such config: $config" >&2; exit 2; }
# The check above resolves a relative path against the caller's directory, but the run below
# happens after `cd "$root"`; make the path absolute so that both see the same file.
config="$(cd "$(dirname "$config")" && pwd)/$(basename "$config")"

bin="${COMPARATOR_BIN:-$tools/comparator/.lake/build/bin/comparator}"
export COMPARATOR_LEAN4EXPORT="${COMPARATOR_LEAN4EXPORT:-$tools/lean4export/.lake/build/bin/lean4export}"

missing=0
for exe in "$bin" "$COMPARATOR_LEAN4EXPORT"; do
  if [[ ! -x "$exe" ]]; then echo "run.sh: not executable: $exe" >&2; missing=1; fi
done
if (( missing )); then
  echo "run.sh: see comparator/README.md, section 'Building the two tools'." >&2
  exit 2
fi

if [[ -n "${COMPARATOR_LANDRUN:-}" ]]; then
  :
elif command -v landrun >/dev/null 2>&1; then
  export COMPARATOR_LANDRUN=landrun
else
  export COMPARATOR_LANDRUN="$tools/comparator/scripts/fake-landrun.sh"
  cat >&2 <<'WARN'
run.sh: landrun is not installed, falling back to comparator's development shim, which does
        NOT sandbox anything.  That is fine here -- Challenge.lean and Solution.lean are both
        files of this repository, so there is no adversarial solution to contain -- but it
        does mean the run gives the statement, axiom and kernel guarantees only, not the
        "a hostile Solution.lean could not have tampered with the check" one.
WARN
fi

echo "run.sh: config      $config"
echo "run.sh: comparator  $bin"
echo "run.sh: lean4export $COMPARATOR_LEAN4EXPORT"
echo "run.sh: landrun     $COMPARATOR_LANDRUN"
echo

cd "$root"
exec lake env "$bin" "$config"
