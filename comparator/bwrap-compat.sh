#!/usr/bin/env bash
# A `bwrap` for `lake comparator` and `lake check` on systems without `/run/user`.
#
#   COMPARATOR_BWRAP=$PWD/comparator/bwrap-compat.sh lake comparator
#
# Lake 4.35.0 and 4.36.0 always cover `/run/user` (and the other paths they hide) with `--tmpfs`
# on top of a read-only bind of `/`. Where that directory does not exist (OpenRC without elogind, for
# instance), bwrap cannot create the mount point and stops with "Can't create file /run/user:
# Read-only file system". This script drops each `--tmpfs PATH` whose PATH does not exist on the
# host -- covering a missing directory hides nothing -- and passes every other argument through
# unchanged; on a system that has all the paths it changes nothing.
#
# Lake runs the sandbox as `env -i <this script> ...`, so PATH is unset here and bash falls back
# to its default search path to find the real bwrap.
bwrap=$(command -v bwrap) || { echo "bwrap-compat.sh: bwrap not found" >&2; exit 2; }
args=()
while (($#)); do
  if [[ $1 == --tmpfs && $# -ge 2 && ! -e $2 ]]; then shift 2; continue; fi
  args+=("$1"); shift
done
exec "$bwrap" "${args[@]}"
