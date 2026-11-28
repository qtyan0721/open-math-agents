#!/usr/bin/env bash
set -eu
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
  echo 'Usage: bash replay.sh /path/to/pinned/formal-conjectures [/path/to/open-math-agents]' >&2
  exit 2
fi
bundle_dir=$(cd "$(dirname "$0")" && pwd)
project_dir=$(cd "$1" && pwd)
work_dir=$(mktemp -d)
trap 'rm -rf -- "$work_dir"' EXIT
if [ "$#" -eq 2 ]; then
  {
    echo 'import Erdos142AllLengths'
    cat "$2/tools/oma_audit.lean"
    echo
    sed -n 's/^#print axioms \(.*\)$/#oma_axioms \1 skipping/p' "$bundle_dir/Audit.lean"
  } > "$work_dir/RegistryAudit.lean"
fi
cd "$project_dir"
if [ "$(git rev-parse HEAD)" != 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]; then
  echo 'This replay targets formal-conjectures commit 9097e2f90e66.' >&2
  exit 2
fi
lake build 'FormalConjectures.ErdosProblems.«142»' \
  FormalConjecturesForMathlib.Combinatorics.AP.Basic \
  Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Order.Interval.Finset.Nat Mathlib.Tactic.Choose \
  Mathlib.Tactic.Ring
lake env bash -eu -c '
  export LEAN_PATH="$2${LEAN_PATH:+:$LEAN_PATH}"
  lean -R "$1" -o "$2/Erdos142BlockPacking.olean" "$1/Erdos142BlockPacking.lean"
  lean -R "$1" -o "$2/Erdos142GeometricThresholds.olean" "$1/Erdos142GeometricThresholds.lean"
  lean -R "$1" -o "$2/Erdos142AllLengths.olean" "$1/Erdos142AllLengths.lean"
  lean -R "$1" "$1/Audit.lean"
  leanchecker --verbose Erdos142BlockPacking
  leanchecker --verbose Erdos142GeometricThresholds
  leanchecker --verbose Erdos142AllLengths
  if [ -f "$2/RegistryAudit.lean" ]; then
    lean "$2/RegistryAudit.lean"
  fi
' replay "$bundle_dir" "$work_dir"
