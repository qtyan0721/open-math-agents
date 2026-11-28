#!/usr/bin/env bash
set -eu
if [ "$#" -ne 1 ]; then
  echo 'Usage: bash replay.sh /path/to/pinned/formal-conjectures' >&2
  exit 2
fi
bundle_dir=$(cd "$(dirname "$0")" && pwd)
project_dir=$(cd "$1" && pwd)
work_dir=$(mktemp -d)
trap 'rm -rf -- "$work_dir"' EXIT
cd "$project_dir"
if [ "$(git rev-parse HEAD)" != 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]; then
  echo 'This replay targets formal-conjectures commit 9097e2f90e66.' >&2
  exit 2
fi
lake build 'FormalConjectures.ErdosProblems.«142»' \
  FormalConjecturesForMathlib.Combinatorics.AP.Basic \
  Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Order.Interval.Finset.Nat Mathlib.Tactic.Choose
lake env bash -eu -c '
  export LEAN_PATH="$2${LEAN_PATH:+:$LEAN_PATH}"
  lean -R "$1" -o "$2/Erdos142BlockPacking.olean" "$1/Erdos142BlockPacking.lean"
  lean -R "$1" "$1/Audit.lean"
  leanchecker --verbose Erdos142BlockPacking
' replay "$bundle_dir" "$work_dir"
