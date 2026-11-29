#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then
  echo 'Usage: bash replay_palettes.sh PINNED_FORMAL_CONJECTURES' >&2
  exit 2
fi
src=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "$1" && pwd)
if [[ $(git -C "$fc" rev-parse HEAD) != 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]]; then
  echo 'Use the formal-conjectures revision pinned by the registry.' >&2
  exit 2
fi
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$fc"
# The parent reduction is installed by the registry checker (see ThreePalettes.md).
lake build OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2
lake env bash -euo pipefail -c '
  src=$1
  out=$2
  export LEAN_PATH="$out:$LEAN_PATH"
  for m in Erdos142BlockPacking Erdos142BeyondRadix Erdos142DyadicCovers ThreePalette PaletteWitness RegistryHeavyShell PaletteObstruction; do
    lean -R "$src" -o "$out/$m.olean" "$src/$m.lean"
  done
  lean -R "$src" "$src/PaletteAudit.lean"
  for m in ThreePalette PaletteWitness PaletteObstruction; do
    leanchecker --verbose "$m"
  done
' verify "$src" "$out"
