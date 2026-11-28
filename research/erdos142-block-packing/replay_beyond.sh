#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 2 ]]; then
  echo 'Usage: bash replay_beyond.sh PINNED_FORMAL_CONJECTURES OPEN_MATH_AGENTS' >&2
  exit 2
fi
src=$(cd "$(dirname "$0")" && pwd)
fc=$(cd "$1" && pwd)
registry=$(cd "$2" && pwd)
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
if [[ $(git -C "$fc" rev-parse HEAD) != "$pin" ]]; then
  echo "Expected formal-conjectures at $pin" >&2
  exit 2
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp"/{modules,registry/{data,reductions,proofs,tools}}
cp "$registry/data/catalog.json" "$tmp/registry/data/"
cp "$registry"/tools/{check.sh,lint.py,oma_audit.lean} "$tmp/registry/tools/"
prefix=Erdos142.erdos_142.variants.lower.R2
parent="$prefix.H1.R1.H2.R2.H1.R1"
for suffix in '' .H1.R1 .H1.R1.H2.R2 .H1.R1.H2.R2.H1.R1 .H1.R1.H2.R2.H1.R1.H1.R2; do
  cp "$registry/reductions/$prefix$suffix.lean" "$tmp/registry/reductions/"
done
target="$parent.H2"
# The official checker takes a single file with the registered import first.
# The geometric lemmas and the local/global equivalence are elaborated here.
python3 - "$src" "$tmp/registry/proofs/$target.lean" "$parent" <<'PY'
from pathlib import Path
import sys
src, out = map(Path, sys.argv[1:3])
module = 'OMA.R_' + sys.argv[3].replace('.', '_')
parts = ['Erdos142BlockPacking', 'Erdos142BeyondRadix', 'Erdos142DyadicCovers', 'RegistryCover']
imports = ['import OMAReductions.' + module.removeprefix('OMA.')]
bodies = []
for name in parts:
    lines = (src / (name + '.lean')).read_text().splitlines()
    for line in lines:
        if line.startswith('import Mathlib') and line not in imports:
            imports.append(line)
    body = '\n'.join(line for line in lines if not line.startswith('import '))
    if bodies:
        body = body.replace('/-!', '/-')
    bodies.append(body)
adapter = f"""theorem OMA.solution : {module}.H2 := by
  intro N q S B cover valid
  exact Erdos142Packing.card_le_mul_maxCard_of_cover S B cover
    (fun i => (valid i).1) (fun i => (valid i).2)"""
out.write_text('\n'.join(imports) + '\n\n' + '\n\n'.join(bodies) + '\n\n' + adapter + '\n')
PY
(
  cd "$tmp/registry"
  status=0
  OMA_FC="$fc" bash tools/check.sh "proofs/$target.lean" "$tmp/verdict.json" || status=$?
  cat "$tmp/verdict.json"
  exit "$status"
)
cd "$fc"
lake build OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2
lake env bash -euo pipefail -c '
  src=$1
  out=$2
  export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
  for module in Erdos142BlockPacking Erdos142BeyondRadix Erdos142DyadicCovers RegistryCover RegistryHeavyShell; do
    lean -R "$src" -o "$out/$module.olean" "$src/$module.lean"
  done
  lean -R "$src" "$src/BeyondRadixAudit.lean"
  audit="$out/RegistryAudit.lean"
  {
    echo "import RegistryCover"
    echo "import RegistryHeavyShell"
    echo "/-! # Axiom audit for the registry applications -/"
    echo "#print axioms Erdos142Packing.registry_dense_cover_iff_shell_budget"
    echo "#print axioms Erdos142Packing.uncoverable_shell"
    echo "#print axioms Erdos142Packing.heavy_uncoverable_shell"
  } > "$audit"
  lean "$audit"
  for module in Erdos142BeyondRadix Erdos142DyadicCovers RegistryCover RegistryHeavyShell; do
    leanchecker --verbose "$module"
  done
' replay "$src" "$tmp/modules"
