#!/bin/bash
# Rebuild from source. Pass a module name to resume with earlier oleans in lib/.
set -euo pipefail

D=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
R="$D/../../leanrun2.sh"
export LEAN_PATH="$D/lib"
mkdir -p "$D/lib"

modules=(EqBase EqAtomless LayerRoundA LayerRoundB LayerLimit LayerShape LayerPeel
  LayerLower LayerChain LayerSelect LayerUpper eq_layer_main_full NecBox NecConc
  NecKey NecInvS NecReal NecRandom eq_layer_nec_full)
first=${1:-${modules[0]}}
started=false
if [[ $# -eq 0 ]]; then
  : > "$D/lib/build.log"
fi

for module in "${modules[@]}"; do
  if [[ "$module" == "$first" ]]; then
    started=true
  fi
  if ! "$started"; then
    continue
  fi
  start=$SECONDS
  status=0
  "$R" --root="$D" -o "$D/lib/$module.olean" "$D/$module.lean" \
    > "$D/lib/$module.out" 2>&1 || status=$?
  echo "$module exit=$status t=$((SECONDS - start))s" | tee -a "$D/lib/build.log"
  if [[ "$status" -ne 0 ]]; then
    cat "$D/lib/$module.out"
    exit "$status"
  fi
done

if ! "$started"; then
  echo "Unknown starting module $first" >&2
  exit 2
fi
