#!/usr/bin/env bash
# rebuilds opus/deg from source in dependency order (shared slots via leanrun2.sh)
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
L=$(cd "$D/../.." && pwd)
mkdir -p "$D/lib"
export LEAN_PATH="$D/lib:$L/opus/rm_main/lib"
for module in RmPrudExFull2 RmMainBasic RmMainDisc RmMainSep RmMainOnlyIf RmMainHconv RmMainGrid \
              RmMainStepA RmMainStepB RmMainPath RmMainReg RmMainIf \
              DegDD DegU DegOnlyIf DegPower DegDisc DegStep DegPath DegShift DegReg DegIf DegIf2 DegIf3 \
              DegSub DegCounter DegResult; do
  echo "Building $module"
  "$L/leanrun2.sh" --root="$D" -o "$D/lib/$module.olean" "$D/$module.lean" > "$D/lib/$module.out" 2>&1 \
    || { echo "FAILED $module"; cat "$D/lib/$module.out"; exit 1; }
done
echo "all modules built"
