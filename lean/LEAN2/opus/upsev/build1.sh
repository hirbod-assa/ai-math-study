#!/bin/bash
# Compile one local module through the shared-slot runner.
set -u
D=$(cd "$(dirname "$0")" && pwd)
L=$(cd "$D/../.." && pwd)
M=$1
export LEAN_PATH="$D/lib"
mkdir -p "$D/lib"
start=$(date +%s)
"$L/leanrun2.sh" --root="$D" -o "$D/lib/$M.olean" "$D/$M.lean" > "$D/lib/$M.out" 2>&1
status=$?
echo "$M exit=$status t=$(( $(date +%s)-start ))s" | tee -a "$D/lib/build.log"
head -n "${2:-60}" "$D/lib/$M.out"
exit "$status"
