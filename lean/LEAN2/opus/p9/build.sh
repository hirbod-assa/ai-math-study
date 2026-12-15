#!/bin/bash
# With no arguments, rebuild all rdu:p9 modules from source in dependency order.
set -euo pipefail

D=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
RUN="$D/../../leanrun2.sh"
mkdir -p "$D/lib"

if (( $# == 0 )); then
  set -- rduP9 P9Choq P9Super P9Ex P9Lebesgue rdu_p9_full
fi

echo "== chain rdu:p9 $(date)" >> "$D/lib/build.log"
for module in "$@"; do
  started=$(date +%s)
  output="$D/lib/$module.out"
  status=0
  LEAN_PATH="$D/lib" "$RUN" --root="$D" -o "$D/lib/$module.olean" "$D/$module.lean" \
    > "$output" 2>&1 || status=$?
  echo "$module exit=$status t=$(( $(date +%s) - started ))s" | tee -a "$D/lib/build.log"
  if (( status != 0 )); then
    cat "$output"
    exit "$status"
  fi
  if grep -F 'depends on axioms' "$output"; then
    if grep -F 'depends on axioms' "$output" | grep -Eqv '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then
      exit 1
    fi
  fi
done
