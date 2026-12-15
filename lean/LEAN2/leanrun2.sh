#!/bin/bash
# usage: leanrun2.sh /abs/path/file.lean
# Runs leanrun.sh (7 GB cap) but only when one of two shared slots is free,
# so that at most TWO Lean compiles run at once across all workers.
# Exit 75 if no slot became free within about 40 minutes.
RUN=/tmp/leanslots
mkdir -p "$RUN"
for attempt in $(seq 1 80); do
  for s in 1 2; do
    flock -n -E 75 "$RUN/slot$s.lock" \
      <PROOF>/LEAN2/leanrun.sh "$@"
    rc=$?
    if [ "$rc" -ne 75 ]; then exit "$rc"; fi
  done
  sleep 30
done
exit 75
