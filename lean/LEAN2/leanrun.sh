#!/bin/bash
# usage: leanrun.sh /abs/path/file.lean   -- one Lean run, hard memory cap 7 GB, 20 min limit
cd <lake-project> || exit 2
exec systemd-run --user --scope --quiet -p MemoryMax=7G -p MemorySwapMax=0 \
  nice timeout 1200 lake env lean "$@"
