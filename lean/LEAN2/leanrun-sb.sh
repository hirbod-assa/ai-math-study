#!/bin/bash
# sandbox-friendly Lean run: Lean's own 7 GB memory limit (-M), one thread, 20 min limit
cd <lake-project> || exit 2
exec nice timeout 1200 lake env lean -j 1 -M 7000 "$@"
