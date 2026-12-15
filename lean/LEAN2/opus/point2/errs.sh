#!/bin/bash
# usage: errs.sh file.out  -- print only error blocks (drop warnings)
awk '
/: warning:/ {p=0}
/: error/ {p=1; n=0}
/^exit=/ {print; p=0}
p { if (n<28) print | "cut -c1-330"; n++ }
' "$1"
