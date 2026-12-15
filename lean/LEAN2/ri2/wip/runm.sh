#!/bin/bash
# usage: runm.sh /abs/file.lean -- compile a file that imports ri2/lib modules
export LEAN_PATH=<PROOF>/LEAN2/ri2/lib
exec <PROOF>/LEAN2/ri2/wip/run.sh "$@"
