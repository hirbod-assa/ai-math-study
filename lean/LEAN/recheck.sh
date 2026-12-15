#!/bin/bash
# Recompile every existing .lean file in the jury and scan for forbidden constructs.
cd <lake-project>
out=<PROOF>/LEAN/recheck
mkdir -p $out
check() {
  f=<PROOF>/${1#./}
  tag=$(echo ${1#./} | tr '/' '_')
  timeout 1800 lake env lean "$f" > $out/$tag.log 2>&1; rc=$?
  bad=$(grep -nE '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b' "$f" | grep -v '^\s*--' | wc -l)
  sorryax=$(grep -c 'sorryAx' $out/$tag.log)
  warn=$(grep -c 'warning' $out/$tag.log); err=$(grep -c 'error' $out/$tag.log)
  printf "%s\trc=%s\terrors=%s\twarnings=%s\tforbidden_src=%s\tsorryAx_in_axioms=%s\n" "${1#./}" $rc $err $warn $bad $sorryax
}
export -f check; export out
cat <PROOF>/LEAN/existing_files.txt | xargs -P 4 -I{} bash -c 'check {}' | sort > $out/SUMMARY.tsv
echo DONE
