#!/bin/bash
# usage: leadcheck.sh ROLE AGENTID  -> saves REPORT.md verbatim, scans and recompiles ROLE/*.lean
R=$1; A=$2; L=<PROOF>/LEAN; mkdir -p $L/leadcheck
/usr/bin/python3 - "$A" "$L/$R/REPORT.md" <<'PY'
import json,sys
p='<scratch>/%s.output'%sys.argv[1]
txt=None
for line in open(p):
    try: d=json.loads(line)
    except: continue
    m=d.get('message',{})
    if isinstance(m,dict) and isinstance(m.get('content'),list):
        for c in m['content']:
            if isinstance(c,dict) and c.get('type')=='tool_use' and c.get('name')=='SubagentHandback': txt=c['input']['message']
open(sys.argv[2],'w').write(txt+'\n'); print('report chars',len(txt))
PY
echo "wip: $(ls $L/$R/wip 2>/dev/null | wc -l) files"
echo "forbidden scan:"; grep -nE '\bsorry\b|\badmit\b|native_decide|^\s*(axiom|opaque)\b|set_option' $L/$R/*.lean
cd <lake-project>
for f in $L/$R/*.lean; do b=$(basename $f .lean); ( lake env lean $f > $L/leadcheck/${R}_$b.log 2>&1; rc=$?; lg=$L/leadcheck/${R}_$b.log
 echo "$b rc=$rc errors=$(grep -c ': error' $lg) thms=$(grep -c 'depends on axioms' $lg) nonstd=$(grep 'depends on axioms' $lg | grep -vc 'axioms: \[propext, Classical.choice, Quot.sound\]$') nodeps=$(grep -c 'does not depend on any axioms' $lg) sorryAx=$(grep -c sorryAx $lg)" ) & done; wait
