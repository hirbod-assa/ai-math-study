#!/bin/bash
# Rebuild the ri2 lib chain and recompile every final file of ri2, rm, dep; report exit, errors, axioms.
B=<PROOF>/LEAN2
cd $B/ri2
rm -f lib/*.olean lib/*.ilean
for m in RiCore RiT1a RiLog; do echo -n "$m: "; wip/runlib.sh $m; done
for f in ri_T3bex ri_cdl ri_two; do echo -n "$f: "; wip/run.sh $B/ri2/$f.lean; done
for f in ri_T1a ri_T1d ri_two_gen ri_Hr; do echo -n "$f: "; wip/runm.sh $B/ri2/$f.lean; done
for f in rm/rm_pool_cex rm/rm_prud_ex dep/dep_point_lp; do echo -n "$f: "; $B/ri2/wip/run.sh $B/$f.lean; done
echo "--- forbidden:"; grep -nwE 'sorry|admit|native_decide|axiom|opaque' $B/ri2/*.lean $B/ri2/lib/*.lean $B/rm/*.lean $B/dep/*.lean
echo "--- non-standard axiom reports:"; grep -h "depends on axioms" $B/ri2/*.out $B/rm/*.out $B/dep/*.out | grep -v "\[propext, Classical.choice, Quot.sound\]"
echo "--- axiom reports:"; grep -h "depends on axioms" $B/ri2/*.out $B/rm/*.out $B/dep/*.out | wc -l
