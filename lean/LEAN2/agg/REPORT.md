Lean wave 2, subject agg: complete. All 20 claims on my list have a verdict (19 FULL, 1 FULL-stronger). One part of agg:prop:hetero, its sharper form, is CONDITIONAL. The open items open1-4 were not claims. All 8 files compile under leanrun.sh, with no sorry, native_decide or axiom, and the printed axioms are only propext, Classical.choice, Quot.sound.

Folder: <PROOF>/LEAN2/agg/ (progress.txt has one line per claim).

FINDINGS
1. agg:thm:T1(a) is false at m=1, proved in AggT1.T1a_false_m1. Condition (R) is vacuous there, so PI and WP hold trivially, but w1=t and w0=t^2 admit no representation. The remark "(R) implies m>=n+2" presupposes m>=2. Fix: add m>=2 to the setting. This is an edge case only; the theorem holds as stated for m>=2.
2. agg:cor:T2c (claimed, unrefereed) is correct, including the endpoint step that removes continuity of u0.
3. The other "claimed, unrefereed" claims (prop:T2sharp, ex:binary, prop:mirror) are also confirmed. No other false statement or missing hypothesis was found, apart from the routine n>=1 or n>=2 noted below.

PER CLAIM (label: verdict; theorems; difference from the document)

agg-small-instances.lean
- ex:noR: FULL; AggSmall.NoR.noR.
- ex:mn1: FULL; AggSmall.Mn1.mn1; both signs of c0.
- ex:PIspan: FULL; AggSmall.PIspan.PIspan; includes spanning, failure of (R) and the exact WP pair.
- prop:T2sharp: FULL; AggSmall.T2sharp.part_i, part_ii_pareto, part_ii_not_mixture, part_ii_PI_fails; part (i) for any n.
- ex:binary: FULL; AggSmall.Binary.binary.
- prop:mirror: FULL-stronger; AggSmall.Mirror.mirror; w is an arbitrary function.

agg-quadratic.lean
- prop:T3b: FULL; AggQuad.meandiff, T3b; the mean-difference formula is now derived from the RDU definition.
- ex:D: FULL; AggQuad.exD; includes the strict rankings.
- ex:RS: FULL; AggQuad.RS_i, RS_ii; the supplement's Cramer formulas check out.
- prop:min: FULL; AggQuad.prop_min; both the RDU-society and EU-society witnesses.

agg-ceu-instances.lean
- ex:nonsuff: FULL; AggCEU.N1.nonsuff_i, N2.nonsuff_ii_convex, N3.nonsuff_ii_nonconvex.
- ex:D3: FULL; AggCEU.D3.exD3; all 36 certificates of the supplement verified.

agg-prop-hetero.lean
- prop:hetero: FULL as stated under (RMA) and (5); AggHetero.hetero. Lotteries are a convex set in a real vector space, v are arbitrary set functions, and nonconstancy of u_j is not needed.
- Its sharper form is CONDITIONAL; AggHetero.hetero_sharp_conditional takes the published implication CTPD -> (5) as an explicit hypothesis.

agg-exante.lean
- prop:selfconj: FULL; AggExAnte.selfconj_nec, selfconj_suff, instance_uniform, instance_seven; n>=2. The instance weights are step functions taking the supplement's values.
- thm:5c: FULL; LPC.ExAnte.degenerate_iff, nondecreasing_counterexample, AggExAnte.min_counterexample; the F=min example is one instance (2 states, 2 individuals).

agg-prop-kink.lean
- prop:kink: FULL; AggKink.kink_i, kink_ii.

agg-thm-T1.lean
- thm:T1: FULL for m>=2; AggT1.T1a, T1b, T1_unique, T1a_false_m1; (b) assumes n>=1.
- prop:PI: FULL for m>=2; AggT1.PI_i, PI_ii.

agg-thm-T2.lean
- thm:T2: FULL; AggT2.T2_a, T2_b; continuity of u0 is not used and (b) assumes n>=1. A lottery is a finite family of outcomes with probabilities, repetitions allowed.
- cor:T2c: FULL; AggT2.T2c_a, T2c_b; (b) assumes n>=1.

LEFT TO DO
Only the CTPD -> (5) implication behind the sharper form of prop:hetero. It is a published external theorem that I took as a hypothesis and did not formalise.

I edited no documents.
