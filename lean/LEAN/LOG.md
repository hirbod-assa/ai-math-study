# Lean phase log (lead-only)

## 9 Dec 2026 — recompile of all existing jury Lean files
- Owner: "just lean check the proofs, if you did not. And also document them."
- Script: LEAN/recheck.sh (cd <lake-project> && lake env lean <file>, Lean v4.35.0 + Mathlib; scans source for sorry/admit/native_decide/axiom and logs for sorryAx). Logs: LEAN/recheck/*.log, summary LEAN/recheck/SUMMARY.tsv.
- Result: 52 of 53 files compile with exit 0, 0 errors, no forbidden constructs; every #print axioms output is [propext, Classical.choice, Quot.sound]. Some files have linter warnings only.
- The 53rd, H8team/L1/template.lean, is a code-generation template with @PLACEHOLDERS@ (instances are generated from it, e.g. H8team/LEAD2/final/K3RS.lean, K7RS.lean, which compile); its failure is expected and not a result.
- (SUMMARY.tsv shows errors=1 for H72team/L1/L1_C_summation.lean: false hit, the theorem is named L1C.error_bound; rc=0.)
- Next: map each Lean file to the CREDIT result it covers (triage LEANTRIAGE/triage.tsv), then Lean-prove uncovered proofs, easiest tiers first.

## 9 Dec 2026 — triage returned (LEANTRIAGE/REPORT.md saved verbatim; triage.tsv 208 rows, 8 columns, checked by lead)
- Tiers: T0 3, T1 16, T2 85, T3 40, T4 45, N/A 19. Negative (counterexample) rows: 75. Existing Lean covers parts of 27 rows; only F 6.12, 6.19, 6.24 fully.
- Positive model-refereed results: T2 51, T3 13, T4 30.
- Wave 1 (owner: proofs, not counterexamples): the 51 positive model-refereed T2 results. Helpers per BRIEF.md:
  LP-F (Part F, 14 items), LP-C (Part C, 14), LP-B1 (Part B WRA, 5), LP-B2 (Part B rational inattention, 9), LP-DEA (D 5, E 3, A 1).
- Later waves: T3 (13) then T4 (30, finite-space versions where meaningful); the 75 counterexample rows only if the owner asks.
- LP-DEA returned (REPORT.md saved verbatim). Lead: reran all 7 files (leadcheck/LP-DEA_*.log): rc=0, 0 errors, 37 #print axioms all standard; scanned source (only set_option maxHeartbeats, a time limit); hand-checked E522 counterexample. Entered in RECORD.md: 7 FULL, 2 NOT DONE (A 1.10, D 4.41). Finding: E Thm 5.22 printed multiplicity sentence lacks the referee's Pi_1^u >= 0.
- LP-C returned: lead rerun 4 files rc=0, 28 theorems standard axioms. 10 FULL, 3.12 FULL-with-Gini-hypothesis, 3.16 and 3.32(ii) SPECIALISED, 3.5/3.8/3.1 NOT DONE. No CREDIT error.
- LP-B1 returned: lead rerun 7 files rc=0, standard axioms; Thm 2.9 hypotheses checked against partB by hand. 5 FULL (2.11 minus parenthetical). No CREDIT error; several hypotheses shown unnecessary.
- LP-F returned: lead rerun 9 files rc=0, 86 theorems standard axioms. 11 FULL (6.8 specialised), 6.38 one direction, 6.27/6.36 NOT DONE. Findings checked by lead against H11-note: CREDIT transcription errors in Prop 6.5(c) range, Cor 6.34(2) missing conjugate, Ex 6.39 7/8 for 8/7 (note correct in all three); Remark 6.8 second claim needs n ≥ 4 (gap in note and CREDIT, n=3 degenerate).
- Owner said "correct" (9 Dec): CREDIT corrected per Lean findings. Backups *.bak9dec (partC/D/E/F.tex, main.tex, PartD/E/F.tex).
  partE Thm 5.22: multiplicity now "nondecreasing and nonnegative ... theta_min <= t <= theta_hat_2"; status notes the Lean check.
  partF Prop 6.5(c): range [-2/(n-2),1]. Remark 6.8: "If n >= 4, ..." + n=3 explanation; status text added.
  Cor 6.34(2): conjugate restored in three places. Ex 6.39: 7/8 -> 8/7 (three places) and "lambda v^- - v^+" -> "lambda conj(v^-) - v^+" (note l.1784; found by lead while checking).
  partD Prop 4.47(iii): "three states that events separate (three disjoint nonempty events)".
  Not changed (owner choice, not errors): E Prop 5.16 could drop concavity of f; no status labels changed to Lean-checked yet.
  Rebuilt: main.pdf 68 pp, PartD 16, PartE 11, PartF 14, all 0 errors, 0 undefined refs; copied to pdf/0-All..., Results-credited-to-us.pdf, pdf/D-, E-, F-*.pdf; dates 9 December 2026.
  Source note H11-note.tex l.635 still lacks n >= 4 in Remark null (internal note unchanged).
- LP-B2 returned (REPORT.md saved verbatim). Lead: reran 5 files (leadcheck/LP-B2_*.log): rc=0, 0 errors, all #print axioms standard, no forbidden constructs or set_option. Checked Lean definitions (Δ, S, Feasible, Optimal, Invariant, WeakInvariant, BehPairwise, ChoiceInv, BehStateDiff, ShannonUpToAffine, Separable) against partB l.125-127 and the statements of 2.14, 2.23, 2.25: match (invariance over interior priors). Entered in RECORD.md: 2.25 and 2.23 FULL (both also under weaker regularity); 2.14, 2.15, 2.19 SPECIALISED (C^1/C^2, interior; boundary step and existence of optima not formalised); 2.16, 2.17, 2.21, 2.22 NOT DONE. No CREDIT error found.
- Wave 1 complete.
