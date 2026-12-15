LP-C REPORT: Lean check of the CREDIT Part C positive results

**Outcome.** Lean checked 12 of the 14 listed items: 10 are FULL, Prop 3.12 is FULL with the Gini formula taken as a stated hypothesis, and Prop 3.16 is SPECIALISED. Not done: Prop 3.5, Thm 3.8 and Thm 3.1. No CREDIT statement or proof was found to be wrong.

All final files are in <PROOF>/LEAN/LP-C/. wip/ is empty.

- Every file has the BRIEF docstring header.
- No file contains sorry, admit, native_decide, axiom/opaque declarations or set_option tricks.
- Every `#print axioms` line prints exactly [propext, Classical.choice, Quot.sound].
- Each command below was run as `cd <lake-project> && lake env lean <abs path>` and exited with status 0. The output, including the command line and the exit line, is in the matching .out file. The output shows only deprecation and linter warnings.

== Item by item ==

1. **Lemma 3.28 (pC:lem:A, Lemma A): FULL**
   - File: LemmaA_3_28.lean (log LemmaA_3_28.out).
   - Theorem: LPC.LemmaA.lemmaA. J is any open, order-connected set. Conclusion: g is affine on J, and q = q0 if g is non-constant.
   - Axioms: lemmaA: [propext, Classical.choice, Quot.sound]. Exit 0.

2. **Cor 3.20, Thm 3.19, Thm 3.22, Cor 3.23, Thm 3.21 (CEU with a common taste): all FULL**
   - File: ChoquetCEU_3_19_to_3_23.lean (log .out).
   - Theorems:
     - LPC.Choquet.theoremE (3.19)
     - corCP (3.20)
     - rigidity (3.21)
     - twoIndividuals (3.22)
     - twoStatesTwoIndividuals (3.23)
     - pair_iff (the note's pair-by-pair form of Theorem E)
     - FP_iff_real and CP_iff_real (Lemma red)
     - chq_eq_marginal
   - Axioms: all 9 print [propext, Classical.choice, Quot.sound]. Exit 0.
   - 3.19, 3.20, 3.22 and 3.23 are proved for arbitrary set functions. 3.21 assumes v(∅)=0 and v(S)=1.
   - 3.19 uses Hahn–Banach separation (`geometric_hahn_banach_compact_closed`) instead of Farkas.
   - Acts take values in an abstract lottery type L with a utility u whose range has nonempty interior. This is all the note's Lemma red uses.

3. **Prop 3.16 (pC:prop:min): SPECIALISED (3.16(i): RDU society only; Gini formula as hypothesis)**
   - File: Gini_3_12_3_16.lean (log .out).
   - Theorems:
     - LPC.Gini.EU_identity_impossible (n ≤ 3)
     - four_needs_five (n = 4 needs |X| ≥ 5)
     - instanceD (the bound is attained at (4,5); this is the reduction behind Prop 3.13)
     - minimality_i (3.16(i), RDU-society witness)
     - exampleR (Prop 3.14(i))
     - line_metric (helper)
   - Axioms: all clean. Exit 0.
   - Not covered: the EU-society part of 3.16(i) (example S, Prop 3.14(ii)).

4. **Prop 3.12 (pC:prop:T3b): FULL, with the Gini formula as a stated hypothesis**
   - Same file. Theorem: LPC.Gini.utilitarian_identity. Axioms: clean.
   - Each agent's value functional must satisfy the standard Gini formula V(p) = E_p u + (c/2)E|u(Y)-u(Y')|. This is a stated hypothesis, `GiniRep`, as BRIEF rule 5 allows: the formula is a standard result that CREDIT does not claim as its own. It is not derived from the rank-dependent definition.

5. **Thm 3.29 (pC:thm:5a, comonotonic allocations): FULL, including both side claims**
   - File: ExAnte_3_29_3_30_3_32.lean (log ExAnte_3_29_3_30_3_32.out).
   - Theorems:
     - LPC.ExAnte.comonotonic_iff (the iff)
     - nec_two: necessity from two-valued comonotonic allocations with at most two non-constant agents.
     - twoVal2_sub: those allocations are comonotonic.
     - one_agent_not_enough: the exact counterexample F = v1·v2, with ex ante 1089/625 against ex post 9/5.
   - Uses lemmaB (the affine part of the note's Lemma B, proved by a different route) and a copy of Lemma A, LA.lemmaA.
   - Axioms: all clean. Exit 0.
   - The model is in utility coordinates Y_i = u_i(X_i), as in CREDIT. Each J_i is open, order-connected and nonempty, bounded or not. F is strictly increasing in each argument on B.

6. **Thm 3.30 (pC:thm:5b, anticomonotonic pairs): FULL, assuming n ≥ 2 (the note's standing assumption, note l.1231)**
   - Same file.
   - Theorem: LPC.ExAnte.anticomonotonic_iff. It proves the iff and the "then" part:
     - equality holds on all allocations;
     - each V_{w_i} equals the expectation under q_ω = w0(P{ω});
     - q ≥ 0 and Σq = 1.
   - Parts: anti_nec and anti_suff_all.
   - Axioms: clean. Exit 0.

7. **Prop 3.32 (pC:thm:5c, degenerate cases): (i) FULL; (ii) by one explicit instance**
   - Same file.
   - (i) degenerate_iff: assumes w0(P(E)) ∈ {0,1} for all E; (ND) is not assumed.
   - (ii) nondecreasing_counterexample:
     - Setup: K=2, P=(1/2,1/2), n=2, w0=w1=id, w2=t², J_i=ℝ, F(v)=v1, H(y)=y1.
     - Hypotheses that hold: (ND), and F is nondecreasing.
     - Equality holds on all allocations.
     - Yet w2 ≠ w0 on ran(P), and F has no representation c0 + Σ c_i v_i with all c_i > 0.
   - Axioms: clean. Exit 0.
   - Not covered: the F = min example, the Dirac addendum and the quantile/max weighting families of the note.

8. **Prop 3.5, Thm 3.8, Thm 3.1: NOT DONE.** Time went to the higher-priority items above. These are the heaviest items on the list and were not started.

== Disagreements with CREDIT ==

None of substance. Minor fidelity notes:
- **Lemma A:** the hypothesis q0 ∈ (0,1) is never used in the proof.
- **Thm 3.30:** it needs n ≥ 2, which CREDIT leaves implicit. The note states it in its setting.
- **Thms 3.19, 3.20, 3.22, 3.23:** they hold for arbitrary set functions, which is stronger than stated.

== Suggested next steps ==

1. Formalise Prop 3.5, Thm 3.8 and Thm 3.1.
2. Derive the Gini formula from the rank-dependent definition. This would remove the `GiniRep` hypothesis from 3.12 and 3.16.
3. Formalise example S (the EU-society part of 3.16(i)) by explicit Cramer's-rule arithmetic.
4. Prop 3.31 (self-conjugacy, Examples B1/B3) was not on the list but is a natural, mostly computational addition.
