# Lean record of CREDIT proofs (lead-maintained)

Toolchain: Lean v4.35.0 + Mathlib, project <lake-project>. Recheck command for any file F:
`cd <lake-project> && lake env lean F`. Lead rerun logs: PROOF/LEAN/leadcheck/.
Labels: FULL = the CREDIT statement as printed (or with a stated harmless reformulation) is a Lean theorem;
SPECIALISED = a narrower Lean statement (stated); NOT DONE. In every case the faithfulness of the Lean
definitions to the paper definitions is model-level, recorded per file in its docstring header.
Every theorem listed has #print axioms = [propext, Classical.choice, Quot.sound] (lead rerun).

## Previously existing files (recompiled 9 Dec; see LOG.md)
- F Prop 6.12, 6.19, 6.24: FULL (their statements are the arithmetic) — H11team/lean/H11Exact.lean.
- Partial coverage (arithmetic / deterministic steps only) of 24 further rows: see LEANTRIAGE/triage.tsv column lean_existing.

## Wave 1

### LP-DEA (report LP-DEA/REPORT.md; lead rerun 9 Dec: 7 files rc=0, 0 errors, 37 theorems, standard axioms)
| CREDIT | Status | File | Main theorems | Notes |
|---|---|---|---|---|
| D Lemma 4.48 | FULL (any finite Ω) | LP-DEA/D448_CauchyTmin.lean | lemmaA_Tmin, lemmaA_Tmin_additive, lemmaA_Tmax(_additive) | shift by -Σ|X| instead of min X |
| D Prop 4.47 | FULL | LP-DEA/D447_ClassComparison.lean | part_i, part_ii, part_iii_general, part_iii_fin3, part_iv_* | (iii) needs three states separable by measurable sets: implicit in CREDIT, should be stated |
| D Lemma 4.37 | FULL (different route) | LP-DEA/D437_LemmaS.lean | wbar_isLeast, lemmaS, lemmaS_W3, lemmaS_beta | minimal-slope argument instead of Carathéodory |
| D Lemma 4.2 | FULL | LP-DEA/D42_Transfer.lean | transfer | uses monotonicity of w (not wbar); hypothesis w(0)=0 unused |
| E Prop 5.16 | FULL, stronger | LP-DEA/E516_NoOverinsurance.lean | no_overinsurance, B7, B7_le_I0max, rho_formula, rho_mono | concavity of f NOT needed (any distortion); rho >= 0 allowed; o(eps) made exact; uses maxHeartbeats 4000000 (time limit only) |
| E Prop 5.20 | FULL (formal reading) | LP-DEA/E520_WhoServes.lean | cheaper_iff, served1/2_cond, wins1/2, psi_separation, tranches_* , same_base | "tranches" = split between reinsurers (referee reading); sentence on r_j interpretive |
| E Thm 5.22 | FULL main claim; multiplicity sentence FALSE as printed | LP-DEA/E522_LimitPricing.lean | Tstar_optimal, Piu_usc, argmax_exists, limit_pricing_SPNE, multiplicity_fixed, multiplicity_printed_false | printed statement omits Pi_1^u >= 0 (the referee's fix is in the status line but not in the statement); Lean counterexample D=1,g=1,f=2,r1=3/2,r2=9/5: (0,0) not SPNE (lead hand check: r1 wins at margin -1/2, deviating to 9/10 gives 0). Also proves max Pi_1^u >= 0, a step the note omits |
| A Thm 1.10 | NOT DONE | — | — | needs delay-ODE existence, Volterra comparison, quantile theory (days) |
| D Prop 4.41 | NOT DONE | — | — | needs certified interval arithmetic on rpow second derivatives |

Owner decisions raised: (1) CREDIT E Thm 5.22 statement should include Pi_1^u >= 0 (document change: owner OK needed);
(2) E Prop 5.16 could drop concavity of f; (3) D Prop 4.47(iii) should state the separability assumption.

### LP-C (report LP-C/REPORT.md; lead rerun 9 Dec: 4 files rc=0, 0 errors, 28 theorems, standard axioms; source scan clean)
| CREDIT | Status | File | Main theorems | Notes |
|---|---|---|---|---|
| C Lemma 3.28 | FULL | LP-C/LemmaA_3_28.lean | LPC.LemmaA.lemmaA | J any open order-connected set; hypothesis q0 ∈ (0,1) unused |
| C Thm 3.19 | FULL, stronger | LP-C/ChoquetCEU_3_19_to_3_23.lean | theoremE, pair_iff, FP_iff_real, CP_iff_real, chq_eq_marginal | arbitrary set functions; Hahn–Banach separation instead of Farkas; lotteries abstract, u with range of nonempty interior (all Lemma red uses) |
| C Cor 3.20 | FULL, stronger | same | corCP | arbitrary set functions |
| C Thm 3.21 | FULL | same | rigidity | assumes v(∅)=0, v(S)=1 (capacities) |
| C Thm 3.22 | FULL, stronger | same | twoIndividuals | |
| C Cor 3.23 | FULL, stronger | same | twoStatesTwoIndividuals | |
| C Prop 3.12 | FULL given the Gini formula as hypothesis | LP-C/Gini_3_12_3_16.lean | utilitarian_identity | hypothesis GiniRep: V(p)=E_p u+(c/2)E|u(Y)-u(Y')| (standard, not derived from the RDU definition) |
| C Prop 3.16 | SPECIALISED | same | EU_identity_impossible, four_needs_five, instanceD, minimality_i, exampleR | (i) RDU-society witness only; EU-society part (example S) not covered; Gini formula as hypothesis |
| C Thm 3.29 | FULL incl. side claims | LP-C/ExAnte_3_29_3_30_3_32.lean | comonotonic_iff, nec_two, twoVal2_sub, one_agent_not_enough | utility coordinates as in CREDIT |
| C Thm 3.30 | FULL (n ≥ 2) | same | anticomonotonic_iff, anti_nec, anti_suff_all | n ≥ 2 implicit in CREDIT, explicit in the note |
| C Prop 3.32 | (i) FULL; (ii) SPECIALISED (one instance) | same | degenerate_iff, nondecreasing_counterexample | F=min example, Dirac addendum, quantile/max families not covered |
| C Prop 3.5, Thm 3.8, Thm 3.1 | NOT DONE | — | — | not started (time) |

### LP-B1 (report LP-B1/REPORT.md; lead rerun 9 Dec: 7 files rc=0, 0 errors, standard axioms; source scan clean; lead faithfulness spot check of Thm 2.9 hypotheses vs partB l.75-76: match)
| CREDIT | Status | File | Main theorems | Notes |
|---|---|---|---|---|
| (definitions) | — | LP-B1/LPB1_Defs.lean | V_eq_credit, exists_enum, ofCredit, V_ofCredit | bridge: Lean V equals CREDIT's indexed RDU formula (partB l.17) |
| B Lemma 2.10 | FULL, stronger | LP-B1/LPB1_Lem2_10_Cut.lean | cut_lemma, cut_lemma_gap | any u, any c |
| B Lemma 2.8 | FULL | LP-B1/LPB1_Lem2_08_MergeSplit.lean | merge_lemma, split_lemma | (ii) needs no monotonicity of u, h |
| B Thm 2.7 | FULL, stronger | LP-B1/LPB1_Thm2_07_ConvexRegions.lean | thmA_a, thmA_b, thmA_WRA_iff | shape hypothesis on u not needed; pairwise convex move instead of polytope vertices |
| B Thm 2.9 | FULL | LP-B1/LPB1_Thm2_09_ThreeOutcomes.lean | thmB, thmB_3WRA, thmB_S, thmB_RS | |
| B Thm 2.11 | FULL except the parenthetical | LP-B1/LPB1_Thm2_11_Smoothing.lean | smoothing, smoothing_general, ramp_kWRA, hc_WRA | "piecewise linear if h is a step function" not covered; moving average instead of min-ramp; k-WRA of the constructed h' now Lean-checked (status line said "only sampled") |
(LPB1_All.lean = all of the above in one file, also compiles.)

### LP-B2 (report LP-B2/REPORT.md; lead rerun 9 Dec: 5 files rc=0, 0 errors, 36 #print axioms all standard; source scan clean, no set_option; lead faithfulness check against partB l.125-127 (UPS cost, (H), invariance) and the statements of 2.14, 2.23, 2.25: match. Common framework in every file: policies = finite (weight, posterior, action) families, feasible = Bayes plausible, optimal = feasible and value-maximal over all policies (posteriors may lie on the boundary); H strictly convex on the closed simplex; "C^k on the interior" = agrees on the open simplex with a C^k function on an open set. Invariance is quantified over interior priors, the reading under which P(a|i) is defined.)
| CREDIT | Status | File | Main theorems | Notes |
|---|---|---|---|---|
| B Thm 2.25 | FULL, stronger | LP-B2/T225_pairwise_state.lean | T225, T225_C1, T225_n3_beh | (i)⇔(ii) for n≥4 also under C^1 only (Sincov-type route); n=3: (i) for every strictly convex C^1 H, and the printed H = Σγ²+γ₁²γ₂²/10 is strictly convex, C^3, satisfies (i), not separable. The claimed n=4 example (status text) is not covered |
| B Thm 2.23 | FULL, stronger | LP-B2/T223_logit_shannon.lean | T223, T223_n2_beh, FLocal_of_choiceInv2 | (i)⇔(iii), "two-action problems suffice", (ii)⇔(iii) for n≥3, C^2; the n=2 sentence; the step (i₂)⇒(ii′) holds under C^1 (note uses C^2) |
| B Thm 2.14 | SPECIALISED | LP-B2/T214_one_pair.lean | T214, invariant_of_pairForm | C^1 instead of differentiable. Proved: (i)⇒(ii), (i′)⇒(ii), (ii)⇒(iii) on the open simplex, (iii) on the closed simplex ⇒(i), and (iii)⇒(i) without any regularity or convexity of H. Not covered: the boundary extension of (iii) (claimed, unrefereed in CREDIT), so (ii)⇒(i) is not closed; existence of optimal policies, so (i)⇒(i′) is not closed |
| B Thm 2.15 | SPECIALISED | LP-B2/T215_transitivity.lean | T215_beh_part1, T215_beh_part2 | C^2 instead of differentiable; on the open simplex. Common κ>0 and the D_ij, D_jk formulas FULL from the behavioural hypotheses; "{i,k} invariant" proved as its derivative form (needs the unrefereed boundary step for the behavioural form); entropy-on-classes formula on the open simplex |
| B Cor 2.19 | SPECIALISED; converse FULL | LP-B2/T219_connected_graph.lean | T219_beh, T219_path_beh, invariant_of_shannon | C^2, Shannon proved on the open simplex for any connected invariance graph; converse (Shannon ⇒ every pair invariant) with no regularity |
| B Prop 2.16, Thm 2.17 | NOT DONE | — | — | not attempted (time); 2.17's "if" half would follow from invariant_of_pairForm |
| B Thm 2.21, Prop 2.22 | NOT DONE | — | — | need merger / convex-order machinery over policies |
Wording point (not an error): "weakly invariant" must be read over nonempty action sets (with no action there is no policy); the Lean definition requires m ≥ 1.

### LP-F (report LP-F/REPORT.md; lead rerun 9 Dec: 9 files rc=0, 0 errors, 86 theorems, standard axioms; source scan clean; wip/ = dev copies, not results)
| CREDIT | Status | File | Main theorems | Notes |
|---|---|---|---|---|
| (definitions) | — | LP-F/PartF_Defs.lean | choquet_eq_interval, inv_iff | reference copy; result files copy it |
| F Lemma 6.30 | FULL, stronger | LP-F/F630_Mirror.lean | mirror_identity, loss/gain_exists_iff, gain/loss_unique, cons1-cons4 | uses only the parts of "probability" needed |
| F Lemma 6.32 | FULL, stronger | LP-F/F632_PseudoConvexAC.lean | pseudoConvex_AC_superadditive, acs_ordered | any finite S, any game; layer-cake route instead of extreme rays |
| F Thm 6.23 | FULL | LP-F/F623_AlphaMaxminIndex.lean | item1_formula(_d), item1_indep_a, item2_lower/upper, item3_*, item4 | (1),(2),(4) any nonempty C ⊆ Δ, any a |
| F Prop 6.5 | FULL; item (c) WRONG AS PRINTED | LP-F/F605_Admissible.lean | capacity_iff, exists_c_iff, item_a, item_b_*, item_c_range, item_c_credit_interval_wrong, item_c_n3_counterexample, item_d, example_n4 | correct range of a_ins is [-2/(n-2),1] (note l.518 has it right); CREDIT prints [-(n-2)/2,1]: transcription error, equal only at n=4 (lead hand check: 1-s with s ≤ n/(n-2)) |
| F Thm 6.1 | FULL, all n | LP-F/F601_Indices.lean | T1a, inv_to_affine, affine_to_inv, T1a_unique, T1a_n3_* | |
| F Thm 6.2 | FULL, all n | same | T1c, formT1c_to_inv, T1c_unique | |
| F Thm 6.3 | FULL, all n | same | T1b_ge5, T1b_eq4, T1b_eq4_values, T1b_eq4_unique | |
| F Remark 6.8 | SPECIALISED; second claim needs n ≥ 4 | same | null_forces (n ≥ 4), null_n3_counterexample | first claim (reduction to nonnull states) not formalised. Gap in note l.635 too: its argument uses Thm 6.1 (n ≥ 4); at n=3 only one partition, invariance trivial (lead check) |
| F Thm 6.10 | FULL, both directions | LP-F/F610_Duality.lean | FB_iff_bal, bal_iff_hom, FB_iff_hom, FB_iff_farkas | Hahn–Banach separation instead of LP strong duality |
| F Cor 6.34 | FULL (note wording); (2) WRONG AS PRINTED in CREDIT | LP-F/F634_F638_ProspectAC.lean | cor634_1, cor634_2_*, cor634_3_*, cor634_2_printed_false; also Thm 6.33(1)-(3) nec_* | CREDIT partF l.264 drops the conjugate: prints v^- ≤ v^+, v^- = v^+; note l.1611-1617 has conj(v^+) (lead check). Lean counterexample to the printed form: 2 states, v^+=(|A|/2)^2, v^- = conj v^+, λ=1. Examples D1, D2 remark not formalised |
| F Cor 6.38 | PARTIAL (one direction) | same | one_le_lamStar, lamStar_eq_one_iff, lamStar_le_iff, cor638_forward | λ ≥ Λ* ⇒ AC superadditive NOT done (= Thm 6.35 (A)⇒(B)) |
| F Prop 6.16 | FULL | LP-F/F616_Flatness.lean | item_i, item_i_attained, item_ii, item_iii, example_count, example_forced | "other 9 events not forced" not formalised |
| F Thm 6.27 | NOT DONE | — | — | support functions / Minkowski summands |
| F Prop 6.36 | NOT DONE | — | — | needs generated certificates |
Also from LP-F (not its item): F Example 6.39 printed λ = Λ* = 7/8 and control 7/8 - 1/100; note l.1783-1787 has 8/7 and 8/7 - 1/100; Λ* ≥ 1 is Lean-proved (one_le_lamStar), so 7/8 is impossible: CREDIT transcription error (lead check).
