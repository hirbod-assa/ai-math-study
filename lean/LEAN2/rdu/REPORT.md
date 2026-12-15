FINAL REPORT, rdu (rank-dependent utility), Lean wave 2

Folder: <PROOF>/LEAN2/rdu/. Verdicts: progress.txt (30 lines, one per claim). All Lean runs went through leanrun.sh, one at a time. Sources are in src/, generators in gen/ and files.py, logs in logs/SUMMARY.out. Every deliverable file starts with a docstring giving the claim, the Lean definitions against the document, and any difference.

FINDINGS (none of them a refutation)
1. No claim of my list was shown FALSE and no statement needed an extra hypothesis. The one correction on the documents is rdu:wlattice, last sentence. Read literally, "there is no largest weighting g with {h : h <= g} inside W_u" is false: g = indicator of {1} has {h <= g} = {g} inside W_u. The proof in the text only shows that W_u has no largest element. I formalised it as "no weighting g with down-set in W_u is largest among all such weightings".
2. rdu:wlattice, maximal elements. Weightings are only constrained on [0,1], so for a real partial order the Lean statement uses the weightings set to 0 below 0 and 1 above 1 (class Wc). Zorn's lemma is used.
3. rdu:S9 (claimed, unrefereed) is confirmed: SF is k-WRA for k=8 (kernel certificate) with exact positive gap. All printed gaps of SA-SF, RA-RF and W3-W7 were re-computed by script and agree.
4. rdu:p9 (unrefereed): the example is correct. W is monotone, event-cautious and weight-cautious on the events of [0,1], and V(X)=V(Y)=1/5 > V((X+Y)/2)=sqrt(1/50).
5. rdu:wcex, wcex2, wcts: the printed exact numbers (84/2171, 5092/211225, 669/730, 212386/14917875, phi_u(21/25)=21/29, phi_u(22/25)=143/185, 27981/37555) are all confirmed in Lean.
6. Small generalisations: wcompact(b) holds for any finite G with KnotsIn (not only the knot set). wjumps does not need gamma_j >= 0. thmB(a) holds for any T containing Tmin or Tmax. The u in wunb/wthree only needs to be continuous and convex (strict monotonicity not used).

CLAIMS, as verdict, file, theorems, how the Lean statement differs. All files in rdu/ are named rdu<label>.lean unless stated.
FULL
- S8: rduS8.lean; SA.pair..SE.pair, kappa_S_ge_8, kappa_U_ge_8. The k-WRA half is now proved too, by a verified integer certificate (decide +kernel); the key lemma is an extremal-maximiser argument replacing polytope vertices. I=[0,1].
- S9: rduS9.lean; SF.pair, kappa_S_ge_9 (also no_universal_le_8). Same method.
- RS9: rduRS9.lean; RA.pair..RF.pair, kappa_RS_ge_9, kappa_U_ge_9.
- winst: rduwinst.lean (W3-W6, no_universal_le_6) and rduwinst7.lean (W7, no_universal_le_7). Both halves of every pair, 2k-1 pieces, k+1 jumps; split into two files to stay under the memory cap.
- smoothS: rdusmoothS.lean; kappa_S_ge_8_continuous. It is no longer conditional: bi-Lipschitz u and constant tail of h are checked on SA-SE, then LP-B1's smoothing_general is applied.
- smooth: rdusmoothPL.lean; smoothing_general_PL (step-weighting clause "piecewise linear"). Step form h(s)=sum[tau_j<=s]gamma_j, PL means a finite break-point set; moving average instead of the text's ramps. The rest of the theorem is LP-B1's smoothing/smoothing_general.
- wcex: rduwcex.lean; wcex1. Includes both phi_u values as infima, exact gap 84/2171 for h and phi_u, failure of the strong form.
- wcex2: rduwcex2.lean; wcex2, wcex3. Both instances with exact gaps and the four phi_u values.
- wthree: rduwthree.lean; wthree_a, wthree_a_compact, wthree_b. Vertex argument replaced by an extremal maximiser.
- wPL: rduwPL.lean; wPL, wPL_free. Knots as PLdata (positive slopes); at most n+2 values.
- mirror: rdumirror.lean; mirror_i, mirror_ii. Indexed (CREDIT) form with a weakly ordered vector, exact identities.
- wjumps: rduwjumps.lean; wjumps, step_reduction. All three statements.
- wcompact: rduwcompact.lean; wcompact_a, wcompact_b, wcompact_c, wstepk. (c) is stated as IsLeast of the finite candidate set.
- wunb: rduwunb.lean; wunb_above, wunb_below, wunb_formula_above, wunb_formula_below. Formulas for Ici a and Iic b.
- wlattice: rduwlattice.lean; wlattice (a<->b<->c<->d, two maximal elements via Zorn, no largest g). The finding above applies.
- wpieces: rduwpieces.lean; wpieces_a, wpieces_b, wpieces_convex_a, wpieces_convex_b. Slopes are 0-indexed (the document's sigma_1 is σ 0).
- whalf: rduwhalf.lean; whalf. Uses wcex2(a) for the failure of the strong form.
- wfam: rduwfam.lean; wfam_a, wfam_a_not_strong, wfam_b, wfam_b_not_strong. The t0 comes from a continuity argument, not an explicit value.
CONDITIONAL
- p9: rduP9.lean; Tconvex_of_ACconvex; Wc_empty, Wc_univ, Wc_mono, Wc_eventCautious, Wc_weightCautious; example_X, example_Y, example_mid, example_not_convex. The published fact "double-cautious => AC-convex" is a hypothesis (hAC); the example is fully checked (Choquet integral of simple acts by the layer-cake formula).
- wcts: rduwcts.lean. Unconditional: H1_props, H2_props, Hm_props (continuous strictly increasing weightings), gap_Hm, wcts_not_WRA, wcts_iii (any convex minorant psi has psi(6/7)<=27981/37555<h1(6/7)). Conditional on part (i), h1 and h2 in W_u (hypotheses hW1 hW2; the document's rational-cell computation is not formalised): wcts_ii_le, wcts_iii_cond.
SPECIALISED
- thmB: rduthmB.lean (namespace LPDEA.D448, lemA copied from LP-DEA); thmB_a, thmB_b, thmB_c. (b) and (c) only for a finite state space; weights are non-negative with mass 1; (a) for any T containing Tmin or Tmax. The infinite-Omega step is not formalised.
PARTIAL
- red: rdured.lean; red_vertex = Step 2 only (for fixed positive masses a maximiser of Gamma has all coordinates knots, or all but one knots and a knot mean). Missing: Step 1 (snapping levels to jump points), the set E_k and its finiteness.
- wmain: rduS9.lean; no_universal_le_8. Only k<=8, PL S-shaped utility on [0,1] (not C^1 on [0,23/20]).
- ev: rduev.lean; grid2, grid3, grid4. Only the inclusion Tmax u Tmin in AC on the three grids and the counts 0, 600, 4152 (kernel decide). The rank computations and capacity checks are not formalised.
- wR: rduwR.lean; wR_lower. Only phi_u >= chi_{sup/inf} for strictly increasing u on R with chord slopes (infimum sigma_ > 0, finite supremum); chord slopes stand in for one-sided derivatives. Missing: the reverse inequality (T->infinity), degenerate cases, convexity of phi.
- carry: rduthmB.lean; carry_c. Only part (c), only on a finite state space.
NOT-DONE
- inf: conditional theorem needing the transfer theorem, the splitting criterion and a certificate of about 10^5 leaves; no Lean beyond the explicit pairs.
- wopen, open1, open2: open questions, not claims.

WHAT IS LEFT AND WHY
- inf, wmain for all k (transfer theorem, splitting criterion, huge certificate); in the document too, k>=9 rests only on that certificate.
- red Step 1 and finiteness of E_k (Lottery has no extensional p-field, so finiteness needs a canonical encoding).
- carry (a), (b), (d): (b) needs the mixture-space theorem, (d) the published AC convexity theorem; all with an infinite state space.
- wcts (i): a degree-2 polynomial positivity check over many rational cells.
- wR: the window argument as T goes to infinity. thmB (b),(c) for infinite Omega (finite partitions plus density of simple acts).
