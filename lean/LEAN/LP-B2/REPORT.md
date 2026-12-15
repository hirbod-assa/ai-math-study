LP-B2 FINAL REPORT (rational inattention results of CREDIT Part B)

Folder: <PROOF>/LEAN/LP-B2/ (development files are in wip/)

Check command for every file:
cd <lake-project> && lake env lean <PROOF>/LEAN/LP-B2/<file>.lean > <file>.out 2>&1; echo "exit=$?" >> <file>.out
All five final files return exit=0.
- None of them contains sorry, admit, native_decide, axiom or opaque declarations, or set_option tricks.
- The only messages are linter warnings: unused simp arguments, deprecated names such as dif_pos, and a haveI hint.
- Every #print axioms line below reads: [propext, Classical.choice, Quot.sound].
- Each file is self-contained (single file, Mathlib only), so they share a common block of infrastructure.

Shared behavioural framework (in every file; header field "Behavioural framework"):
- Policy: a finite family of (weight, posterior, action) triples. Posteriors may repeat with different actions, so mixed action rules are represented.
- Feasible means Bayes plausible. val is expected payoff minus the UPS cost K_H. Optimal means feasible and val-maximal.
- Pr, Pa and rev are P(a|w), P(a) and the revealed posterior. Action sets are Fin m.
- Proved:
  - foc: note lem:foc3(1), by two perturbations of an optimal policy.
  - foc_rev: one posterior per chosen action, equal to the revealed posterior, with u_a − F(γ^a) = θ.
  - tangent_optimal: lem:foc3(2) / L:real(a).
  - F_eq_partial_Hhat: F_w = ∂_w Ĥ.

=== Thm 2.25 (pairwise-state property): FULL ===
File: T225_pairwise_state.lean (.out, exit=0)
- T225: n ≥ 4, strictly convex on the closed simplex, C^3. BehPairwise H ↔ Separable H, i.e. (i) ⇔ (ii) in behavioural form.
- T225_C1: the same under C^1 only, which is stronger than CREDIT.
- T225_n3_beh: n = 3. Every strictly convex C^1 H satisfies (i). Hex = Σγ² + γ₁²γ₂²/10 is strictly convex, C^3, satisfies (i) and is not separable.
- Intermediate results: pairwise_of_beh, beh_of_pairwise, T225_core, sincov, separable_of_pairwise.
#print axioms (T225, T225_C1, T225_n3_beh, foc, tangent_optimal): all [propext, Classical.choice, Quot.sound].
Not covered: the claimed, unrefereed n = 4 example, which is not part of the statement.

=== Thm 2.23 (state-by-state logit rule): FULL ===
File: T223_logit_shannon.lean (.out, exit=0)
- T223: n ≥ 3, strictly convex, C^2. Three equivalences:
  - (∀m, ChoiceInv H m) ↔ ShannonUpToAffine H, i.e. (i) ⇔ (iii);
  - ChoiceInv H 2 ↔ ShannonUpToAffine H, i.e. two-action problems suffice;
  - BehStateDiff H ↔ ShannonUpToAffine H, i.e. (ii) ⇔ (iii).
- T223_n2_beh: n = 2. (i) for every action set and (ii) hold for every strictly convex C^1 H.
- Also: FLocal_of_choiceInv2 and choiceInv_of_FLocal (both C^1, n ≥ 2), FLocal_of_behDiff and behDiff_of_FLocal, T223_core, F_eq_partial_Hhat.
#print axioms (T223, T223_n2_beh, FLocal_of_choiceInv2, choiceInv_of_FLocal, FLocal_of_behDiff, behDiff_of_FLocal, T223_core, F_eq_partial_Hhat, foc, tangent_optimal): all [propext, Classical.choice, Quot.sound].
Not covered: Prop 2.24 / rem:Hr, which is not assigned.

=== Thm 2.14 (one invariant pair): SPECIALISED (interior form of (iii); (i) ⇒ (i') not covered) ===
File: T214_one_pair.lean (.out, exit=0)
- T214: strictly convex, C^1, i ≠ j. Four implications:
  - Invariant ⇒ RatioForm, i.e. (i) ⇒ (ii);
  - WeakInvariant ⇒ RatioForm, i.e. (i') ⇒ (ii);
  - RatioForm ⇒ PairForm on the open simplex with Φ strictly convex on (0,1);
  - PairForm on the closed simplex with Φ strictly convex on [0,1] ⇒ Invariant.
- invariant_of_pairForm: (iii) ⇒ (i) for any H, with no differentiability, as CREDIT says.
- Also: P_of_inv, P_of_winv, ratioForm_of_P (L:conn), pairForm_of_ratioForm.
#print axioms (T214, invariant_of_pairForm, ratioForm_of_P, P_of_inv, P_of_winv, pairForm_of_ratioForm, foc, tangent_optimal): all [propext, Classical.choice, Quot.sound].
Not covered:
- the boundary extension of (iii), which CREDIT marks claimed and unrefereed; so (ii) ⇒ (i) is not closed;
- existence of optimal policies (L:foc(i)), hence (i) ⇒ (i') and (iii) ⇒ (i').
Regularity is C^1 rather than mere differentiability (the note also uses C^1 in L:mono).

=== Thm 2.15 (transitivity; entropy on classes): SPECIALISED (C^2; interior; "{i,k} invariant" proved as its ratio form) ===
File: T215_transitivity.lean (.out, exit=0)
- T215_beh_part1: {i,j} and {j,k} Invariant (the behavioural hypotheses). Gives:
  - D_ij = κ log + c1 and D_jk = κ log + c2 with one κ > 0;
  - D_ik = κ log(x_i/x_k) + c1 + c2;
  - RatioForm and interior PairForm for {i,k}.
- T215_beh_part2: C with |C| ≥ 3 pairwise Invariant gives H = κ·entC + Σ b_w x_w + G_C(outside) on S.
- Analytic versions: T215_part1, T215_part2, logform_of_two_pairs (L:int, C^2), D_strictMono.
- Link to invariance: ratioForm_of_inv (and ratioForm_of_winv).
#print axioms (T215_beh_part1, T215_beh_part2, T215_part1, T215_part2, logform_of_two_pairs, D_strictMono, ratioForm_of_inv): all [propext, Classical.choice, Quot.sound].
Not covered:
- "{i,k} invariant" in behavioural form, which needs the unrefereed boundary step;
- the C^1 case of L:int (the note uses mollifiers);
- the boundary extension.

=== Cor 2.19 (connected invariance graph): SPECIALISED (C^2; Shannon proved on the open simplex). Converse FULL ===
File: T219_connected_graph.lean (.out, exit=0)
- T219_beh: any connected relation (via ReflTransGen) whose pairs are all Invariant gives ShannonUpToAffine on S.
- T219_path_beh: the {w, w+1} example.
- invariant_of_shannon: Shannon plus affine on the closed simplex makes every pair Invariant. No regularity is needed; it uses the binary-entropy Φ and invariant_of_pairForm.
- Analytic versions: T219_core, T219_path, ratioForm_of_shannon.
#print axioms (T219_beh, T219_path_beh, invariant_of_shannon, T219_core, T219_path, ratioForm_of_shannon): all [propext, Classical.choice, Quot.sound].

=== Not done ===
- Prop 2.16: the exact instance 32/53 vs 16/27 and the free two-state blocks. Not attempted for lack of time; its invariance half would follow from invariant_of_pairForm.
- Thm 2.17 (block structure): not attempted.
- Thm 2.21 (bounded menus) and Prop 2.22 (converse): not attempted. They need convex-order and merger machinery over policies. H9Exact was not extended.
- Existence of optimal policies (L:foc(i)): not formalised. Its absence is the reason (i) ⇒ (i') in 2.14 is missing.

=== Disagreements with CREDIT ===
No statement or proof was found to be wrong. Points of precision or strengthening:
1. 2.25 (i') ⇒ (ii) holds under C^1, not just C^3. Route: a Sincov-type equation, with no Hessian.
2. 2.23 (i₂) ⇒ (ii') holds under C^1 (the note uses C^2):
   - Step 2 is done with the IVT and no countability argument;
   - Step 3 is replaced by the choice c = x + x'.
   - (ii') ⇒ (i) holds in every dimension directly, without going through Shannon, because F_w increases strictly along rays to the vertex e_w.
3. 2.14 L:conn can be proved without L:mono, using the IVT on ratio level sets and a ratio-changing map.
   - (iii) ⇒ (i) needs no convexity or continuity of H at all; Φ strictly convex on [0,1] suffices.
4. Wording: "weakly invariant" must be read over nonempty action sets. With an empty action set no policy exists, so the condition would be impossible to satisfy. The Lean definition requires m ≥ 1. CREDIT should say "nonempty finite A".
5. "Problems with interior optimal posteriors" (2.23, 2.25) is formalised as "every optimal policy whose positive-weight posteriors are interior". This matches note line 1274.

=== Suggested next steps ===
1. Formalise L:foc(i), existence of optimal policies for continuous H. Reduce to one posterior per action by Jensen, then compactness. This closes 2.14 (i) ⇒ (i') and (iii) ⇒ (i').
2. Formalise the boundary step, interior (iii) ⇒ closed-simplex (iii) using continuity of H. It is unrefereed in CREDIT and would close 2.14 (ii) ⇒ (i) and 2.15 "{i,k} invariant".
3. Thm 2.17 / Prop 2.16 can reuse invariant_of_pairForm and pairForm_of_ratioForm.
4. The C^1 version of L:int (2.15/2.19) would need a mollifier argument.

