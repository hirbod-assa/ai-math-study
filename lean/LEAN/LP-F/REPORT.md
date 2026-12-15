LP-F report: CREDIT Part F proofs checked in Lean

11 of the 14 items are Lean-checked in full. Cor 6.38 is checked in one direction only. Thm 6.27 and Prop 6.36 are not done. I found four disagreements with CREDIT; three are Lean-proved (list below).

Folder: <PROOF>/LEAN/LP-F/
Command for every file: `cd <lake-project> && lake env lean <abs path>`. All files below give exit 0, with logs in the matching .out files.
- No file contains sorry, admit, native_decide, axiom/opaque declarations or set_option tricks.
- Every `#print axioms` line gives exactly [propext, Classical.choice, Quot.sound].
- Each file compiles on its own.
- Shared definitions: PartF_Defs.lean (exit 0). It holds capacity, conj, game, Additive, IsProb/Simplex/pr, upper/choquet with choquet_eq_interval, Comonotonic/AntiComonotonic, PseudoConvex, Part/kk/Ss/Sc/msb/mcb/slope/icpt with inv_iff (eq:inv), AffineInProb, PT, ACConvex, ACSuperadditive. It is the reference copy: the result files copy these definitions rather than import them.
- wip/ holds only development copies; they are not results.

PER ITEM

1. Lemma 6.30 (mirror identity): FULL.
   - File: F630_Mirror.lean (exit 0, 11 axioms lines).
   - Theorems: LPF.Mirror.loss_exists_iff_gain_exists, gain_unique, loss_unique, mirror_identity, cons1_s, cons1_c, cons2_insensitivity, cons3_aversion_flips, cons4_iff, cons4_fifty_fifty, cons4_no_gain_aversion_with_loss_seeking.
   - It assumes only the parts of "P is a probability" that are used (values in [0,1], complement rule), and x ≥ 0. Both are weaker than CREDIT, so the result is more general.

2. Lemma 6.32 (pseudo-convex games are AC superadditive): FULL, for every finite S and every game (monotonicity not needed).
   - File: F632_PseudoConvexAC.lean (exit 0).
   - Theorems: LPF.pseudoConvex_AC_superadditive, acs_ordered, choquet_eq_interval.
   - The proof route differs from the note: a direct layer-cake / run argument instead of extreme rays. The header documents it.

3. Thm 6.23 (alpha-maxmin index formula, range [-1/2, 1]): FULL.
   - File: F623_AlphaMaxminIndex.lean (exit 0, 11 lines).
   - Theorems: LPF.T4a.item1_formula, item1_formula_d, item1_indep_a, d_nonneg, item2_lower, item2_upper, item3_Ct, item3_T, item3_eps, item3_all_values, item4.
   - Items (1), (2), (4) are proved for any nonempty C ⊆ Δ and any real a. Item (3) needs only examples, which are built on 3 states, as CREDIT does.

4. Prop 6.5: FULL, with a disagreement (a).
   - File: F605_Admissible.lean (exit 0, 11 lines). The header reference is now fixed to F601_Indices.lean and the file recompiled.
   - Theorems: LPF.Adm.capacity_iff, exists_c_iff, item_a, item_b_bound, item_b_attained_iff, item_b_formula, item_c_range, item_c_credit_interval_wrong, item_c_n3_counterexample, item_d, example_n4.

5. Remark 6.8: SPECIALISED.
   - The second claim is proved for n ≥ 4 (null_forces). An n = 3 counterexample shows that it fails at n = 3 (null_n3_counterexample); see disagreement (b).
   - The first claim (reduction to nonnull states) is NOT formalised.
   - File: F601_Indices.lean.

6. Thm 6.2: FULL, all n (T1c, formT1c_to_inv, T1c_unique; cases n ≥ 5 and n = 4). File: F601_Indices.lean.

7. Thm 6.1: FULL, all n (T1a, inv_to_affine, affine_to_inv, T1a_unique, T1a_n3_inv, T1a_n3_not_affine). File: F601_Indices.lean.

8. Thm 6.3: FULL, all n (T1b_ge5, T1b_eq4, T1b_eq4_values, T1b_eq4_unique). File: F601_Indices.lean (exit 0, 15 lines in total).

9. Thm 6.10 (duality): FULL, both directions of every equivalence.
   - File: F610_Duality.lean (exit 0, 6 lines).
   - Theorems: LPF.FB.FB_iff_bal (main), bal_iff_hom, FB_iff_hom, FB_iff_farkas. Pieces: FB_to_bal, hom_to_FB, FB_to_farkas, farkas_to_hom.
   - The note invokes LP strong duality. Here the hard direction (hom ⇒ FB) is proved by Hahn–Banach separation (geometric_hahn_banach_compact_closed) of the compact set {(P(E) − β(E))_E : P ∈ Δ} from the nonnegative orthant.

10. Cor 6.34: FULL, in the note's (corrected) wording; see disagreement (d).
    - File: F634_F638_ProspectAC.lean (exit 0, 21 lines).
    - (1) cor634_1.
    - (2) cor634_2_le, cor634_2_eq, cor634_2_pos, cor634_2_CEU, cor634_2_iff (both directions; the converse uses Lemma 6.32 plus PT_eq_choquet, i.e. V = C_{v+} when λ = 1 and v− = conj v+).
    - (3) cor634_3_eq, cor634_3_additive, cor634_3_SEU, cor634_3_point.
    - Supporting results, also Lean-checked: Thm 6.33(1)–(3) as nec_i, nec_ii, nec_iii_a, nec_iii_b, and a verbatim copy of Lemma 6.32.
    - Not formalised: the remark that (1) can fail without such an event (Examples D1, D2).

11. Cor 6.38: PARTIAL.
    - Lean-checked (same file): one_le_lamStar (Λ* ≥ 1); lamStar_eq_one_iff (Λ* = 1 iff v− = conj v+); lamStar_le_iff (λ ≥ Λ* iff (iii) holds in full); cor638_forward (AC superadditive ⇒ λ ≥ Λ*).
    - Λ* is defined in EReal with x/0 = +∞ and 0/0 = 0.
    - NOT DONE: the direction λ ≥ Λ* ⇒ AC superadditive. It is exactly Thm 6.35 (A)⇒(B), the fan / extreme-ray theorem, which is not formalised.

12. Prop 6.16 (robust flatness): FULL.
    - File: F616_Flatness.lean (exit 0, 6 lines).
    - Theorems: LPF.Flat.item_i (set equality), item_i_attained, item_ii, item_iii, example_count (62 interior events, exactly 53 with f/k ≤ 1/3 ≤ (f+q)/k, by decide), example_forced.
    - Blocks are any partition into nonempty blocks; CREDIT also needs no blocks of size ≥ 2.
    - Not formalised: that the other 9 events of the example are not forced.

13. Thm 6.27: NOT DONE. It needs support functions, Minkowski summands and compact convex sets in the simplex; out of time.

14. Prop 6.36 (ray enumeration): NOT DONE. It needs generated certificates.

DISAGREEMENTS WITH CREDIT
(a) Prop 6.5(c): CREDIT prints the range [−(n−2)/2, 1]; the correct range is [−2/(n−2), 1]. The two coincide only when n = 4.
   - Lean: item_c_range, item_c_credit_interval_wrong, item_c_n3_counterexample.
(b) Remark 6.8, second claim: it needs n ≥ 4. At n = 3, (c, s) = (−1/3, 1) is a counterexample.
   - Lean: null_n3_counterexample.
(c) Cor 6.34(2): the CREDIT source (partF.tex l.264) drops the conjugate macro \pFcj. It prints "v− ≤ v+", "v− = v+" and "AC convex iff v− = v+ and v+ pseudo-convex"; the note (l.1606–1628) has conj(v+).
   - The printed version is false. Lean: cor634_2_printed_false, with v+ = (|A|/2)^2 on 2 states, v− = conj v+, λ = 1: AC convex, positive singletons, but v−({0}) = 3/4 > 1/4 = v+({0}).
   - The conj version is what is proved.
(d) Example 6.39 (not my item, not Lean-checked): CREDIT prints λ = Λ* = 7/8 and a control at 7/8 − 1/100. The note has 8/7, and Λ* ≥ 1 always (Lean: one_le_lamStar). By hand, Λ* = max(6/7, 8/7, 1, 4/7, 8/7) = 8/7.

SUGGESTED NEXT STEPS
- Formalise Thm 6.35 (A)⇒(B); that completes Cor 6.38. The definitions in F634_F638_ProspectAC.lean (PT, two-valued act lemmas, PT_eq_choquet) and the run machinery of F632 are ready.
- Remark 6.8, first claim: transport a Finpartition to the subtype of nonnull states.
- Thm 6.27 and Prop 6.36: the latter needs exact LP certificates generated outside Lean and checked by decide or norm_num.
- Fix the CREDIT text at (a), (b), (c) and (d) above. That is a document change for the owner to approve; no documents were edited.
