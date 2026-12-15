## eq helper (LEAN2): final report

All work is in `<PROOF>/LEAN2/eq/`. Resume state is in `progress.txt`, one line per claim. I did not touch `codex/`.

**Build.** The files form a module chain. Run `./run.sh base`, then `./run.sh tk`, then `./run.sh <file>`. The script uses `leanrun.sh` with the 7 GB cap and `LEAN_PATH=eq/lib`.
- `EqBase.lean` holds the shared definitions and lemmas: ρ_w, allocations, UPS, K, Pareto optimum, λ-optimal, jackpot, cavex, concave envelope, the γ and β sets, the two-level layer formula, layer-cake, ρ_w(Y) ≤ a + b·E Y, and cell partitions.
- `EqTK.lean` holds w_g. Its point enclosures are copied from the H12 team's `TK_points.lean`; the new part is the proof that w_g is strictly increasing.

**Check status.** The last full recompile of every file exited 0. There are no sorry, admit, native_decide, axiom or opaque. Every `#print axioms` lists only propext, Classical.choice and Quot.sound.

### Findings (statements Lean shows false)
- **eq:rdu:beta, integer reading is false.** The remark says the equivalence "holds for every n only with β_w = γ". For integer n this is wrong: with the instance w, β_w = 11/20 ≠ γ = 3/5 also satisfies "w = w̄ on [0,1/n] ⟺ n ≥ 1/β_w" for every n ≥ 1 (`integer_reading_false`). The real-threshold reading is true (`real_reading`). The document's status caution already says this, so the remark's own sentence is the only thing that needs rewording.
- Nothing else came out false.
  - **eq:ups:cav3c**: I checked the corrected 9–10 Dec text, and it holds.
  - **eq:ups:ev**: the "gap 7/60" is exact for λ = (1/3,1/3,1/3) (it equals 7/20 for λ = 1).
  - **eq:seek:cex**: the reduced-economy statement holds for every n, not only n ≤ 60.

### Per claim
- **ups:B1 — FULL** (`eq_ups_B1.lean`; `B1`, `midpoint_not_in_K`, `attain_left`, `attain_right`). Works on any probability space; attainability needs an event of probability 1/2, and non-membership needs no atomlessness.
- **ups:B2 — FULL** (`eq_ups_B2.lean`; `B2`, `mid_not_in_K`, `jackpot_left`, `jackpot_right`). X is any measurable variable with values in {1,2} and P(X=2) = 1/2.
- **ups:wT — FULL** (`eq_ups_wT.lean`; `J3_fails`, `h_one`, `perm_alloc`). h(1) = 1 is proved as a greatest element. Needs two disjoint events of probability 1/3.
- **ups:R3 — CONDITIONAL** (`eq_ups_R3.lean`; `w_eq_iff`, `sum_le`, `A0_utility`, `not_lamOpt`, `exists_PO_not_lamOpt`, `seven_fifteenths`).
  - Stronger than claimed: every allocation dominating 37/80·1 is not λ-optimal for any λ ∈ Δ₃.
  - 7/15·1 is in conv UPS and not in K.
  - The only hypothesis is the existence of a dominating Pareto optimum (the compactness lemma of the proofs).
- **ups:wT positive control, ups:ev — PARTIAL** (`eq_ups_ev.lean`; `upper`, `attained`, `h_third`, `gap`). The gap 7/60 is exact: V = 9/20 is attained on the 1/12 grid and h = 1/3. The runs on cavex w are numerical evidence and their instances are not listed, so they cannot be checked.
- **ups:C1 — PARTIAL** (`eq_ups_C1.lean`; `reduction`, `wC_cavex`, `wC_env`, `wC_gamma`, `C1_i`, `C1_ii`, `C1_iii_values`).
  - Parts (i) and (ii) are full; the "⊆" half of the reduction is proved on any space.
  - Part (iii): only the end values F(v1), F(v2) are checked. Not done: the 135-vertex enumeration, the reduction to F, the monotone-path step, and the w_g interpolants.
- **ups:D2 — FULL** (`eq_ups_D2.lean`; `two_agent_bound`, `utility`, `lamOpt`, `pareto`, `no_jackpot_dominates`, `not_jackpot`). The two-agent bound is proved directly, without appealing to ups:two.
- **ups:D8 — CONDITIONAL** (`eq_ups_D8.lean`, `EqTK.lean`; `alloc_utility`, `bounds`, `no_jackpot_dominates`, `dominating_not_jackpot`, `exists_PO_not_jackpot`, `EqTK.wTK_strictMono`).
  - New: w_g is strictly increasing, proved by the mean value theorem on log w_g.
  - Every allocation dominating U(Y) is not a jackpot; this needs no hypothesis.
  - Only the existence of a dominating Pareto optimum (compactness) is assumed.
- **ups:cav3c — FULL** (`eq_ups_cav3c.lean`; `w_cavex`, `env`, `gamma_half`, `alloc_utility`, `lamOpt`, `pareto`, `not_jackpot`, `maximisers`, `combination`, `caution`, `no_nested_realisation`). Uses a five-cell partition. "No nested realisation" is proved for any weights: no three nested partitions with those probabilities exist at all.
- **ups:mix — SPECIALISED** (`eq_ups_mix.lean`; `two_point`, `mixture_mem_UPS`).
  - The two-point part is proved for any n and any w, on spaces carrying a uniform U with values in [0,1); atomless spaces carry one.
  - "Three need not" is `EqUpsR3.seven_fifteenths`.
  - The last sentence is Theorem ups:hull and is not re-proved.
- **rdu:beta — REFUTED (integer reading) / FULL (instance and real reading)** (`eq_rdu_beta.lean`; `w_cavex`, `env`, `beta_fifth`, `gamma_three_fifths`, `contact_n`, `real_reading`, `integer_reading_false`, `beta_incompatible`).
- **rdu:w3 — FULL**, up from PARTIAL (`eq_rdu_w3.lean`; `w_strictMono`, `w_cavex`, `env`, `beta_val`, `gamma_val`, `equilibrium`, `beta_criterion_fails`, `gamma_criterion`). The equilibrium at Q = P is checked against every admissible Z.
- **rdu:beta0 — FULL** (`eq_rdu_beta0.lean`; `w_cavex`, `env`, `beta_zero`, `gamma_quarter`, `criterion_formula`, `constant_equilibrium`). Endowments may be any random variables with the stated means, which is stronger than constants.
- **rdu:tk — PARTIAL**, improved (`eq_rdu_tk.lean`, plus `eq_rdu_tk_brackets.lean`, a verbatim copy of the H12 bracket-sign file; `strictly_increasing`, `not_linear`, `n_le_7_fails_env`).
  - Now full: strict monotonicity (part of (i)), and (iii).
  - (iv): only the n ≤ 7 half.
  - Not done: strict concavity/convexity and uniqueness of p_i (needs the w'' identity and the 253-box covering), the envelope and β = γ in (ii), and the n ≥ 8 half.
- **rdu:cortk — CONDITIONAL** (`eq_rdu_cortk.lean`; `cortk`, `not_linear`). Two hypotheses: the rdu:gamma / cor(iii) criterion for w_g, and γ = β ∈ (0,1) from tk(ii). The "not linear near 0" input is proved.
- **layer:cex — PARTIAL** (`eq_layer_cex.lean`, `eq_layer_cex_two.lean`; `hs_inverseS`, `box2_*`, `box3_*`, `fails_n2`, `fails_n3`, `EqLayerCexTwo.identity` / `lower` / `attained` / `rho_g` / `g_closed`).
  - Part (i) is fully proved: the identity for every two-valued X, and the failure for a three-valued X (3/4 < 7/8) for n = 2 and n = 3.
    - The lower bound holds over all allocations on any space; equality needs enough randomness to split A and A^c.
  - Part (ii) is not done. It rests on a cited theorem for convex distortions, a randomisation, and a cosine example.
- **seek:cex — PARTIAL** (`eq_seek_cex.lean`; `reduced_utility`, `ua_ub_shape`, `no_eq`, `eq_two`, `eq_seven`, `characterisation`, `none_three`).
  - The reduced economy has an equilibrium iff n = 2 or 7 ∣ n, proved for all n ≥ 2.
  - Not done: the measure-theoretic reduction and lifting lemmas, the measure-theoretic hypotheses on U, and the two-agent three-outcome example (its 95-box certificate).
- **seek:w — NOT-DONE.** It needs a Kakutani / Gale–Nikaido–Debreu fixed-point theorem and Berge's maximum theorem, neither of which is in Mathlib, plus the ε→0 limit and the lifting lemma. A conditional version would assume essentially the whole existence step.
- **eu:ev — NOT-DONE.** The roughly 1,200 instances are described but never listed, so there is no exact instance to check.

### How the Lean statements differ from the document (applies throughout)
- **Allocations:** sums hold pointwise rather than almost surely. Nothing is lost, because changing a null set does not change any law.
- **Atomlessness:** replaced by explicit hypotheses that events of the needed probabilities exist (a measurable cell partition, or a uniform U).
- **Notation:** γ is the greatest element of its set and β the least element of its set, which matches the document's max and inf.

### What is left, and why
- The compactness lemma for UPS(x), behind R3 and D8: it needs weak compactness of laws and their realisability.
- The tk shape facts: the w'' identity and the box covering.
- C1(iii): the vertex enumeration of the hyperplane arrangement.
- layer:cex(ii): it rests on a cited theorem.
- The seek market-level lemmas and seek:w: they need fixed-point theorems missing from Mathlib, plus measure-theoretic lifting.

