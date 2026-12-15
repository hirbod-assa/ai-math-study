Group B (dep, 14 claims; rm, 11 claims) is done. None of the three flagged statements is mathematically false. Two need a wording fix, and rm:wass:thm already agrees with Lean under its 10 Dec wording. All 25 .lean files in <PROOF>/LEAN2/codex2/B/ compile with exit 0, one run at a time through leanrun.sh. None uses sorry, axiom, native_decide or opaque, and every #print axioms gives only [propext, Classical.choice, Quot.sound] or a subset. Codex's "Baseline failed verification (exit 1)" lines were misread exit codes. I added one "(checked)" line per label at the end of progress.txt.

## Flagged claims, checked against the current text
- **dep:gauss:thm, wording only.** Part (iii) reads "$n=2$, $\rho\in[0.0003596,0.65]$, $a\le6.87\cdot10^{-9}$", with no lower bound on a. At a=0 the sum is just V_2, and P(V_2>t)=1/t exactly, so the strict inequality in (W) fails. Lean theorem: `dep_gauss_zero_weight`. But a=0 gives only one positive weight, so it is already outside (W)'s own hypothesis. Fix: "$0<a\le6.87\cdot10^{-9}$". The verdict stays PARTIAL, not REFUTED.
- **dep:mid:thm, wording (sign convention).** The text says the splice "gives a regularly varying tail of index $1$" (the supplement proof says the same). Lean shows G_H(ux)/G_H(x) → u^{-1} for every u>0, and that the ratio at u=2 does not tend to 2. Theorems: `DepMid.splice_regular_variation`, `DepMid.splice_index_at_two`. So the index is −1 in the signed convention dep.tex itself uses in dep:mix:decr ("index $-\beta$"). "Index 1" is right only as a tail index. Suggested text: "index $-1$ (tail index 1)". Verdict PARTIAL, not REFUTED.
- **rm:wass:thm, matches the new wording.** The 10 Dec text says G_ε's quantile function is the pointwise supremum of the ball's quantile functions, that G_ε is in general not in the ball, and that for Exp(λ) it is at infinite W1 distance. Lean confirms both parts:
  - `RMWass.no_largest_exp_ball`: no first-order-largest member exists in the W1 ball, for any rate and any radius > 0.
  - `RMWass.exp_quantile_identity_outside_ball`: the CDF difference between the envelope and the benchmark is not integrable.

  Codex's REFUTED applied only to the old wording ("the stochastically largest law in the ball"). Verdict PARTIAL. What I added for (a)–(c) is listed under rm:wass:thm below.
- **dep:point:lp, minor wording (not flagged, found on the way).** Read literally for each f, the "iff" is false: f=0 has g=g'=0 in every L^q (`DepPointLp.zero_loss_refutes_pointwise_iff`). The second clause makes the intended "for every f" reading clear.

## Per claim, old → new verdict
Every line below is now (checked); only where noted did I add Lean myself.

**dep**
- **dep:mix:weak:** PARTIAL → PARTIAL. `dep_mix_weak.lean`: `dep_mix_pointwise`, `_expectation`, `_supremum`, `_tail_sandwich`.
- **dep:mix:decr:** PARTIAL → PARTIAL. `dep_decr_balance`, `dep_decr_additive_of_ratio`.
- **dep:mix:S:** PARTIAL → PARTIAL. `dep_mix_S_squeeze`, only the limit step.
- **dep:mix:lim:** PARTIAL → PARTIAL. Part (i) is fully proved: W_n = ⌊np⌋ (`IsGreatest`) on the uniform space [0,1), with the upper bound on any probability space. Theorems: `dep_bernoulli_W`, `dep_bernoulli_coupling_optimal`, `dep_bernoulli_deficit_oscillation`. Part (ii) is not done.
- **dep:cxmin:weak:** PARTIAL → PARTIAL (certificate arithmetic only).
- **dep:cxmin:strong:** PARTIAL → PARTIAL, with part (i) now fully proved in the finite model. New theorems `DepStrong.no_cx_minimum` and `DepStrong.exact_gap`, in `dep_cxmin_strong.lean`:
  - No cx-minimum exists.
  - The stop-loss minimum m(t) is exact at every level.
  - The gap is exactly 1/8: a lower bound for every coupling, attained by the equal mixture of the two cyclic couplings.

  The difference from the text: couplings are modelled as monotone linear expectation functionals on the 6³ grid of atom triples, with uniform-marginal moments. Their realisation on an atomless space is not formalised. Part (ii) still assumes the cost-transfer step; the explicit perturbed law is unchecked.
- **dep:cxmin:rest:** PARTIAL → PARTIAL (abstract attainment, Lipschitz bound, closedness).
- **dep:spread:thm:** PARTIAL → PARTIAL (C(q) bounds; the example value given its closed forms).
- **dep:par1:thm:** PARTIAL → PARTIAL.
- **dep:gauss:thm:** REFUTED (Codex) → PARTIAL, with the wording note above.
- **dep:cross:thm:** PARTIAL → PARTIAL.
- **dep:mid:thm:** REFUTED (Codex) → PARTIAL. I added the real-variable steps of the proof in `dep_mid_thm.lean`:
  - bounds 1 ≤ xG(x) ≤ 9/8 (`xG_bounds`) and the doubling G(2x) = G(x)/2 (`Gcell_double`);
  - the Step 1 formulas and their sign (`step1_low`, `step1_high`);
  - at 384 the survival values and densities agree (`splice_join`), and G_H ≥ G (`splice_dominates`);
  - the Pareto-piece midpoint inequality for t ≥ 384 (`pareto_increment`, `splice_tail_midpoint`) and the deficit 313/393216 at 48 (`deficit_at_48`).

  The probabilistic steps (triangle areas, the doubling recurrence for laws, the event split) are not formalised.
- **dep:point:thm:** SPECIALISED → SPECIALISED.
- **dep:point:lp:** PARTIAL (Codex said REFUTED) → PARTIAL. The sharpness part (`lp_fail`) is fully proved; existence for q ≤ p−1 is not.

**rm**
- **rm:prud:main:** PARTIAL → PARTIAL.
- **rm:prud:reform:** PARTIAL → PARTIAL.
- **rm:prud:ex:** PARTIAL → PARTIAL. Part (ii) holds at every ES level and every expectile level in (½,1), by finite witnesses. Part (i) is done for c>1 and all p≥1, and (iii)'s empty subdifferential is done. Still open: the positive part of (i), its negative part for 0<c≤1 with 1<p<2, and consistency of the minimum in (iii).
- **rm:prud:deg:** SPECIALISED → SPECIALISED.
- **rm:prud:reach:** SPECIALISED → SPECIALISED.
- **rm:pelve:thm:** SPECIALISED → SPECIALISED.
- **rm:wass:thm:** REFUTED → PARTIAL. Files `rm_wass_thm.lean` and new `rm_wass_parts.lean`. New theorems:
  - `exp_defining_integral`: for Exp(1), ∫ (q + log(1−u))₊ over [1−s, 1] equals s(q − 1 − log(1/s)) + e^{−q}.
  - `exp_defining_equation_w`: that equation becomes s(w − 1 + e^{−w}) = ε.
  - `exp_r_log_bound`: r(y) = log y + O(1), with constant max(1 − log ε, log(2+ε)), for the root w ≥ 0.
  - `exists_delta` and `wass_a_of_U`: part (a) is CONDITIONAL on inequality (U) of Lemma rmP:wass:UL, with constant C ≥ 0. The sup bounds on R_a, R_b, R̂ are taken as hypotheses; they follow by hand from `exp_r_log_bound`.
  - For (b): `pow_sum_lt_one` and `pareto_exponent`.
  - For Step A of (c): `stepA_coeff_small` (Taylor coefficients 0,0,0,0,30,270,1470, and the closed form) and `stepA_coeff_pos` (a_n > 0 for n ≥ 8).
- **rm:spec:thm:** PARTIAL → PARTIAL.
- **rm:pool:thm:** SPECIALISED → SPECIALISED.
- **rm:pool:cex:** PARTIAL → FULL-stronger. Codex's result, which I checked for faithfulness. `RmPoolCex.pool_cex`, `g_not_representable` and `scenarioRisk_pooling_ciid` cover [S-PE] and [S-PM] for every scenario-wise conditionally i.i.d. sequence. It is stronger because the scenario measures may be any probability measures.
- **rm:submod:thm:** SPECIALISED → SPECIALISED.

## What is left and why
- **Not formalised, too large for this wave:** the measure-theoretic and probabilistic cores of the PARTIAL and SPECIALISED claims (coupling constructions, the convolution and law computations behind dep:mid, Gaussian-copula bounds, Lemma rmP:wass:UL), the subgradient theory of rm:prud, and the ergodic constructions in dep:point.
- **Rests on cited outside facts or computer certificates, not in Lean:** stable-law facts L1–L3 and the interval-arithmetic certificate for rm:wass (c); the certificates for dep:gauss (ii)–(iv).
- **No upgrade found cheaply:** dep:mix:lim (ii) needs a lower bound for Δ_n through the dual. rm:prud:ex (i) for 1<p<2 would need a violating pair that works for every such p, or Theorem rm:prud:main.

I edited only files in my folder. The originals of the two files I extended are saved in `codex2/B/wip/` (`dep_mid_thm.orig.lean`, `dep_cxmin_strong.orig.lean`).
