## Group A (eq, 36 claims): report

All work is in `<PROOF>/LEAN2/codex2/A/`. New lines are appended to `progress.txt` and marked "(checked)". Build outputs are in `lib/*.out` and `lib/build.log`.

### Recompile
I recompiled all 41 `.lean` files in the folder one at a time through `leanrun.sh`, building the modules into `lib/` first.
- **Result:** every file exits 0 except `eq_ups_R3.lean`. Codex's new `w_not_cavex` there had 3 errors and used `sorryAx`. I repaired the proof; the file now exits 0.
- **Forbidden constructs:** none of sorry, admit, native_decide, axiom or opaque.
- **Axioms:** every `#print axioms` gives only [propext, Classical.choice, Quot.sound].

### Flagged claims, checked against the current `APPROACH/claims/eq.tex`

**1. eq:rdu:sing (l.123) is false as written.**
- **Sentence at fault:** "In a pointwise model (random variables are functions, ξ_i≥0 everywhere, budget ∫Y dQ≤∫ξ_i dQ for an arbitrary probability Q on F, clearing almost surely)…". Nothing in it requires the endowments to add up to 1 everywhere, and the Setting section says statements hold almost surely.
- **Counterexample:** `EqRduSing.singular_price_counterexample` in `eq_rdu_sing.lean`. Take w = id, P = Lebesgue on (0,1] and Q = (P+δ_2)/2. Set ξ_i = Y_i = 1/2 off the point 2 and 0 at 2. This is a genuine equilibrium, and Q is not ≪ P.
- **Where the proof breaks:** step (ii) of the written proof uses 1 = ∫Σξ_i dQ, which needs endowment clearing Q-almost surely.
- **Corrected statement, now proved:** in the new file `eq_rdu_sing_fix.lean`, `EqRduSingFix.abs_continuous` proves Q ≪ P when Σξ_i = 1 everywhere. Demands still clear only P-a.s., Q is an arbitrary probability, and the hypotheses are atomless P, (W0), (Wε) and (N).
  - Case (iii) is proved without the density q_a.
  - The "hence Q=P" part still rests on eq:rdu:price, which is only PARTIAL.
- **Suggested wording:** "ξ_i≥0 and Σ_iξ_i=1 everywhere; demands clear almost surely".

**2. eq:rdu:gamma (l.139) has the same defect.**
- **Clause at fault:** in part (b), "every equilibrium has Q=P (also with arbitrary Q in the pointwise model)".
- **Counterexample:** `EqRduGamma.singular_large_endowment`, with β=γ=1/2, b=(3/4,1/4), P(ξ_1<1)>0 and Q=(P+δ_z)/2.
- **What I added in `eq_rdu_gamma.lean`:**
  - `utility_eq_rho` shows that Codex's weak-survival utility equals the document's ρ.
  - `lebesgue_instance` builds the counterexample on a concrete atomless space (Lebesgue measure on (0,1)).
- **Fix:** the same correction as for rdu:sing removes it.
- **Not affected:** eq:rdu:cortk's "no equilibrium at any price". My reasoning, not checked in Lean: effective budgets force the null-set endowments to be 0.

**3. eq:ups:dom (l.293) is resolved.**
- The 10 Dec wording restricts the "iff" to weights with every λ_j>0 and names λ=(1,0) explicitly, so Codex's counterexample (weights (1,0), m*=0) is now an allowed boundary case.
- No false statement remains. `positive_weights_iff` proves the iff for positive weights.

### Codex's CONDITIONAL verdicts: six should be PARTIAL
Reading the Lean statements, several CONDITIONAL lines assume the claim's own main step rather than a published theorem. Under BRIEF.md that makes them PARTIAL:
- **ups:stack:** the stacking construction itself is a hypothesis.
- **ups:centre:** the hypothesis `hdom` is the centre bound.
- **ups:aw:** the localised improvement step is assumed.
- **layer:main:** the increment and tail inequalities are assumed.
- **eu:T2a:** Brouwer is a legitimate hypothesis, but the continuity of f and g and the boundary condition are also inputs.
- **eu:T2b:** the `kakutani` hypothesis is a fixed-point statement tailored to the income correspondence, not Kakutani's theorem.

These stay CONDITIONAL because their hypotheses are other claims of the document: ups:Jn, ups:O1, ups:L, ups:env, rdu:cortk.

### Per claim: old → new verdict (file; theorems)
- **seek:cex:** PARTIAL → PARTIAL (`eq_seek_cex.lean`; reduced economy only).
- **seek:w:** NOT-DONE → NOT-DONE. Needs an excess-demand fixed-point theorem and Berge's theorem, neither in Mathlib.
- **eu:T2a, eu:T2b:** CONDITIONAL → PARTIAL (see above).
- **eu:S4:** SPECIALISED → **FULL-stronger** (`EqEuS4.equilibrium`; Codex's work, I checked the statement). It builds Q^λ, proves Q≪P, clearing, budgets and optimality including λ_i=0, and does not need ξ to be an allocation.
- **eu:ev:** NOT-DONE (the instances are not listed in the documents).
- **rdu:price:** PARTIAL. Needs the quantile transform on atomless spaces, i.e. constructing a uniform variable from atomlessness, and the cheapest-rearrangement lemma.
- **rdu:sing:** REFUTED as written (confirmed). Corrected statement Q≪P is **FULL** (`eq_rdu_sing_fix.lean`: `singular_support`, `shift_gain`, `abs_continuous`). Q=P is CONDITIONAL on rdu:price.
- **rdu:gamma:** REFUTED on the (b) clause (confirmed); overall PARTIAL.
  - **New:** part (a) is FULL-stronger in `eq_rdu_gamma_a.lean` (`EqRduGammaA.mean_bound`, `part_a`). It does not use continuity, β>0 or (W3), and includes the mean bound ρ_w(Z) ≤ w̄(b).
  - **Missing:** the main criterion in (b), and (c).
- **rdu:cor:** PARTIAL. Parts (i) and (ii) now hold for actual allocations; (iii) needs gamma (b).
- **rdu:beta:** REFUTED, unchanged. The document's caution already covers it.
- **rdu:tk:** PARTIAL. **rdu:cortk:** CONDITIONAL. **rdu:uniq:** PARTIAL, needs rdu:price.
- **ups:stack:** CONDITIONAL → PARTIAL. **ups:Jn:** CONDITIONAL. **ups:hull:** SPECIALISED. **ups:O1:** CONDITIONAL. **ups:red:** PARTIAL.
- **ups:centre, ups:aw:** CONDITIONAL → PARTIAL.
- **ups:dom:** REFUTED → **CONDITIONAL** on ups:centre. My new `EqUpsDom.dom_conditional` combines the centre bound with `cap_transfer` to give V ≤ h. The iff takes k≠0 as a hypothesis; I argued k≠0 by hand, not in Lean. Jackpot attainment is not formalised.
- **ups:L:** CONDITIONAL. **ups:half, ups:RA2, ups:two, ups:Q:** PARTIAL. **ups:env:** CONDITIONAL.
- **ups:R3:** CONDITIONAL → **FULL** (`EqUpsR3.R3_of_uniform` plus the earlier theorems). Codex's `EqConstantCompact.dominating_allocation` (compactness of laws on the simplex) and `EqUniformLaw.realise` discharge the compactness hypothesis.
- **ups:D8:** CONDITIONAL → **FULL** (`EqUpsD8.D8_of_uniform`), by the same compactness argument.
- **ups:mix:** SPECIALISED → CONDITIONAL. Its own content is FULL; the last sentence restates ups:hull.
- **ups:C1, ups:ev:** PARTIAL.
- **layer:main:** CONDITIONAL → PARTIAL. **layer:cex:** PARTIAL. **layer:nec:** SPECIALISED.

### One caveat behind the new FULL verdicts
R3, D8 and mix assume ER at constant wealth (a uniform variable U exists) rather than "P atomless". The document states the two are equivalent for constant X. Lean proves only that a uniform variable implies atomless, not the converse. Proving the converse would also open the way to rdu:price.

### What is left and why
- **No Mathlib support:** seek:w, eu:T2a and eu:T2b need fixed-point and closed-graph theory.
- **Atomless implies uniform, and quantile coupling:** rdu:price needs these, and rdu:sing (Q=P), rdu:gamma (b), rdu:uniq and rdu:cor (iii) depend on rdu:price.
- **Layer-cake and majorisation machinery:** needed for stack, centre, aw, two, RA2, Q, half and layer:main.
- **Not checkable:** eu:ev and the numerical part of ups:ev, because the instance data are not given in the documents.

