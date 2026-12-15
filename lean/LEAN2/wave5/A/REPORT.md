## Group A, Lean wave 5: final report

All work is in `<PROOF>/LEAN2/wave5/A/`. Modules are built into `lib/` with `./build.sh <Module>`, which calls `leanrun.sh` with `LEAN_PATH=lib`. `progress.txt` has one line per claim, all marked "(checked)".

Every file below compiles with exit 0. None contains sorry, admit, native_decide, axiom or opaque, and every `#print axioms` gives only [propext, Classical.choice, Quot.sound].

### Findings
- **Lean found no false statement.**
- **eq:rdu:sing and eq:rdu:gamma (corrected 11 Dec) are now proved as written.** The wave-4 REFUTED flags applied only to the old wording. With "Σξ_i = 1 everywhere", the current text is correct:
  - rdu:sing gives Q≪P and Q=P.
  - The "(also with arbitrary Q in the pointwise model)" clause of rdu:gamma (b) holds.
- **Two hypotheses turn out to be unnecessary:**
  - rdu:gamma does not need continuity of w, and its "agent 1 has the largest mean" assumption is not needed.
  - rdu:gamma (W0) follows from (W3_γ) alone, without the β-argument of the document's Step 0.
  - rdu:cor (iii) does not need the H-RDU condition γ ≥ 1/n.

### Infrastructure built
1. **`EqQuantile.lean`**
   - `exists_coupling`: an atomless P carries a uniform V comonotone with any measurable q. "Comonotone" here means: for each a in (0,1) there is a threshold c with q ≤ c on {V<a} and q ≥ c on {V>a}.
   - `exists_uniform`: atomless implies a uniform variable exists.
   - `quantile_transform`: the document's Lemma eqP:rdu:unif, q = F_q⁻¹(V) a.s.
   - The construction differs from the written proof: it builds a nested dyadic family of "cheapest" events with `EqAtomless.divide`.
   - Group B built its own atomless⇒uniform module. I did not need it, since mine was already done and also provides the coupling.
2. **`EqCheapest.lean`**
   - `bathtub_eq`, `bathtub`.
   - `cost_efficient`: an optimal demand with P(Y<1)>0 satisfies, for all s,t, P(q>s,Y>t)=0 or P(q≤s,Y≤t)=0. This is the document's cheapest-rearrangement and cost-minimality lemmas.
   - `countermonotone`: the pointwise form of the same, outside a null set.
3. **`EqEnvelope.lean`**
   - Envelope facts and the supporting line.
   - `contact_convex`.
   - `contact_ae`: an optimal Y at price P touches w = w̄ = ℓ_b at S_Y(s) for almost every s. This replaces the document's right-continuity step, so no continuity of w is needed.

### Per claim: old → new verdict
- **rdu:price: PARTIAL → FULL.** File `eq_rdu_price_full.lean`, theorem `EqRduPriceFull.price`. Statement as in the document, with ξ a pointwise allocation (no loss, since Q≪P) and demands clearing a.s. The covariance step is done in an equivalent pointwise form.
- **rdu:sing: REFUTED (old wording) → FULL.** File `eq_rdu_sing_full.lean`, theorem `sing`. With Q an arbitrary probability, every equilibrium has Q≪P and Q=P.
- **rdu:uniq: PARTIAL → FULL.**
  - `eq_rdu_uniq_full.lean` (`uniq`): (Wε) holds with ε=1/n from w̄ ≥ id, and (N) follows from E ξ_i ≤ β_w < 1.
  - The counterexample `eq_rdu_uniq.lean` (`nonunique_price_example`) was recompiled.
  - Normalised to x=1.
- **rdu:gamma: PARTIAL / REFUTED flag → FULL-stronger.**
  - (a): wave-4 `EqRduGammaA.part_a`.
  - (b), price clause: `EqRduGammaBC.part_b_price`.
  - (b), criterion: `EqRduGammaCrit.crit_iff` (necessity `crit_nec`, sufficiency `crit_suff`) and `crit_nec_any_price` for an arbitrary price. `pstar_le_beta` gives p* ≤ β.
  - (c): `part_c_nec` and `part_c_suff`. "Q∼P" is written as mutual absolute continuity.
  - β(w) is encoded by its properties as the infimum (minimality plus approximation), and γ(w) by contact on [0,γ], (W3) and w̄ affine on [γ,1].
- **rdu:cor: PARTIAL → FULL.**
  - (iii): `eq_rdu_cor_iii.lean`, theorems `cor_iii` and `hyp_of_cavex`. It uses `D437_LemmaS.lean`, copied from `PROOF/LEAN/LP-DEA` (lemmaS, which was already Lean-FULL), with the document's β = sInf and γ = IsGreatest.
  - Normalised to x=1.
  - (i) and (ii) are from wave 4. The wave-4 caveat remains: (i) is stated with the identity-envelope formulation.
- **rdu:cortk: CONDITIONAL → CONDITIONAL, with weaker hypotheses.** File `eq_rdu_cortk_shape.lean`, theorem `cortk_of_shape`.
  - The wave-4 hypothesis `hcrit` (the whole criterion) is now proved.
  - The only remaining hypotheses are rdu:tk (i), that w_g is cavex, and rdu:tk (ii), that γ = β ∈ (0,1).
- **Not in the list, but improved:** ups:R3 and ups:D8 (`eq_ups_atomless.lean`, theorems `R3_of_atomless`, `D8_of_atomless`) now hold on every atomless P. This removes the wave-4 ER-for-atomless caveat. ups:mix's two-point part could get the same treatment; I have not done it.

### What is left and why
- **rdu:tk and through it rdu:cortk:** the sign of w″, the box covering and the uniqueness of the zero are still missing. This is analytic, interval-certified work.
- **ups:stack, centre, aw, two, RA2, Q, half, layer:main:** these still need layer-cake and majorisation machinery for distortion functionals. I did not start on them because the rdu chain took this session.
  - `EqEnvelope.contact_ae` and `EqCheapest` (rearrangement and bathtub) are reusable starting points.
- **seek:w, eu:T2a, eu:T2b:** still need fixed-point and closed-graph theory.
- **eu:ev and the numerical part of ups:ev:** cannot be checked, because the instance data are not in the documents.
- **The other claims in the list:** unchanged from wave 4.
