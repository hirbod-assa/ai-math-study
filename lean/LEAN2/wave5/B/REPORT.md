## Lean wave 5, group B (dep + rm): final report

**Findings first:** none of the claims I checked is false. The three statements reworded on 11 Dec now agree with the Lean results, so the three wording findings from wave 4 are closed:
- **dep:gauss:thm:** part (iii) now reads "0<a≤6.87e-9". `dep_gauss_zero_weight` (the case a=0 fails) is consistent with this, since a=0 is now excluded.
- **dep:mid:thm:** "regularly varying tail of index −1 (tail index 1)" agrees with `DepMid.splice_regular_variation` (G_H(ux)/G_H(x) → u^{-1}).
- **dep:point:lp:** "Every mean-zero f∈L^p admits … iff q≤p−1" is exactly the universal reading that was formalised. `lp_fail` proves the "only if" direction and the second clause in full; `zero_loss_refutes_pointwise_iff` only concerns the old per-f wording.

I re-read these three statements against the text but did not recompile their files. Everything else below was compiled by me.

**Check status:** every file in `<PROOF>/LEAN2/wave5/B/` compiles with exit 0 through leanrun.sh, using `LEAN_PATH=wave5/B/lib`. None contains sorry, native_decide, axiom or opaque, and every `#print axioms` gives only [propext, Classical.choice, Quot.sound]. `progress.txt` in that folder has one line per claim.

### Infrastructure built (compiled modules in `wave5/B/lib`)
1. **`AtomlessUniform.lean`:**
   - `exists_uniform`: every atomless probability space (EqAtomless.Atomless) carries a variable U with the uniform law on (0,1). It is built from nested dyadic labels obtained by Sierpinski division.
   - Also `exists_uniform_Ico`, `realise_atomless` (every law on a standard Borel space is realised on any atomless space) and `atomless_iff_uniform`.
   - This closes the gap codex2/A reported as "atomless ⇒ uniform not Lean-proved" (eq:ups:R3).
2. **`AtomlessFinite.lean`:** `exists_label`, `integral_label`, `measureReal_label`. Any finitely supported law is the law of a measurable label on an atomless space.
3. **`W1Comonotone.lean`:** `comonotone_W1`. For X=g(V), Y=h(V) with g, h non-decreasing, E|X−Y| = ∫|P(X≤x)−P(Y≤x)|dx. So comonotone couplings attain W1 in dep.tex's distribution-function form.
4. **`CdfTransform.lean`:**
   - `pit`: if F is continuous, F(Y) is uniform.
   - `quantile_monotoneOn`: the quantile function is non-decreasing on (0,1).
   - `exists_uniform_everywhere`: a uniform with values in (0,1) at every point.
   - `comonotone_W1_ae`: the a.e. version of the W1 identity.

Also copied unchanged into my folder: EqAtomless and EqUniformLaw (codex2/A), and dep_cxmin_strong, dep_mix_lim and rm_prud_ex (codex2/B).

### Per claim, old → new
- **dep:cxmin:strong: PARTIAL → PARTIAL.** Part (i) is now FULL on every atomless space, and part (ii) is SPECIALISED.
  - (i), `dep_cxmin_strong_atomless.lean`, theorems `DepStrongAtomless.coupling_admissible`, `coupling_lower`, `witnesses`, `no_cx_minimum`, `exact_gap_atomless`:
    - Couplings are measurable X₁, X₂, X₃ with law D.
    - Every coupling has E(S−28)₊ + E(S−30)₊ ≥ 1 and E(S−t)₊ ≥ m(t), on any probability space.
    - Witness couplings are realised on every atomless space.
    - There is no cx-minimum (stated for all convex φ), and the exact gap is 1/8.
  - (ii), `dep_cxmin_strong_ii.lean`, theorems `DepStrongII.no_cx_minimum_F`, `backward`, `forward`, `transfer`, `law_gD`:
    - Every F with finite mean, a continuous cdf and W1(F,D) < 1/48 has no cx-minimum on any atomless space.
    - Both cost-transfer directions are now proved, so the earlier cost-transfer hypothesis is gone.
    - Difference from the text: F with atoms is not covered, and the claim that the explicit example law has W1 < 1/48 is not computed.
- **dep:mix:lim: PARTIAL → PARTIAL**, with (i) now on every atomless space. File `dep_mix_lim_atomless.lean`, theorems `dep_bernoulli_W_atomless`, `dep_bernoulli_deficit_atomless`. W_n = ⌊np⌋ and Δ_n = np−⌊np⌋ on every atomless space; before, this held only on [0,1). Part (ii) is not done.
- **rm:prud:ex: PARTIAL → PARTIAL**, with (i) for p=2 and (iii) now FULL. File `rm_prud_ex_p2.lean`.
  - (i) for p=2, `RmPrudP2.rho2_S_consistent`: on any probability space and for 0≤c≤1, ρ_{2,c} is law-invariant, convex, monotone, cash-additive and ≤₃-consistent.
  - (iii), `RmPrudP2.rhoMin_props` and `rhoMin_empty_subdifferential`: the minimum is law-invariant, monotone, cash-additive and ≤₃-consistent. On every atomless space a simple X (five equally likely values) has an empty subdifferential.
  - Difference from the text: ≤₃ is used in the stop-loss form that the document states as equivalent, not in its utility definition, and L^∞ is modelled by bounded measurable representatives.
  - Together with codex2's (ii), only (i) for p>2 and the negative part of (i) remain.
- **dep:mix:weak: PARTIAL → PARTIAL.** I repaired codex3's unverified addition, two proof steps that did not compile. File `dep_mix_weak.lean`, new theorems `dep_mix_stopLoss` and `mixSurvival_antitone`: E(X−y)₊ = ∫_{(y,∞)} P(X>t) dt.
- **dep:gauss:thm, dep:mid:thm, dep:point:lp:** PARTIAL, unchanged; only the wording findings are closed (see Findings).
- **Unchanged from codex2/B:** rm:prud:main, rm:prud:reform, rm:prud:deg, rm:prud:reach, rm:pelve:thm, rm:wass:thm, rm:spec:thm, rm:pool:thm, rm:submod:thm, dep:mix:decr, dep:mix:S, dep:cxmin:weak, dep:cxmin:rest, dep:spread:thm, dep:par1:thm, dep:cross:thm, dep:point:thm.

### What is left and why
- **dep:cxmin:strong (ii) for F with atoms:** needs a uniform U with Y = Q_F(U) a.s. on an atomless space, which means a uniform inside each atom of F, glued over countably many atoms. AtomlessUniform applied to the conditioned measures is the right tool, but the gluing is a sizeable job.
- **rm:prud:ex (i) for p>2, the negative part for 1<p<2, and rm:prud:main, reform, deg, reach:** these rest on the subgradient characterisation, Theorem rm:prud:main (Gateaux derivatives on L^∞, quantile coupling, a path argument). None of that is formalised.
- **dep:point:lp (a):** needs the size-biased kernel construction (product measures, densities, Fubini over segments).
- **dep:mix (ii), decr, S:** need lower bounds through the dual and coupling constructions.
- **dep:cxmin:weak:** the base law has an atom plus uniform pieces, so its witness couplings are not finitely supported. The new W1 and quantile tools cover the stability half; the certificate couplings for that law are not built.
- **rm:wass, rm:pelve, dep:spread, dep:par1, dep:cross, dep:gauss:** need real-analysis asymptotics and interval certificates; there was no time for these this wave.

I edited only files in my own folder; codex2 and codex3 are untouched. The wip/ folder in codex3/B was empty. There are no .md files and no document edits.
