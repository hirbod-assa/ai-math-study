## Lean wave-2 report: rational inattention (ri2/), risk measures (rm/), dependence (dep/)

**Findings first:** Lean found no claim false and no missing hypothesis. Two results go beyond the brief:
- **Lemma riP:int (log form from two overlapping invariant pairs) is now proved under C^1.** The document proves it with mollifiers; the earlier Lean work had it only under C^2. The new proof uses a functional equation plus a linear ODE instead (`RiLog.logform_C1`). This is what lifts ri:T1d and ri:two to FULL.
- **Transitivity of invariance, the first part of ri:T1b, comes out as a step under (H)** (`RiT1d.inv_trans`). ri:T1b belongs to the other machine; I did not claim it, but it is now in Lean.

**Check status.** `ri2/wip/checkall.sh` rebuilds the module chain from source and recompiles every file. Last run: all 13 targets exit 0. That is the 3 modules (`ri2/lib/RiCore`, `RiT1a`, `RiLog`, built with `LEAN_PATH=ri2/lib`) and 10 claim files. There is no sorry, admit, native_decide, axiom or opaque. All 36 axiom reports are [propext, Classical.choice, Quot.sound]. `RiCore.lean` is a verbatim copy of `LEAN/LP-B2/T214_one_pair.lean` with three unused blocks removed.

### Rational inattention (PROOF/LEAN2/ri2/): all six claims FULL
- **ri:T1a: FULL** (was SPECIALISED). Proofs in `lib/RiT1a.lean`; `ri_T1a.lean` restates the result. Main theorems `RiT1a.T1a_full` and `T1a_iff`: (i)⇔(i′), (i)⇔(ii), (i)⇔(iii) under (H) exactly (continuous, strictly convex, differentiable only).
  - (iii) holds on the closed simplex with Φ continuous on [0,1].
  - (iii)⇒(i) holds for any H (`iii_imp_i_any`).
  - New pieces: differentiable + convex ⇒ C^1 (`ckOnS1_of_diff`), optimal policies exist (`exists_optimal`), and the boundary extension (`pairFormC_of_interior`).
  - Difference: "differentiable on the relative interior" is stated as "agrees on the open simplex with a function differentiable on an open set containing it", which is equivalent.
- **ri:T1d: FULL** (was SPECIALISED). File `ri_T1d.lean`; theorems `T1d_full`, `T1d_path`, `T1d_converse`.
  - Under (H) only (no C^2): a connected invariance graph gives H = κΣγlogγ + c·γ on the closed simplex, with κ > 0.
  - The converse needs no regularity.
- **ri:two: FULL.**
  - Exact instance, `ri_two.lean` (`two_instance`): (H) holds, the optimal policy is unique up to how atoms are listed, P(a|1) = 32/53 ≠ 16/27 = P(a|3), and {1,3} is not invariant.
  - General part, `ri_two_gen.lean` (`two_general`): (H) holds, {1,2} is invariant, and if Φ is not binary entropy plus affine, the class of state 1 is exactly {1,2}. G is modelled as a function on the face {γ₂ = 0} of the simplex, which is the simplex of cell masses. Differentiability of Φ and G suffices.
- **ri:Hr: FULL.** File `ri_Hr.lean`; theorem `Hr_prop`.
  - H_r is continuous and strictly convex on the closed simplex, and differentiable inside.
  - If r is not constant, H_r is not κ·Shannon + affine for any κ, for every n ≥ 2.
  - Interior optimal rule P(a|w) = α(a)e^{u/r_w}/Σ_b α(b)e^{u(b,w)/r_w} for every optimal policy whose posteriors are interior.
  - `Hr_weights_rule`: P(·|w) depends only on (u(·,w), α).
- **ri:T3bex: FULL.** File `ri_T3bex.lean`; theorem `T3bex`. H is strictly convex and not separable. Both tangent problems are built with optimal interior policies; the left sides are 63/128 and 317/640, so no k₁₂ exists.
- **ri:cdl: FULL.** File `ri_cdl.lean`; theorem `cdl`. For every prior in (0,1) the optimal posterior set is exactly (0,1), which is convex; T is strictly convex, real valued and not lower semicontinuous. Definitions are reused from `ri/ri_T4.lean`.

### Risk measures (PROOF/LEAN2/rm/)
- **rm:pool:cex: PARTIAL.** File `rm_pool_cex.lean`; theorem `pool_cex`.
  - Checked: g is an S-distortion function, satisfies (C*), and is componentwise concave and submodular.
  - Checked: g is not of the form "continuous + φ(face pattern)" (`g_not_representable`). This is the refutation of the conjecture.
  - Not checked: "ρ_g satisfies [S-PE] and [S-PM]". It rests on rm:pool:thm or the known concave–submodular result; pooled conditionally i.i.d. sequences and Choquet integrals are not formalised. The file checks the hypotheses of both routes.
- **rm:prud:ex: PARTIAL.** File `rm_prud_ex.lean`, on finite laws only; going from finite laws to the atomless space is not formalised.
  - Checked, part (i): for c > 1 and every p ≥ 1, ρ_{p,c} is not ≤₃-consistent (`rho_pc_not_consistent_c_gt_one`).
  - Checked, part (iii): the exact values, and an empty subdifferential at a simple X (`iii_empty_subdifferential`).
  - Already checked earlier: the ES_{1/2} violating pair (`H72team/L1/L1_D_ES_violation.lean`).
  - Not checked: consistency for p ≥ 2; failure for 0 < c ≤ 1; ES_α for α ≠ 1/2 and expectiles; consistency of the minimum in (iii). All of these need Theorems rm:prud:main or rm:prud:deg.

### Dependence (PROOF/LEAN2/dep/)
- **dep:point:lp: PARTIAL.** File `dep_point_lp.lean`; theorems `lp_fail`, `moment_ineq`.
  - Part (b) is in full. For every q > p−1 there is an explicit law (Pareto tail, atom at −1) that is mean-zero, in L^p and bounded below. No pair g =d g' with g − g' =d f and g ∈ L^q exists on any probability space (Lean quantifies over spaces in universe Type 0).
  - The proof is crossing balance plus Tonelli. The moment inequality has constant 2·4^s instead of (s+1)2^s; the constant plays no role in (b).
  - Not done: part (a), the existence of a pair for q ≤ p−1 (the size-biased kernel construction). Proving equality of laws there needs a long Fubini computation.

### What is left and why
- rm:pool:cex: the [S-PE]/[S-PM] sentence (needs rm:pool:thm).
- rm:prud:ex: the parts resting on Theorems rm:prud:main and rm:prud:deg.
- dep:point:lp: part (a), the kernel construction.

Each folder's progress.txt has one line per claim.

Everything is in <PROOF>/LEAN2/:
- ri2/: progress.txt, ri_T1a.lean, ri_T1d.lean, ri_two.lean, ri_two_gen.lean, ri_Hr.lean, ri_T3bex.lean, ri_cdl.lean, lib/RiCore.lean, lib/RiT1a.lean, lib/RiLog.lean, wip/checkall.sh
- rm/: progress.txt, rm_pool_cex.lean, rm_prud_ex.lean
- dep/: progress.txt, dep_point_lp.lean
