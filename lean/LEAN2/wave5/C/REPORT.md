Wave 5, group C. Five claims moved up: ins:thm:S, ins:cor:W, ins:prop:A3, ins:prop:B56, and the old ins:thm:no flag is withdrawn. ins:thm:T gained part (i) but stays PARTIAL. All files are in <PROOF>/LEAN2/wave5/C/. I recompiled each one myself via leanrun.sh, one run at a time. Every file exits 0, and the main theorems depend only on [propext, Classical.choice, Quot.sound]. There is no sorry, admit, native_decide, axiom or opaque. progress.txt has one line per claim. I did not touch PROOF/LEAN2/ri/ or any document.

**Findings**
- **No statement was shown false.**
- **ins:thm:no (b): the wave-4 refutation no longer applies.** The current text at claims/ins.tex l.62 reads "u(y)=-y^{-7}/7+K … with a constant K large enough for the extension below to stay nonnegative … extended below 0.46 to a C^2 strictly concave, strictly decreasing-risk-aversion function R_+→R_+". The old Lean lemma (`InsNo.no_nonnegative_power_extension`) was about the wording without "+K", so it is now moot.
  - New: `InsNoB.extension_exists` in ins_thm_no_b.lean shows the reworded hypothesis can be met.
  - It gives an explicit u with u = -1/(7y^7)+K on [0.46,∞). u is twice differentiable on (-0.46,∞) with u'' continuous, so u is C^2 on a neighbourhood of R_+.
  - It also has u' > 0, u'' < 0, risk aversion -u''/u' strictly decreasing on [0,∞), and u ≥ 0 on [0,∞).
  - Below 0.46 my construction is u' = C(y+0.46)^{-16}, not the proof's ODE.
- **ins:prop:A3: necessity needs less than stated.** The "only if" half does not use concavity of f; concavity is needed only for sufficiency and for convexity of J.
- **ins:thm:S Step 4 has a shorter proof.** For z in [a,z1), N(z) ≥ u'(W_Δ−k)(1−z)(q(z1)−q(z)) > 0. This avoids Lemma lem:z and Step 3 there.

**Infrastructure built**
- **ins_thm_S.lean** (compiled as a module into lib/):
  - Generic lemmas: one-sided derivative sign at a zero; derivative is zero on a set that accumulates at the point; last and first zero crossings.
  - The tangent-point lemma lem:a: the signs of p and q strictly increasing on [a,1), derived from a in (0,b) with p(a)=0.
  - A general sufficiency of the sign rule, which also covers bands where N > 0.
  - The slope formula almost everywhere on Z = {N=0}, using Mathlib's countability of right-isolated points.
- **Finite-dimensional LP duality** (in ins_prop_A3_nec.lean):
  - A Hahn–Banach separation of the polytope {Σλ_σ c_σ} from the closed cone of admissible slopes.
  - A tie-breaking ordering (`tiebreak`), giving the exact one-sided directional derivative of ρ_f.
- **ins_thm_S6.lean:** absolute continuity of ψ = u'(W_Δ−G)T' when T'' and u'' are continuous.

**Per claim (old → new)**
- **ins:thm:S: NOT-DONE → CONDITIONAL.** File ins_thm_S.lean; theorems `InsS.thm_S`, `K_optimal`, `K_unique`, `lam_pos`, `step1`, `step2`, `N_pos_mid`, `no_full_cover`, `step5`, `slope_on_Z`, `coins_only_where`, `threefold_of_no_coins`.
  - The only condition is the document's "known facts": an admissible G with ∫G = Δ > 0, a multiplier λ ≥ 0, and the sign rule (structure `KKT`).
  - Proved: G is the unique optimum and λ > 0. There are 0 ≤ s0 ≤ z2 ≤ a ≤ z1 < 1 with:
    - G = 0 on [0,s0] and G constant on [z1,1];
    - G' = m a.e. on (z2,z1), and N ≥ 0 on [s0,z2] (no full-cover piece);
    - G' = m a.e. off Z, and G'·A_u = A_T a.e. on Z;
    - coinsurance only where A_u m > A_T;
    - {N<0} = (0,s0) ∪ (z1,1);
    - no coinsurance implies the threefold G-form.
  - Differences: z2 is chosen equal to a (the statement only asks that such points exist). T is twice differentiable with T'' not required continuous. The tangent point a is a hypothesis, as in Prop B. The reduction from contracts to (eqP) is not formalised.
- **Step 6 of ins:thm:S** (ins_thm_S6.lean, `band_separation`, `Z_interval_in_K`):
  - Proved: every no-cover band that is a component of {N>0} has D = A_u m − A_T < 0 on a set of positive measure. On an interval where D > 0 a.e., Z meets it in an interval.
  - Assumes T'' and u'' continuous, which is stronger than "twice differentiable".
  - The final combinatorial band count is not formalised.
- **ins:cor:W: PARTIAL → CONDITIONAL** (`InsS.cor_W`, plus the wave-4 `InsCorW.dara_implies_W`).
  - First sentence now proved: (W) a.e. on (0,a) gives the deductible/threefold G-form.
  - F^{-1}(z) is ∫_0^z m, and u'' is assumed continuous. Same known-facts condition.
- **ins:thm:T: stays PARTIAL.** Part (i) is now proved as `InsS.T_i`, conditional on the known facts: exponential utility, m > 0 and A_T/m nonincreasing on (0,a], α ≤ α_a give the deductible/threefold form for every budget.
  - Still missing: the endpoint Δ(0+) when c = 0, and the numerical value α_a = 1.7032849… .
- **ins:prop:A3: PARTIAL → FULL (in increments).** File ins_prop_A3_nec.lean; theorems `A3_nec`, `A3_iff`, `A3_vertex`.
  - Optimal iff the gradient rule holds, with Q = Σλ_σ w^σ over orderings that sort Z(d*) decreasingly.
  - Second sentence (`A3_vertex`): for any f, the global minimum is attained at an extreme point of a cell {d in box : σ sorts Z(d)}. I read that as a vertex of the arrangement formed by the tie hyperplanes and the box facets.
  - As in wave 4: the problem is posed in the cession increments, and Z(d) ∈ [0,M] on the box is a hypothesis.
- **ins:prop:B56: stays PARTIAL, part (a) now complete.** I checked the stopped Codex file codex3/C/ins_prop_B56.lean and copied it in. It adds `B56a_epsilon_tendsto_zero` (ε_N → 0 for any modulus continuous at 0 with value 0). Part (b), the mean-field equilibrium, is not done.
- **ins:thm:no: REFUTED/flag → NOT-DONE, flag withdrawn.** The utility in (b) is checked; the optimality claims of (a) and (b) are not.

**What is left, and why**
- **Certified numerics (not attempted):** ins:thm:no (a) and (b) optimality, ins:ex:AB, ins:thm:K, ins:prop:D. They need roots of the tangent point and interval checks of A_T for T_{1/2} and T_{4/5} on hundreds of pieces, which is too heavy without native_decide.
- **ri:T4 (not started):** it needs the lower semicontinuous hull, existence of an optimum for the hull (upper semicontinuity plus Carathéodory), and a supergradient of the concave envelope. Mathlib already has `ConvexOn.continuousOn_intrinsicInterior` and `geometric_hahn_banach_*` to build on.
- **amb:prop:cert:** the certificate data is not in the text.
- **ins:ex:A6, ins:ev:B, and the rdu and amb items:** untouched this wave.

**Build note:** lib/ holds ins_thm_T, ins_thm_S and ins_prop_A3 (built with --root set to this folder) and insthmA1A2 (built from ../../ins with --root=../../ins). To compile, run `LEAN_PATH=<folder>/lib ../../leanrun.sh <file>`.
