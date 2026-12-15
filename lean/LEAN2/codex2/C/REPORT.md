Group C report (ins 11, rdu 9, amb 7). Folder: <PROOF>/LEAN2/codex2/C/. Lines marked "(checked)" in its progress.txt are the ones I verified myself.

**Final check.** All 11 top-level files recompile with exit 0 (`leanrun.sh`, one run at a time). No `sorryAx`. grep finds no sorry, admit, native_decide, axiom or opaque. Main theorems depend only on [propext, Classical.choice, Quot.sound].

## Flagged claim first: ins:thm:no(b)
- **The flag holds.** I checked it against the current `APPROACH/claims/ins.tex`, which has not changed since 10 Dec.
- **Sentence at fault (l.62):** "(b) … with u(y)=−y^{−7}/7 … for y≥0.46, extended below 0.46 to a C² strictly concave, strictly decreasing-risk-aversion function ℝ₊→ℝ₊ …". The standing assumption at l.28 also has u: ℝ₊→ℝ₊.
- **Why no such u exists:** u(1) = −1/7 < 0.
- **Lean:** `InsNo.no_nonnegative_power_extension` in `ins_thm_no.lean` (Codex's file; I recompiled it). It shows no map (0,∞)→[0,∞) agrees with −y^{−7}/7 on [0.46,∞).
- **How to read it:** as worded, (b) is vacuous rather than false. The proof (proofs/ins.tex l.131–135) already uses ũ = u + K.
- **Suggested fix:** "equal to −y^{−7}/7 + K for a constant K on y ≥ 0.46", or codomain ℝ.
- **Verdict:** NOT-DONE, defect confirmed. Parts (a) and (b) themselves (the T_{4/5} numerics) are not checked.

No other statement was found false.

## Recompile of Codex's files
- **Compiled as found:** ins_thm_no, amb_rem_polygon, ins_cor_W, rdu_wR, RduFiniteAdd, rdu_thmB, RduRedVertex, rdu_red, ins_thm_T.
- **rdu_carry did not compile.** In `carry_a` the scale factor t was elaborated as a natural number, and some Mathlib lemma names had changed. I repaired it and it now compiles.

## Per claim (old → new)

**rdu**
- **rdu:wcts: CONDITIONAL → FULL.** New file `rdu_wcts_i.lean`; it imports the unchanged `rdu/rduwcts.lean`, compiled into lib/.
  - Theorems: `LPB1.wcts_i_H1`, `wcts_i_H2`, `wcts_ii`, `wcts_iii_full`.
  - Part (i) is proved through `wcompact_b`: (E) piece by piece, and (K_g) at g = 1/8 and 7/8 by a cell split with `nlinarith`.
  - With (i) in place, (ii) and (iii) no longer need it as a hypothesis. No difference from the document.
- **rdu:wR: PARTIAL → FULL.** Codex's `RduWR.wR`, `wR_convex`; I checked the statement against the document.
- **rdu:red: PARTIAL → FULL.** Codex's `LPB1.red_snap`, `red_domination`, `red_finite`, `red_max`; checked. The weighting is given by the jump formula on all of ℝ (values off [0,1] do not matter).
- **rdu:thmB: SPECIALISED → FULL.** Codex's theorems for bounded measurable acts on any σ-algebra, checked.
  - I added `represents_unique` and `expectation_iff_exists` in `rdu_carry.lean`, because Codex's (c) had ∃! on the left.
- **rdu:carry: PARTIAL → PARTIAL**, now covering more. (a) FULL (`carry_a`, repaired); (c) FULL (`carry_c`). Not done: (b) and (d); the document's own proof of (d) cites the published AC theorem.
- **Unchanged:**
  - rdu:wmain PARTIAL (k ≤ 8 only).
  - rdu:inf NOT-DONE (needs a certificate with about 10⁵ leaves).
  - rdu:p9 CONDITIONAL ('double-cautious ⇒ AC-convex' is still a hypothesis; no short proof found).
  - rdu:ev PARTIAL (the rank computations need kernel Gaussian elimination, out of reach without native_decide).

**ins**
- **ins:thm:T: SPECIALISED → PARTIAL**, but more of the theorem is now covered. New file `ins_thm_T2.lean`: `InsB.T_ii`, `arc_le_M`.
  - Part (ii) for c > 0 is now complete:
    - Δ is strictly decreasing and continuous, and Δ(a) = 0.
    - Each Δ in (0, Δ(c)] comes from exactly one s0.
    - The Proposition B contract for that s0 is the unique optimum and is not of deductible or threefold form.
    - Wealth positivity of the arc is derived, not assumed.
  - For c = 0, every Δ < Δ(0+) is covered by the same theorem; only the endpoint Δ(0+) is missing.
  - Part (i) is not done (needs thm:S).
- **ins:prop:B56: NOT-DONE → PARTIAL.** New file `ins_prop_B56.lean`: `InsB56.B56a`, `B56a_eps_equilibrium`.
  - Part (a) is FULL: 0 ≤ J^N − J^0 ≤ M·ω(δ_N), using Mathlib's Hoeffding inequality, plus the ε-equilibrium consequence.
  - Differences: identical distribution is not needed; the limit ε_N → 0 is not stated. Part (b) (mean-field, fixed-point) is not done.
- **ins:prop:A3: NOT-DONE → PARTIAL.** New file `ins_prop_A3.lean`, which imports `ins/insthmA1A2.lean`: `InsA3.J_convex`, `A3_suff`.
  - Proved: convexity of J and the sufficiency half of the gradient rule.
  - Differences: posed in the cession increments; Z ∈ [0,M] is a hypothesis.
  - Not done: the necessity half (needs LP duality) and the vertex statement.
- **ins:cor:W: NOT-DONE → PARTIAL** (Codex, checked). The second sentence (DARA ⇒ (W)) is FULL; the first needs thm:S.
- **Unchanged NOT-DONE:** ex:AB, thm:S, thm:K, prop:D, ex:A6, ev:B. They need certified numerics for transcendental functions, the long case analysis of thm:S, or instance data that is not in the text.

**amb**
- **amb:thm:cones: PARTIAL → PARTIAL**, with (i) now FULL. New file `amb_cones_rank.lean`: `AmbCones.cones_rank`.
  - For dim C ≥ 2, the n! state-ranking cones form a covering family with connected adjacency graph, so constant attitude on each open cone forces I = min_C or I = max_C.
  - (ii), the Choquet case, is not done.
- **amb:rem:polygon: NOT-DONE → CONDITIONAL** (Codex, checked). It is weak: it assumes thm:summand plus face-length correspondence hypotheses.
- **Unchanged:**
  - amb:thm:three SPECIALISED (the document's example capacity only).
  - amb:thm:dim PARTIAL ((iv) and (v) missing).
  - amb:thm:summand NOT-DONE (no polytope face or normal-fan library).
  - amb:prop:rays and amb:prop:cert PARTIAL (ray enumeration and LP certificates not reproduced).

## Build notes
- lib/ also holds `rduwcts`, `insthmA1A2` and `amb_thm_cones`, compiled unchanged from the rdu, ins and amb folders with their own `--root`.
- `amb_cones_rank` needs `LEAN_PATH=lib:../../amb/lib`.
- One caution: building `rduwcts` peaked at about 6.8 GB, just under the 7 GB cap.

Codex's original `rdu_carry` is kept as `wip/rdu_carry.orig.lean`.
