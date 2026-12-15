REPORT, subject amb, wave 3. Folder: <PROOF>/LEAN2/amb/. Every file below compiles with exit 0 through leanrun.sh (7 GB cap), has no sorry, axiom or native_decide, and `#print axioms` on the main theorems gives only [propext, Classical.choice, Quot.sound].

FINDINGS (false statements, missing hypotheses)
- No claim was false and none needed an extra hypothesis.
- amb:thm:band, second assertion (pentagon): confirmed exactly.
  - The revealed set is the document's hexagon.
  - The bets are 5/12, 23/48, 5/12, 3/4, 31/48, 3/4.
  - Every gradient of U has second coordinate at least 31/96, so the vertices (17/48,1/6,23/48) and (23/48,1/6,17/48) are not in ∂U(0).
  - The document's other claims about ∂U(0) were not re-derived. Only the half-space bound was proved.
- Independent exact enumeration of the cell-fan rays, in Python outside Lean: 18, 46, 116 rays for n=2,3,4, none with mixed-sign Z. This matches the document. It is not a Lean check.

HOW THE NEW FILES BUILD
- New files import the old base as a module. The oleans are in amb/lib: amb_thm_band, amb_thm_band_pentA, amb_thm_three_A.
- Compile with `export LEAN_PATH=<amb>/lib; leanrun.sh --root=<amb> <file>`. Add `-o lib/<name>.olean` to build a module.
- Peak memory is about 6.8 GB, because of `import Mathlib` in the base. The longest run is about 2 minutes.
- The pentA and three_A oleans are built from the files before the docstring was added. Both files were recompiled with the docstring and give exit 0.

PER CLAIM (old verdict -> new verdict)

1. amb:thm:band: PARTIAL -> FULL.
   - Files: amb_thm_band.lean (old), amb_thm_band_pentA.lean, amb_thm_band_pentB.lean.
   - Theorems: `AmbPent.Cset_Ipent` (Cset (3/8 min + 5/8 max over the pentagon) = the hexagon), the six bets, `AmbPent.Ubp_incr`, `grad_ge`, `Cset_Ubp_sub`, and the packaged `AmbPent.pentagon`.
   - `pentagon` states that the six bets, `IB U` and `Cset U ⊆ Cset I` hold, that the two vertices lie in Cset I but not in Cset U, and hence `Cset U ≠ C` (so U ∉ J(C,v)).
   - The method uses no numerical evidence: weak duality with explicit multipliers.

2. amb:thm:dim: PARTIAL -> still PARTIAL, but only (iv) and (v) are missing.
   - File: amb_thm_dim2.lean. Theorems: `AmbDim.dim_segment`, `dim_ii`, `dim_iii`.
   - (i) segment case, FULL: for Cset I = segment p0 p1 with p0 ≠ p1, I = min or I = max over the segment.
   - (ii) both halves, FULL: min is invariant biseparable with Cset = simplex and bets 0 on proper events; every J with the same data equals min.
   - (iii), FULL: for pinned points, I = min_C, and Ub = Lb = min_C. The hypothesis is a finite generating set V all of whose points are pinned. A pinned point is automatically a vertex, so this is the document's hypothesis.
   - NOT done: (iv), the staircase construction for a free vertex at n=3. (v) also not done: a second element needs infinitely many linear pieces.

3. amb:thm:three: PARTIAL -> SPECIALISED.
   - Files: amb_thm_three_A.lean, amb_thm_three_B.lean.
   - Specialised to the document's own capacity v(i)=1/6, v(ij)=1/2. The general strictly convex v is NOT proved, because the hexagon geometry with symbolic v was too heavy.
   - Theorems: `AmbThree.three_main`, `Cset_ceu`, `ceu_layer`, `Ubc_eq_edgemin`, `edgemin_le_pair`, `Ubc_eq_s2`, `strict_iff`, `Cset_Ubc`, `extremal`, `example_values`.
   - All parts are proved for this capacity:
     - The hexagon is the revealed set, with the six marginal vectors as vertices.
     - CEU = min_C = L.
     - U = second smallest of the six vertex values (the two smallest are adjacent).
     - U > CEU iff φ has three distinct coordinates.
     - Both CEU and U lie in J(C,v).
     - CEU ≤ I ≤ U for every I in J.
     - The example values are -1/3, -1/6, 1/3.

4. amb:thm:cones: NOT-DONE -> PARTIAL.
   - File: amb_thm_cones.lean. Theorem: `AmbCones.cones_i`.
   - Proved: the first sentence of (i), for an arbitrary covering family with a connected adjacency graph (closed sets, each inside the closure of its interior, attitude constant off Cr, ReflTransGen connectedness). It gives I = max_C or I = min_C. It uses `clarke_one` and `clarke_three`.
   - NOT done: the claim that the n! state-ranking cones form such a family when dim C ≥ 2 (connectedness through adjacent transpositions, dimension count for Cr).
   - NOT done: all of (ii), the Choquet case.

5. amb:prop:rays and amb:prop:cert: unchanged, PARTIAL.
   - Not reproduced in Lean: the counts 18, 46, 116, 302 and the LP certificates.
   - Reason: this needs a verified complete enumeration of the 1-dimensional faces of the cell fan, plus exact dual certificates. That is a large computation, and I did not get to it.
   - The Python check above is the only new evidence.

6. amb:thm:summand and amb:rem:polygon: NOT-DONE.
   - No normal-fan, face-lattice or Minkowski-summand infrastructure exists in Mathlib, and I did not build it.
   - rem:polygon is conditional on summand and has no written proof.

progress.txt has one new line per claim above (the newest line per label wins). Files written:
- <PROOF>/LEAN2/amb/amb_thm_band_pentA.lean
- <PROOF>/LEAN2/amb/amb_thm_band_pentB.lean
- <PROOF>/LEAN2/amb/amb_thm_dim2.lean
- <PROOF>/LEAN2/amb/amb_thm_three_A.lean
- <PROOF>/LEAN2/amb/amb_thm_three_B.lean
- <PROOF>/LEAN2/amb/amb_thm_cones.lean
- <PROOF>/LEAN2/amb/progress.txt (updated)
- <PROOF>/LEAN2/amb/lib (modules)
- <PROOF>/LEAN2/amb/wip (scratch)
