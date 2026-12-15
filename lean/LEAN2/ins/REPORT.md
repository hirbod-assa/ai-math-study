INS (optimal insurance and reinsurance) Lean wave 2 report. 5 claims FULL, 1 PARTIAL and 12 NOT-DONE of the 18 non-open claims I took. The NOT-DONE ones are all the RDU claims of §1 plus A3, B56, ev:B and ex:A6. Every Lean file is in <PROOF>/LEAN2/ins/ and progress.txt there has one line per claim. Each file compiled with exit 0 via leanrun.sh at its last edit. I did not re-run them together at the end. No sorry, admit, native_decide, axiom or opaque appears in any file, checked by grep. #print axioms for the main theorems shows only [propext, Classical.choice, Quot.sound]. All six files use `import Mathlib`, not narrow imports.

FINDINGS (no statement was refuted)
- ins:prop:C5 (non-existence with all shapes concave) was labelled "claimed, unrefereed, evidence only". It is now PROVED in Lean for the stated instance, for the whole continuum of loadings, any θmin in (-1, 1/6] and any optimal insurer response (including randomised ones).
- ins:thm:A1(ii) needs affinity for only one distortion, f(s)=2s-s², not every distortion. The Lean proof uses just the three constants 0, 1/2 and 1.
- ins:prop:B12 does not use independence or comonotonicity of the losses. It holds for any dependence.
- ins:thm:A2: the printed Stieltjes form ∫_{(F(t),1]} φ(q_X(u)) dΠ_f(u) is proved equal to my ∫_{(t,∞)} φ dν form (`A2_printed_form`), for f continuous.

PER CLAIM
- ins:thm:C4: FULL. insthmC4.lean, theorems `no_SPNE` and `efficient_not_attained`. θmin=0, and responses are arbitrary reals subject to the optimal-response rules, so pair-dependent and randomised responses are covered.
- ins:prop:C5: FULL-stronger. inspropC5.lean, `no_SPNE` and `concave_shapes`. The "3 of 40 random instances" search count is not formalised.
- ins:prop:B12: FULL-stronger. inspropB12.lean, `partA` and `partB`. I assume 0≤X≤M, identically distributed players and any joint law; the no-default optimum I0 enters as an admissible minimiser of ρ_f(X−I(X))+P(I).
- ins:thm:B3: FULL. insthmB3.lean, `part_i` to `part_vii`, `cost_formula`, `rec_from_model`.
  - This covers all seven items, including the numerical instances of (v), (vi) and (vii) (the continuum a1∈[243/434, 204/217]).
  - ρ≥0 is allowed.
  - Contracts are reduced to the number a=I(1)∈[0,1]. The cost is built from the product law of (X1,X2).
- ins:thm:A1: FULL-stronger. insthmA1A2.lean, `A1_i`, `A1_ii`, `A1_ii'`, `A1_iii`, `A1_iv`, `A1_iv_atoms`, `A1_iv_sufficient`, `A1_iv_not_necessary`.
  - (i) is for any probability space with 0≤X≤M, 0≤Y≤1.
  - (iii) takes finite support as Fin n atoms of positive mass.
  - (iv) assumes X atomless.
- ins:thm:A2: FULL. insthmA1A2.lean, `sign_rule`, `A2_a`, `A2_a_sign_rule`, `A2_printed_form`, `A2_b`.
  - (a) is for continuous f, Borel φ, and φ continuous from the left relative to the support of X, as stated.
  - (b) is for finite support with atoms listed in the lexicographic order. The hypotheses are X monotone and ties ordered by recovery descending. It holds for any distortion.
  - The sign rule and the minimum value ρ_f(X)−∫m⁻ are proved.
- ins:thm:C2 (identical reinsurers): PARTIAL. insthmC2.lean. Theorems are `part_a`, `part_b`, `part_c`, `part_f`, `ex1_unique`, `ex1_values`, `swap_SPNE`, `Pi_rc`. The game is built from the split-retain insurer response.
  - Proved: (a), (b), and (c) in the form "(θ1,θ1) is an SPNE with profit Π/2 each".
  - Proved: (f), where (0,0) is the unique SPNE with zero profit, the insurer pays ΣD·min(f,r), and the outcome is efficient.
  - Proved: example (1), where the unique SPNE is (3/5,3/5) with profit 1/200 each and the insurer pays 24/25. This also witnesses the positive profit of (d).
  - Not done: (e), example (2) (the inefficiency numbers), the split-cede non-existence in example (1), and the remark that existence depends on the tie rule.
- ins:prop:C1 and ins:thm:C3: already FULL in PROOF/LEAN/LP-DEA. ins:prop:B7: already FULL, stronger.

LEFT, WITH REASONS (progress.txt records each as NOT-DONE)
- ins:prop:B, ins:thm:S, ins:cor:W, ins:thm:T, ins:thm:no, ins:ex:AB, ins:thm:K, ins:prop:D (the RDU / inverse-S block). Prop B and Theorem S both need integration by parts for absolutely continuous functions, plus Fubini on N(z)=∫_z^1 φ. Mathlib has only the C¹ and HasDerivAt versions, so the sufficiency lemma would have to be built first. Cor W, Thm T and the instance claims depend on prop B / thm S. The numerical instance claims also need certified evaluation of T_δ and its roots, which is heavy and not started.
- ins:prop:A3: needs the subdifferential of a finite-support Choquet functional, which Mathlib lacks. Not started.
- ins:prop:B56: needs a Hoeffding-type bound and a Kakutani fixed-point theorem in function space. Not started.
- ins:ev:B: computational evidence from branch-and-bound ε-equilibria, not a theorem. Not started.
- ins:ex:A6: random recovery given X breaks the comonotone hypothesis, so it needs a Choquet-core argument with a logarithmic f. Not started.
- Open claims ins:open:1 to ins:open:3 were not touched.
