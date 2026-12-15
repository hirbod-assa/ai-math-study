LP-DEA report (folder: <PROOF>/LEAN/LP-DEA/)

**Overview:** 7 of the 9 items are FULL. A1.10 and D4.41 are NOT DONE. One printed statement is wrong: the multiplicity sentence of Thm 5.22.

**Checks on every file:**
- No sorry, admit, native_decide, axiom or opaque, and no `set_option ... false`.
- Every file has the BRIEF docstring header.
- Command: `cd <lake-project> && lake env lean <PROOF>/LEAN/LP-DEA/<file>.lean`
- Exit status: rc=0 for all 7 files, with 0 errors (warnings only: deprecations and unused variables). I reran all 7 just now; each log `<file>.out` ends with `rc=0`.
- `#print axioms` for every theorem listed below shows only [propext, Classical.choice, Quot.sound].
- wip/ is empty.

## Results by item

**D4.48 (Cauchy on T_min): FULL.** File D448_CauchyTmin.lean.
- Theorems: `LPDEA.D448.lemmaA_Tmin`, `lemmaA_Tmin_additive`, `lemmaA_Tmax`, `lemmaA_Tmax_additive`.
- Ω is any Fintype.
- Proof follows note l.1477-1483. It shifts by m = −Σ|X| rather than by min X. The T_max case goes through J(X) = −I(−X).

**D4.47 (class comparison): FULL.** File D447_ClassComparison.lean.
- Theorems: `part_i`, `part_ii`, `part_iii_general`, `part_iii_fin3`, `part_iv_const_left`, `part_iv_const_right`, `part_iv_partition`.
- (ii) is derived from (iv) with A = {a}.
- (iii) is proved on a general measurable space, given disjoint nonempty measurable sets A and B and a point c outside A∪B. It covers measurability and boundedness of the acts, and both separations: (1_A,1_B) is in Tmin but not Tmax, and (−1_A,−1_B) is in Tmax but not Tmin.
- Caveat: (iii) needs three states that measurable sets can separate. It is false when the σ-algebra is too coarse.

**D4.37 (Lemma S, contact set of the concave envelope): FULL, by a different route.** File D437_LemmaS.lean.
- The envelope wbar is defined as the inf of concave majorants. `wbar_isLeast` proves it is the smallest concave majorant.
- Main theorem `lemmaS`: either C = [0,1] and w is concave, or there is γ in [0,1) with C = [0,γ] ∪ {1}, wbar affine on [γ,1], and γ the greatest point such that w = wbar on [0,γ].
- Also proved: `lemmaS_W3` (w < wbar on (γ,1)) and `lemmaS_beta`.
- The note uses a Carathéodory argument. I used a minimal-slope argument from the point (1, w(1)) instead.

**E5.20 (who serves which layer): FULL, under a formal reading.** File E520_WhoServes.lean.
- Theorems: `cheaper_iff`, `served1_cond`, `served2_cond`, `wins1`, `wins2`, `psi_separation`, `tranches_cheaper`, `tranches_cheaper_anti`, `tranches_served`, `same_base`.
- "Tranches" is read as the split between reinsurers, which is the referee-fixed reading.
- The sentence about r_j is interpretive.

**E5.16 (no over-insurance, comonotone): FULL, and stronger than stated.** File E516_NoOverinsurance.lean.
- Theorems: `no_overinsurance`, `B7` (the CREDIT form), `B7_le_I0max`, plus `rho_formula` and `rho_mono`.
- Concavity of f is never used: the result holds for any distortion. It also allows ρ ≥ 0, where CREDIT requires ρ > 0.
- The note's o(ε) deviation argument is made exact, with explicit ε bounds.
- `no_overinsurance` needs `set_option maxHeartbeats 4000000 in`; it times out at the default limit, as I checked.

**D4.2 (transfer): FULL.** File D42_Transfer.lean.
- Theorem `LPDEA.D42.transfer`: Hval(mixed w/wbar) = Hval(λ·w), where Hval is the sup over the simplex.
- Proof is strong induction on the number of bad coordinates, at level 1/(m+1).
- It uses monotonicity of w, where the note uses monotonicity of wbar, and needs no maximiser.
- The hypothesis w(0) = 0 is unused.

**E5.22 (limit pricing): FULL for the main claim.** File E522_LimitPricing.lean.
- Theorems: `Tstar_optimal`, `Piu_usc`, `argmax_exists`, `limit_pricing_SPNE`.
- `limit_pricing_SPNE` also proves that reinsurer 2 earns 0, reinsurer 1 earns Π1u(θ1*) ≥ 0, and reinsurer 1 wins every layer.
- The note does not argue that the max of Π1u is ≥ 0; this file proves it through upper semicontinuity.
- The hypothesis r1 ≠ r2 is unused.

**A1.10 (dual PELVE; proof in PROOF/PELVE-note.tex): NOT DONE.** A faithful version needs existence for the delay differential equation (method of steps), a Volterra comparison argument, and quantile and integrability theory. That is several days of work.

**D4.41 (shape of w_TK): NOT DONE.** It needs certified interval arithmetic on rpow second derivatives, which I did not attempt. Once the cavex shape of w_TK is certified, D437 `lemmaS` gives the contact-set structure directly.

## Disagreements with CREDIT, most important first

1. **E5.22, multiplicity sentence: wrong as printed.** It leaves out the condition Π1u ≥ 0.
   - Counterexample in Lean, `multiplicity_printed_false`: one layer with D=1, g=1, f=2, r1=3/2, r2=9/5, θmin=0. Here θ̂1 = 1/2 ≤ θ̂2 = 4/5 and Π1u is nondecreasing on [0,4/5], yet (0,0) is not an SPNE.
   - The corrected statement is proved as `multiplicity_fixed`.
2. **E5.16: concavity of f is unnecessary.** This answers the note's open question about whether it is needed. The CREDIT statement could drop it.
3. **D4.47(iii):** an implicit assumption should be stated: three states separable by measurable sets.
4. **Different routes, statements unchanged:** D4.37 (minimal slope instead of Carathéodory) and D4.2 (monotonicity of w instead of wbar).
5. **Unstated step:** E5.22's "max Π1u ≥ 0" is missing from the note.

## Suggested next steps
- Fix the 5.22 multiplicity wording in CREDIT.
- Consider weakening 5.16 to any distortion.
- D4.41: certify the cavex shape of w_TK, then apply D437 `lemmaS`.
- A1.10: start with the key identity or the necessity comparison in a specialised setting (for example piecewise-constant data).
