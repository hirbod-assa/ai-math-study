# Lean phase brief (lead-written; helpers read, never write .md)

Goal (owner, 9 Dec 2026): Lean-check the PROOFS of our own results (CREDIT, jury/CREDIT/partA..F.tex), and document them.
Not in scope: counterexamples in other people's papers (H16 register).

## Where things are
- Statements and status: jury/CREDIT/part?.tex (lowercase). Triage row per result: jury/PROOF/LEANTRIAGE/triage.tsv (tier, note column lists cheaper sub-parts).
- Full proofs: team notes. B (WRA) = PROOF/H8team/W1/H8-note.tex, PROOF/H7team/W1/H1wra-note.tex; B (rational inattention) = PROOF/H9team/W1/H9-note.tex;
  C = PROOF/H10team/W1/H10-note.tex; D = PROOF/H12team/W1/H12-note.tex; E = PROOF/H14team/W1/H14-note.tex; F = PROOF/H11team/W1/H11-note.tex;
  A = PROOF/H72team, H73team, H74team, H1Bteam, H4team, H5team, HAteam, H7team (W1 notes, REPORT.md files). Team LEDGER.md files record which proof versions were refereed.
- Existing Lean files: PROOF/LEAN/existing_files.txt (all compile; reuse definitions freely by copying).

## Rules
1. Lean 4 + Mathlib in <lake-project> (v4.35.0). Check: cd <lake-project> && lake env lean <abs path>. Do not modify my_project; no lake update/build.
2. Write only in your own folder PROOF/LEAN/<ROLE>/ (.lean, own .py helpers, .out logs). Never write .md files.
3. Final files: no sorry, admit, native_decide, axiom/opaque declarations used as assumptions, no `set_option ... false` tricks. `#print axioms` for every main theorem: only [propext, Classical.choice, Quot.sound] (or subset). Hypotheses of the theorem itself are fine and must be the paper's hypotheses.
4. FAITHFULNESS FIRST. State the theorem as close to the CREDIT statement as Lean allows (same quantifiers, same hypotheses). If you must specialise (finite state space, fixed n, real-valued instead of general), the file must say so and the report must say so. A specialised theorem is "Lean-checked (specialised: ...)" — never call it the full result.
5. External results that the proof cites (published theorems) may be taken as explicit hypotheses of the Lean theorem, named in the docstring; never as axioms.
6. Each file starts with a docstring header (this is the documentation the lead compiles):
   CREDIT result: <part> <printed number> (<label>)
   Statement in words: ...
   Lean statement: <main theorem name(s)>
   Definitions and fidelity: each Lean definition vs the CREDIT/note definition (line refs); any difference.
   Proof route: which note proof it follows (file:line).
   Not covered: anything in the CREDIT statement not proved here.
7. If formalisation shows a statement or proof is wrong, stop on that item and report it prominently with the Lean evidence.
8. Partial progress counts: finish whole items one at a time (in your priority order), rather than many half-done items. Unfinished files go in <ROLE>/wip/ and are not results.

## Report (your final message, plain text)
Per item: status (FULL / SPECIALISED: what / NOT DONE: why), files, theorem names, #print axioms output, the exact command and exit status. Then disagreements with CREDIT, and suggested next steps.
