# Lean wave 2 brief (10 Dec 2026). Owner: "complete the lean check for all."

All paths relative to <project>/ unless absolute.

## Your job
Lean-check EVERY claim of your subject that is not yet FULL and not open.
- Your list: PROOF/LEAN2/inventory.tsv (columns subject, label, kind, status, lean, title). Take the rows with your subject key.
- Statements and definitions: APPROACH/claims/<key>.tex. Proofs: APPROACH/proofs/<key>.tex.
- Earlier Lean work to reuse (read it, do not edit it): PROOF/LEAN/RECORD.md, PROOF/LEAN/LP-*/, and the team folders' lean/ directories.

This includes counterexamples and instances (they are our claims), and claims labelled "claimed, unrefereed" or "conditional". Open questions are not claims.

## Order of work
1. First list every claim with your estimate: easy / medium / hard / blocked-by-missing-library.
2. Do the easy ones, then the medium ones, then the hard ones. Do not sink hours into one claim while easy ones wait.
3. For a claim that needs infrastructure Mathlib lacks (Choquet integrals, convex order, atomless rearrangement, fixed-point theorems, ...):
   - Prefer to BUILD the small piece you need. Put shared definitions and lemmas in your folder.
   - Else prove a finite-space or specialised version (label SPECIALISED, say exactly how it is narrower).
   - Else prove the claim with the external theorem as an explicit hypothesis (label CONDITIONAL, state the hypothesis). Never declare it as an `axiom`.
4. A claim that Lean shows to be FALSE or to need an extra hypothesis is the most valuable finding: prove the refutation in Lean if you can, and report it first.

## Rules for a valid check
- `cd <lake-project> && nice lake env lean <absolute file>` compiles with exit 0.
- No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`. `set_option maxHeartbeats` is allowed.
- `#print axioms` for every main theorem gives only [propext, Classical.choice, Quot.sound].
- Faithfulness comes first: each file starts with a docstring giving (a) the claim's label and statement in words, (b) every Lean definition against the document's definition, (c) any difference.
- `decide` on large data may be slow: split it, or prove by `norm_num`.

## Working style
- Folder: PROOF/LEAN2/<key>/ . One file per claim or small group, named <label-without-colons>.lean. Unfinished work goes in wip/ inside it.
- Keep PROOF/LEAN2/<key>/progress.txt, one line per claim: label | FULL/FULL-stronger/SPECIALISED/CONDITIONAL/PARTIAL/NOT-DONE/REFUTED | file | theorem names | note. Update it after EACH claim: you may be stopped by a usage limit at any moment, and this file is how work resumes.
- ONE Lean process at a time (the machine is shared with three other helpers). Never use pkill -f.
- Write only inside your folder. No .md files. No internet. Do not edit documents.

## Final report (your final message)
Per claim: label, verdict, file, theorem names, how the Lean statement differs. Findings (false statements, missing hypotheses) at the top. What is left and why.

## Memory addendum (10 Dec, evening)
- Run Lean ONLY via PROOF/LEAN2/leanrun.sh (7 GB cap). Codex workers: leanrun-sb.sh.
- Prefer NARROW imports in NEW files: `import Mathlib` alone costs about 6.6 GB peak and 3 s; a few specific imports (e.g. Mathlib.Algebra.BigOperators.Group.Finset.Basic, Mathlib.Analysis.SpecialFunctions.Log.Basic, Mathlib.Tactic.Linarith, NormNum, Positivity) cost about 2.4 GB and 1.6 s. Add only what the file needs; if a name is missing, add the import that provides it (or fall back to `import Mathlib` for that file).
- Split any file that reaches about 100 KB or a single proof that runs several minutes.
