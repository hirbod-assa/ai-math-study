# Lean wave 4 brief (11 Dec 2026): finish the remaining claims with Claude helpers (Codex stopped).
Paths relative to <project>/ unless absolute. Read PROOF/LEAN2/BRIEF.md first (rules, valid check, faithfulness docstring, memory addendum) and BRIEF2.md (how to raise verdicts). They all apply.

Your group folder: PROOF/LEAN2/codex2/<G>/. It holds:
- list.txt: your claims, each with its verdict BEFORE Codex worked on it, the earlier folder/file, and what was missing.
- progress.txt and *.lean: what Codex did this morning (it was stopped mid-run). Codex verdicts are UNVERIFIED model output. Some lines say "Baseline failed verification (exit 1)": those were probably misread exit codes; recompile and judge yourself.
- Files may mention /tmp/leanwork paths in comments: that was a copy of this tree; the real paths are under <project>/.
Start by recompiling every .lean in your folder (one at a time) and noting which compile. Then work claim by claim, cheapest upgrade first, raising each as far as possible. Append to progress.txt in your folder (newest line per label wins); mark lines you verified yourself with "(checked)".
Local modules: build with LEAN_PATH=<folder>/lib and `PROOF/LEAN2/leanrun.sh --root=<folder> -o <folder>/lib/<M>.olean <folder>/<M>.lean`; compile dependents with the same LEAN_PATH. Run Lean only via PROOF/LEAN2/leanrun.sh (7 GB cap), one run at a time.
Flagged statements in your list (REFUTED lines): check each against the CURRENT text of APPROACH/claims/<key>.tex (some were already corrected on 10 Dec) and report it first, with the exact sentence at fault and the Lean theorem that shows it.
No .md files, no document edits, no internet. Final message: findings first; then per claim old -> new verdict, file, theorems, differences; what is left and why.
