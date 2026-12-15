# Lean wave 5 brief (11 Dec 2026): the remaining 80 claims. Owner: "continue the lean check on the remaining claims".
Paths relative to <project>/ unless absolute. BRIEF.md (rules, valid check, faithfulness docstring, memory addendum) and BRIEF2.md apply.

Your folder: PROOF/LEAN2/wave5/<G>/. list.txt gives each claim's newest verdict, the folder and file of the newest Lean work, and what is missing. Copy what you need from those folders into yours (do not edit other folders); build local modules into <your folder>/lib (LEAN_PATH=<your folder>/lib; PROOF/LEAN2/leanrun.sh --root=<dir> -o <lib>/<M>.olean <file>). Run Lean only via PROOF/LEAN2/leanrun.sh (7 GB cap), one run at a time.

The easy wins are gone: what is left mostly needs missing infrastructure. So this wave works INFRASTRUCTURE-FIRST:
1. Read your list and pick the 2-3 missing pieces that unlock the most claims (examples: "atomless probability space carries a uniform random variable" and the quantile coupling / cheapest rearrangement; layer-cake and majorisation lemmas for distortion functionals; the lower semicontinuous hull and its optimiser; Hahn-Banach/LP duality in finite dimension; certified interval evaluation of exp/log/pow by norm_num bounds). Check Mathlib first (grep the sources under <lake-project>/.lake/packages/mathlib/Mathlib) - it may already be there.
2. Build each piece as a small, separately compiled module with a docstring, then use it to raise claims.
3. Then cheap upgrades of the rest. Stop on one claim after about an hour without progress.
Append to progress.txt in your folder after EACH claim (label | verdict | file | theorems | note; mark "(checked)" for lines you compiled yourself). Report any statement Lean shows false first, quoting the current sentence in APPROACH/claims/<key>.tex.
No .md files, no document edits, no internet, never pkill -f.
Final message: findings first; infrastructure built; per claim old -> new verdict, file, theorems, differences; what is left and why.
