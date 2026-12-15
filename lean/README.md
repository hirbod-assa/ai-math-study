# Lean 4 record of the study

This folder is the third part of the supplementary material of the paper (Appendix B): the Lean 4 development in which the claims of the
case study were checked, with the records of every attempt. It is deposited with the paper.

## What it contains
| Folder | Content |
|---|---|
| `lake-project/` | The Lean project in which every file was compiled: `lean-toolchain` (Lean v4.35.0), `lakefile.toml` and `lake-manifest.json` (Mathlib, tag v4.35.0), and the two base modules. Mathlib itself is not included; `lake` fetches it. |
| `LEAN2/` | The formalisation phase (10–12 December): one folder per subject or wave (`dep`, `rdu`, `amb`, `eq`, `ins`, `ri`, `rm`, `agg`, `wass`, …; `opus/`, `haiku/`, `codex*/`, `wave5/` for the model tiers and waves). Each folder has a `progress.txt` with one line per claim (`label | verdict | files | theorem names | note`). Also: `LOG.md` (the lead's log of the phase), `BRIEF*.md` (the briefs given to the Lean workers), `inventory.tsv` (the list of claims), `DEFERRED.txt`, runner and tally scripts, and the logs of builds and of the lead's rebuilds. |
| `LEAN/` | The first Lean phase on the credited results (`RECORD.md`, folders `LP-*`, lead rechecks). |
| `teams/` | Lean files written inside the problem teams' folders (`H*team`). |
| `MANIFEST.tsv` | Every file: size, sha256 as deposited, sha256 of the original. |
| `SCRUB_REPORT.txt` | What was changed between the original files and this deposit (see below). |

Counts: 1,439 `.lean` files, of which 1,147 are distinct (the rest are copies placed in several folders), 112 progress files, 3,491 files in all (151 MB).

## How to read the verdicts
The verdict of every claim is the *final* verdict in Appendix E of the paper (and `data/claims_final.csv` of the paper repository). A `progress.txt`
line is the worker's report at the time it was written; only the lead's rebuild made a verdict count, and several folders contain unfinished
attempts (`wip/`), superseded versions and the outputs of stopped runs. They are kept as the record, and carry no verdict of their own.

## How to rebuild a file
1. Install `elan`; in `lake-project/` run `lake exe cache get` (fetches the compiled Mathlib) and then `lake build` (builds the two base modules).
2. Compile a file with `lake env lean path/to/File.lean`. A file passes the checks of the paper if it compiles with exit code 0, has no `sorry`, `admit`,
   `native_decide`, `axiom`, `opaque` or `unsafe`, and `#print axioms` of its main theorems shows only `propext`, `Classical.choice`, `Quot.sound`.
3. Many results are chains of modules that import one another (for example `LEAN2/opus/mixdecr2/`, `LEAN2/opus/rays/`). Compile them in dependency order
   with the output directory on `LEAN_PATH`; the `build_all.sh` / `build.sh` scripts in those folders show the order used. Memory: a run of the whole
   library needs about 6.6 GB; the runner scripts (`LEAN2/leanrun*.sh`) cap a run at 7 GB and 20 minutes.
4. The scripts contain placeholders instead of the absolute paths of the machine: `<project>`, `<PROOF>`, `<root>`, `<lake-project>`, `<home>`,
   `<scratch>`. Replace them before running.

Test of this deposit: two files (one of them with a changed comment) were compiled in a copy of `lake-project/`; a full rebuild of the deposit was not
done. The paper's FULL verdicts rest on the lead's rebuilds of 10–12 December, recorded in the logs in `LEAN2/` and `LEAN/`.

## Not included
- Compiled files (`.olean`, about 1.9 GB) and pickled certificate data (about 90 MB); the generator scripts are in the folders (`gen/`, `*.py`).
- The transcripts of the agent sessions.
- The two external libraries that two claims use. They were built from source with the same Lean and Mathlib; the build scripts are
  `LEAN2/ext/build_brouwer.sh` and `LEAN2/ext/build_fpt.sh`. Both are MIT-licensed:
  - Gametheory, <https://github.com/math-xmum/Brouwer>, commit `0733484a2d5abc562d22dadd403e8a9006730448` (Brouwer's fixed-point theorem; `eq:eu:T2a`);
  - Fixed-point theorems, <https://github.com/harfe/fixed-point-theorems-lean4>, commit `93a3eed3364281a9dbf9652bb52356a8db65057c` (Kakutani's fixed-point theorem; `eq:eu:T2b`).

## Changes made for the deposit
- Absolute paths and the account name were replaced (placeholders above).
- Names of source authors were removed from comments in 8 `.lean` files (and from a few logs); for every changed `.lean` file the code is identical
  once comments and strings are removed (checked by the script that built this folder). `MANIFEST.tsv` gives both hashes.
- One runner for a provider that is no longer used was left out.

## Licence and status
MIT licence (see `LICENSE`; copyright holder: the author of the paper). The Lean files were written by AI agents under the direction of the author
(see the statement on the use of AI in the paper). The two external libraries named above keep their own MIT licences and are not part of this record.
How to cite: see `CITATION.cff`; the archive is a supplement to the paper and should be cited with it.
