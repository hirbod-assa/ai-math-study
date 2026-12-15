import FanDistinct6
import FanDistinct7
import FanMain

/-!
# opus/cert2: completeness and distinctness of the `n = 6, 7` candidate lists of `amb:prop:cert`

`APPROACH/claims/amb.tex`, `amb:prop:cert`: "an independent search found exact rational
certificates for every ray for n = 3, …, 7 states (46, 116, 302, 824, 2362 rays)".  `opus/rays`
(not modified here) already proves, for the recorded `n = 6, 7` candidate lists `listed6`
(824 vectors) and `listed7` (2362 vectors): every listed vector generates an extreme ray of a
cell and carries an LP certificate (`FanO.certs6_rays`, `FanO.certs7_rays`), and the list lengths
(`FanO.rays6_count`, `FanO.rays7_count`).  Two things were missing (`opus/rays/progress.txt`):

* pairwise non-proportionality ("distinctness") of the two lists;
* completeness: that *every* extreme ray of the fan (`FanO.FanRay`, all `n = 6` resp. `n = 7`
  points) is a positive multiple of a *listed* vector.

This module adds the first (`FanO.rays6_distinct`, `FanO.rays7_distinct`, proved in
`FanDistinct6.lean`/`FanDistinct7.lean` by the same `pairsOK`/`crossOK` boolean checker,
`decide +kernel`-verified, already used by `opus/rays/gen_rays.py` for n ≤ 5).

Completeness is NOT established here for n = 6 or n = 7: see `progress.txt` for the feasibility
study (the n ≤ 5 decision-tree/`FanO.check` method, reused as-is, was measured to grow by a
factor of about 11 in generated source size per unit increase of `n` — from 64 KB at n = 3 to
739 KB at n = 4 to 8.15 MB at n = 5 — which puts a literal n = 6 tree in the tens of megabytes
across roughly 150–250 Lean files, and an n = 7 tree beyond what this task's Lean-compile budget
(one shared two-slot queue, 20 min/7 GB per file) can run through; a from-scratch alternative
(a provably sound combinatorial/symmetry argument that would not need the brute case split) is
the kind of new mathematics this task was not able to safely complete in the time available.
See `progress.txt` for the measured numbers.
-/

namespace FanO

/-- **n = 6** (`amb:prop:cert`, the `824`-vector list): every listed vector generates an extreme
ray of a cell and carries an LP certificate (`FanO.certs6_rays`, from `opus/rays`, unmodified);
no two listed vectors generate the same ray (`FanO.rays6_distinct`, new); the list has exactly
824 vectors (`FanO.rays6_count`, from `opus/rays`).  Completeness ("every extreme ray for n = 6
is listed") is NOT part of this statement: see the module docstring. -/
theorem amb_cert2_n6_sound_distinct_count :
    (∀ g ∈ listed6, FanRay (ofZ 6 g)) ∧
    listed6.Pairwise (fun g h => ¬ ∃ c : ℝ, 0 < c ∧ ofZ 6 g = c • ofZ 6 h) ∧
    listed6.length = 824 :=
  ⟨fun g hg => (certs6_rays g hg).1, rays6_distinct, rays6_count⟩

/-- **n = 7** (`amb:prop:cert`, the `2362`-vector list): same three facts as `amb_cert2_n6_...`
above.  Completeness is likewise NOT part of this statement. -/
theorem amb_cert2_n7_sound_distinct_count :
    (∀ g ∈ listed7, FanRay (ofZ 7 g)) ∧
    listed7.Pairwise (fun g h => ¬ ∃ c : ℝ, 0 < c ∧ ofZ 7 g = c • ofZ 7 h) ∧
    listed7.length = 2362 :=
  ⟨fun g hg => (certs7_rays g hg).1, rays7_distinct, rays7_count⟩

end FanO

#print axioms FanO.amb_cert2_n6_sound_distinct_count
#print axioms FanO.amb_cert2_n7_sound_distinct_count
#print axioms FanO.rays6_distinct
#print axioms FanO.rays7_distinct
