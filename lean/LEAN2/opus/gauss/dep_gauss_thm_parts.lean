/-
dep:gauss:thm (APPROACH/claims/dep.tex, label dep:gauss:thm) -- Lean status: PARTIAL.

PROVED (no hypothesis assumes a conclusion; axioms propext, Classical.choice, Quot.sound):
  part (i) in full: for every finite index type `ι` (n = card ι), every correlation matrix `R`
  (positive semidefinite, unit diagonal), every weight vector `θ ≥ 0`, `∑ θ = 1`, with two
  positive weights `θ_i, θ_j > 0` having `R_ij < 1`, and every `t ∈ (1,2]`:
      P( ∑_i θ_i / Φ(Z_i) > t ) > 1/t,   Z ∼ N(0,R) = `multivariateGaussian 0 R`,
  `Φ = cdf (gaussianReal 0 1)`; both for the law itself and for any random vector with that law.

NOT PROVED: parts (ii), (iii), (iv).  Their exact statements are recorded below as the
propositions `PartII_tail`, `PartII_region`, `PartIII`, `PartIV` (definitions only, no proofs,
no axioms), and `DepGaussThmFull` is their conjunction with `PartI`.

Modules (build order): DepGaussPhi, DepGaussCore, DepGaussPartI, DepGaussN2, dep_gauss_thm_parts.
-/
import DepGaussN2

open MeasureTheory ProbabilityTheory Set

namespace DepGauss

/-- Part (i) of dep:gauss:thm. -/
def PartI : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ), IsCorrelationMatrix R →
    ∀ θ : ι → ℝ, AdmissibleWeights R θ → ∀ t : ℝ, 1 < t → t ≤ 2 →
      WAt (multivariateGaussian 0 R) θ t

/-- Part (ii), first sentence (n = 2): for every `ρ, a ∈ (0,1)` there is a finite `t₀` with (W)
for all `t > t₀`.  NOT PROVED here. -/
def PartII_tail : Prop :=
  ∀ ρ a : ℝ, 0 < ρ → ρ < 1 → 0 < a → a < 1 →
    ∃ t₀ : ℝ, ∀ t : ℝ, t₀ < t → 1 < t → WAt (multivariateGaussian 0 (R2 ρ)) (w2 a) t

/-- Part (ii), second sentence (certificate part).  NOT PROVED here. -/
def PartII_region : Prop :=
  (∀ ρ a t : ℝ, 0 < ρ → ρ ≤ 3 / 4 → 1 / 100 ≤ a → a ≤ 99 / 100 → 1 < t →
      WAt (multivariateGaussian 0 (R2 ρ)) (w2 a) t) ∧
    (∀ t : ℝ, 1 < t → WAt (multivariateGaussian 0 (R2 (9 / 10))) (w2 (1 / 2)) t)

/-- Part (iii) (certificate part).  NOT PROVED here. -/
def PartIII : Prop :=
  ∀ ρ a t : ℝ, 3596 / 10 ^ 7 ≤ ρ → ρ ≤ 65 / 100 → 0 < a → a ≤ 687 / 10 ^ 11 → 1 < t →
    WAt (multivariateGaussian 0 (R2 ρ)) (w2 a) t

/-- The `3 × 3` correlation matrix with all correlations `1/10`. -/
noncomputable def R3 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j then 1 else 1 / 10

/-- Part (iv) (certificate part).  NOT PROVED here. -/
def PartIV : Prop := ∀ t : ℝ, 1 < t → WAt (multivariateGaussian 0 R3) (fun _ => 1 / 3) t

/-- The full claim dep:gauss:thm.  Only `PartI` is proved. -/
def DepGaussThmFull : Prop := PartI ∧ PartII_tail ∧ PartII_region ∧ PartIII ∧ PartIV

theorem partI_holds : PartI :=
  fun _ _ _ R hR θ hθ t ht1 ht2 => dep_gauss_part_i R hR θ hθ t ht1 ht2

/-- **Bundle of what is proved of dep:gauss:thm**: part (i), (a) for the law `N(0,R)`,
(b) for any random vector `Z` with law `N(0,R)` on any probability space. -/
theorem dep_gauss_thm_parts :
    PartI ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (Z : Ω → EuclideanSpace ℝ ι) (R : Matrix ι ι ℝ), HasLaw Z (multivariateGaussian 0 R) P →
      IsCorrelationMatrix R → ∀ θ : ι → ℝ, AdmissibleWeights R θ → ∀ t : ℝ, 1 < t → t ≤ 2 →
        1 / t < P.real {ω | t < ∑ i, θ i * (1 / cdf (gaussianReal 0 1) (Z ω i))}) :=
  ⟨partI_holds,
   fun _ _ _ _ _ P Z R hZ hR θ hθ t ht1 ht2 => dep_gauss_part_i_rv P Z R hZ hR θ hθ t ht1 ht2⟩

/-- Supporting facts for (ii) (not parts of the claim): the n = 2 setting is admissible, and
(W) at `t > 1` is equivalent to `O(t) < T(t)` (Lemma depP:gauss:l:R2fact(a)). -/
theorem dep_gauss_n2_support :
    (∀ ρ : ℝ, -1 ≤ ρ → ρ ≤ 1 → IsCorrelationMatrix (R2 ρ)) ∧
    (∀ ρ a : ℝ, ρ < 1 → 0 < a → a < 1 → AdmissibleWeights (R2 ρ) (w2 a)) ∧
    (∀ ρ a t : ℝ, -1 ≤ ρ → ρ ≤ 1 → 0 < a → a < 1 → 1 < t →
      (WAt (multivariateGaussian 0 (R2 ρ)) (w2 a) t ↔
        (multivariateGaussian 0 (R2 ρ)).real
            {z | t < a * (1 / Phi (z 0)) ∧ t < (1 - a) * (1 / Phi (z 1))} <
          (multivariateGaussian 0 (R2 ρ)).real
            {z | t < a * (1 / Phi (z 0)) + (1 - a) * (1 / Phi (z 1)) ∧
              a * (1 / Phi (z 0)) ≤ t ∧ (1 - a) * (1 / Phi (z 1)) ≤ t})) :=
  ⟨R2_corr, w2_admissible, fun ρ a t h0 h1 ha0 ha1 ht => W2_iff_T_gt_O ρ a h0 h1 ha0 ha1 t ht⟩

end DepGauss

#print axioms DepGauss.dep_gauss_thm_parts
#print axioms DepGauss.partI_holds
#print axioms DepGauss.dep_gauss_part_i
#print axioms DepGauss.dep_gauss_part_i_rv
#print axioms DepGauss.dep_gauss_n2_support
#print axioms DepGauss.pareto_margin
#print axioms DepGauss.mills
