/-
dep:mix:lim, part (ii): the dual lower bound for the deficit (mixlim, 11 Dec 2026).

Statement in words (document: Lemma depP:mix:limits-prop:dual(b), applied to a floor): for a law G on [0,∞)
with mean μ, n ≥ 2, a coupling X_1..X_n of n copies of G with X_1+...+X_n ≥ L a.s., and t ≥ 0 with
n t < L:
  n E(X - (L - (n-1) t))_+ - n E(t - X)_+ ≤ n μ - L.
Lean: `MixLim.dual_floor` (general G, `MixWeak.LossLaw G`), with E(·) = Bochner integral against G,
μ = `MixWeak.mean G`, and `MixWeak.IsCoupling P G n X` the coupling (X_i measurable, P ∘ X_i⁻¹ = G).
Difference from the document: none in content. The document's proof (dual inequality (b)/(a)) is used
pointwise: c(x) = max(t, min(x, b)) with b = L - (n-1)t satisfies c(x) = x - (x-b)_+ + (t-x)_+ and
Σ_i c(X_i) ≥ L on the event {Σ X_i ≥ L}. Auxiliary lemma `sum_cap_ge` proves that pointwise step.
-/
import LumpA
import MixWeakA

open MeasureTheory Set Filter Finset
open scoped ENNReal

namespace MixLim

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

lemma cap_identity {t b x : ℝ} (htb : t ≤ b) :
    max t (min x b) = x - max (x - b) 0 + max (t - x) 0 := by
  rcases le_total x t with h1 | h1 <;> rcases le_total x b with h2 | h2 <;>
    simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- the pointwise step: if the sum of the `x_i` is at least `L` and `n t < L`, then the sum of the
capped values `max(t, min(x_i, b))`, `b = L - (n-1) t`, is at least `L` -/
lemma sum_cap_ge (n : ℕ) (x : Fin n → ℝ) {t L : ℝ} (ht : 0 ≤ t) (hsum : L ≤ ∑ i, x i)
    (hLt : (n : ℝ) * t < L) :
    L ≤ ∑ i, max t (min (x i) (L - ((n : ℝ) - 1) * t)) := by
  set b := L - ((n : ℝ) - 1) * t with hb
  have htb : t ≤ b := by
    have : b - t = L - (n : ℝ) * t := by rw [hb]; ring
    linarith
  by_cases h : ∃ j, b < x j
  · obtain ⟨j, hj⟩ := h
    have hgen : ∀ i, t + (if i = j then b - t else 0) ≤ max t (min (x i) b) := by
      intro i
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, min_eq_right hj.le]
        have : b ≤ max t b := le_max_right _ _
        linarith
      · rw [if_neg hij, add_zero]
        exact le_max_left _ _
    have h1 := Finset.sum_le_sum (s := univ) (fun i _ => hgen i)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ j (fun _ => b - t)] at h1
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have : b - t = L - (n : ℝ) * t := by rw [hb]; ring
    linarith
  · simp only [not_exists, not_lt] at h
    calc L ≤ ∑ i, x i := hsum
      _ ≤ ∑ i, max t (min (x i) b) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [min_eq_left (h i)]
        exact le_max_right _ _

/-- **dual lower bound** for the deficit (document: depP:mix:limits-prop:dual(b) applied to a floor) -/
theorem dual_floor {G : Measure ℝ} (hG : MixWeak.LossLaw G) {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : MixWeak.IsCoupling P G n X) {L t : ℝ} (ht : 0 ≤ t)
    (hL : ∀ᵐ ω ∂P, L ≤ ∑ i, X i ω) (hlt : (n : ℝ) * t < L) :
    (n : ℝ) * ∫ x, max (x - (L - ((n : ℝ) - 1) * t)) 0 ∂G - (n : ℝ) * ∫ x, max (t - x) 0 ∂G
      ≤ (n : ℝ) * MixWeak.mean G - L := by
  have hprob := hG.prob
  set b := L - ((n : ℝ) - 1) * t with hb
  have htb : t ≤ b := by
    have : b - t = L - (n : ℝ) * t := by rw [hb]; ring
    linarith
  have hI1 : Integrable (fun x => max (x - b) 0) G := MixWeak.integrable_stop hG b
  have hI2 : Integrable (fun x => max (t - x) 0) G :=
    ((integrable_const t).sub hG.integrable).pos_part
  have hcI : Integrable (fun x => max t (min x b)) G := by
    have h := (hG.integrable.sub hI1).add hI2
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    exact (cap_identity htb).symm
  have hmeas : ∀ i, Measurable (X i) := fun i => (hX i).1
  have hcm : Measurable (fun x => max t (min x b)) := by fun_prop
  have hint_i : ∀ i, ∫ ω, max t (min (X i ω) b) ∂P = ∫ x, max t (min x b) ∂G := by
    intro i
    have h := integral_map (μ := P) (hmeas i).aemeasurable
      (f := fun x => max t (min x b)) (by rw [(hX i).2]; exact hcm.aestronglyMeasurable)
    rw [(hX i).2] at h
    exact h.symm
  have hintP : ∀ i, Integrable (fun ω => max t (min (X i ω) b)) P := by
    intro i
    exact (integrable_map_measure (by rw [(hX i).2]; exact hcI.aestronglyMeasurable)
      (hmeas i).aemeasurable).1 (by rw [(hX i).2]; exact hcI)
  have hsumI : ∫ ω, ∑ i, max t (min (X i ω) b) ∂P = (n : ℝ) * ∫ x, max t (min x b) ∂G := by
    rw [integral_finsetSum _ (fun i _ => hintP i)]
    simp only [hint_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpt : ∀ᵐ ω ∂P, L ≤ ∑ i, max t (min (X i ω) b) :=
    hL.mono fun ω hω => sum_cap_ge n (fun i => X i ω) ht hω hlt
  have hLle : L ≤ ∫ ω, ∑ i, max t (min (X i ω) b) ∂P := by
    have hfs : Integrable (fun ω => ∑ i, max t (min (X i ω) b)) P :=
      integrable_finsetSum _ fun i _ => hintP i
    have := integral_mono_ae (integrable_const L) hfs hpt
    simpa using this
  have hcG : ∫ x, max t (min x b) ∂G
      = MixWeak.mean G - ∫ x, max (x - b) 0 ∂G + ∫ x, max (t - x) 0 ∂G := by
    have hfun : (fun x => max t (min x b)) = fun x => (x - max (x - b) 0) + max (t - x) 0 :=
      funext fun x => cap_identity htb
    have hA : Integrable (fun x => x - max (x - b) 0) G := hG.integrable.sub hI1
    rw [hfun, integral_add hA hI2, integral_sub hG.integrable hI1]
    rfl
  rw [hsumI, hcG] at hLle
  have expand : (n : ℝ) * (MixWeak.mean G - ∫ x, max (x - b) 0 ∂G + ∫ x, max (t - x) 0 ∂G)
      = (n : ℝ) * MixWeak.mean G - (n : ℝ) * ∫ x, max (x - b) 0 ∂G
        + (n : ℝ) * ∫ x, max (t - x) 0 ∂G := by ring
  rw [expand] at hLle
  linarith

end

end MixLim
