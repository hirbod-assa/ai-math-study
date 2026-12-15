/-
# rm:prud:reach, first sentence: the strict margin lemma (Lemma `rmP:prud:margin`)

Finite-sum form.  `X` has atoms `SF` with masses `pF`, `Y` has atoms `SG` with masses `pG`
(all positive, total one), `T = Y + d`.  From `E X ≤ E Y` and `π_X ≤ π_Y` (the stop-loss form
of `X ≤_3 Y`):
* `max X ≤ max Y` (`xb_le_yb`);
* `D = π_T - π_X` is bounded below by some `M > 0` on `(-∞, max X]` (`margin`).
-/
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace RMReach2

open Finset

noncomputable section

/-- squared stop-loss transform of a finitely supported law, shifted by `d` -/
def piS (S : Finset ℝ) (p : ℝ → ℝ) (d c : ℝ) : ℝ := ∑ y ∈ S, p y * (max (y + d - c) 0) ^ 2

theorem continuous_piS (S : Finset ℝ) (p : ℝ → ℝ) (d : ℝ) : Continuous (piS S p d) := by
  unfold piS
  exact continuous_finsetSum _ fun i _ => by fun_prop

theorem piS_mono_d (S : Finset ℝ) {p : ℝ → ℝ} (hp : ∀ y ∈ S, 0 ≤ p y) {d d' : ℝ} (h : d ≤ d')
    (c : ℝ) : piS S p d c ≤ piS S p d' c := by
  unfold piS
  refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hp y hy)
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2

/-- the atom `y` of `S` contributes at least `p y ((y + d - c)_+)^2` -/
theorem piS_ge_term (S : Finset ℝ) {p : ℝ → ℝ} (hp : ∀ y ∈ S, 0 ≤ p y) {y : ℝ} (hy : y ∈ S)
    (d c : ℝ) : p y * (max (y + d - c) 0) ^ 2 ≤ piS S p d c :=
  single_le_sum (f := fun y => p y * (max (y + d - c) 0) ^ 2)
    (fun z hz => mul_nonneg (hp z hz) (sq_nonneg _)) hy

/-- below all atoms the transform is a quadratic in `c` -/
theorem piS_below (S : Finset ℝ) (p : ℝ → ℝ) (d c : ℝ) (hc : ∀ y ∈ S, c ≤ y + d) :
    piS S p d c = ∑ y ∈ S, p y * (y + d - c) ^ 2 := by
  unfold piS
  exact sum_congr rfl fun y hy => by rw [max_eq_left (by linarith [hc y hy])]

theorem xb_le_yb {SF SG : Finset ℝ} {pF pG : ℝ → ℝ} (hF : ∀ x ∈ SF, 0 < pF x)
    (hG : ∀ y ∈ SG, 0 ≤ pG y) (hSF : SF.Nonempty) (hSG : SG.Nonempty)
    (hpi : ∀ s, piS SF pF 0 s ≤ piS SG pG 0 s) : SF.max' hSF ≤ SG.max' hSG := by
  by_contra hlt
  push_neg at hlt
  set xb := SF.max' hSF
  set yb := SG.max' hSG
  have h1 : pF xb * (max (xb + 0 - yb) 0) ^ 2 ≤ piS SF pF 0 yb :=
    piS_ge_term SF (fun x hx => (hF x hx).le) (SF.max'_mem hSF) 0 yb
  have h2 : piS SG pG 0 yb = 0 := by
    unfold piS
    refine sum_eq_zero fun y hy => ?_
    rw [max_eq_right (by linarith [SG.le_max' y hy])]; ring
  have h3 : 0 < pF xb * (max (xb + 0 - yb) 0) ^ 2 := by
    have := hF xb (SF.max'_mem hSF)
    rw [max_eq_left (by linarith)]
    have : 0 < (xb + 0 - yb) ^ 2 := by nlinarith
    positivity
  have := hpi yb
  linarith

/-- **strict margin lemma.** -/
theorem margin {SF SG : Finset ℝ} {pF pG : ℝ → ℝ} (hF : ∀ x ∈ SF, 0 < pF x)
    (hG : ∀ y ∈ SG, 0 < pG y) (hF1 : ∑ x ∈ SF, pF x = 1) (hG1 : ∑ y ∈ SG, pG y = 1)
    (hSF : SF.Nonempty) (hSG : SG.Nonempty)
    (hmean : ∑ x ∈ SF, pF x * x ≤ ∑ y ∈ SG, pG y * y)
    (hpi : ∀ s, piS SF pF 0 s ≤ piS SG pG 0 s) {d : ℝ} (hd : 0 < d) :
    ∃ M > 0, ∀ c ≤ SF.max' hSF, M ≤ piS SG pG d c - piS SF pF 0 c := by
  set xb := SF.max' hSF
  set yb := SG.max' hSG
  have hxy : xb ≤ yb := xb_le_yb hF (fun y hy => (hG y hy).le) hSF hSG hpi
  set D := fun c => piS SG pG d c - piS SF pF 0 c
  -- positivity of `D` below `max X`
  have hpos : ∀ c ≤ xb, 0 < D c := by
    intro c hc
    have m1 := piS_mono_d SG (fun y hy => (hG y hy).le) hd.le c
    have hq := hG yb (SG.max'_mem hSG)
    -- the top atom gives a strict increase
    have hstrict : piS SG pG 0 c < piS SG pG d c := by
      unfold piS
      refine sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left ?_ (hG y hy).le)
        ⟨yb, SG.max'_mem hSG, mul_lt_mul_of_pos_left ?_ hq⟩
      · exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
      · rw [max_eq_left (by linarith : (0:ℝ) ≤ yb + d - c)]
        rcases le_total (yb + 0 - c) 0 with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; nlinarith
    have := hpi c
    simp only [D]; linarith
  -- below all atoms `D` is non-increasing in `c`
  set c0 := min (SF.min' hSF) (SG.min' hSG)
  have hc0x : c0 ≤ xb := (min_le_left _ _).trans (SF.min'_le _ (SF.max'_mem hSF))
  have hbelow : ∀ c ≤ c0, D c0 ≤ D c := by
    intro c hc
    have hXc : ∀ x ∈ SF, c0 ≤ x + 0 := fun x hx => by
      have := SF.min'_le x hx; have := min_le_left (SF.min' hSF) (SG.min' hSG); linarith
    have hYc : ∀ y ∈ SG, c0 ≤ y + d := fun y hy => by
      have := SG.min'_le y hy; have := min_le_right (SF.min' hSF) (SG.min' hSG); linarith
    simp only [D]
    rw [piS_below SG pG d c (fun y hy => hc.trans (hYc y hy)),
      piS_below SF pF 0 c (fun x hx => hc.trans (hXc x hx)),
      piS_below SG pG d c0 hYc, piS_below SF pF 0 c0 hXc]
    -- difference = (c0 - c) * (2 (E Y + d) - 2 E X)
    have e1 : ∑ y ∈ SG, pG y * (y + d - c) ^ 2 - ∑ y ∈ SG, pG y * (y + d - c0) ^ 2 =
        (c0 - c) * (2 * ∑ y ∈ SG, pG y * y + (2 * d - c - c0) * ∑ y ∈ SG, pG y) := by
      rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun y _ => by ring
    have e2 : ∑ x ∈ SF, pF x * (x + 0 - c) ^ 2 - ∑ x ∈ SF, pF x * (x + 0 - c0) ^ 2 =
        (c0 - c) * (2 * ∑ x ∈ SF, pF x * x + (- c - c0) * ∑ x ∈ SF, pF x) := by
      rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [hG1] at e1
    rw [hF1] at e2
    have : 0 ≤ (c0 - c) * (2 * ∑ y ∈ SG, pG y * y + 2 * d - 2 * ∑ x ∈ SF, pF x * x) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  -- minimum on the compact window
  have hcont : Continuous D := (continuous_piS SG pG d).sub (continuous_piS SF pF 0)
  obtain ⟨cm, hcm, hmin⟩ := (isCompact_Icc (a := c0) (b := xb)).exists_isMinOn
    (Set.nonempty_Icc.mpr hc0x) hcont.continuousOn
  refine ⟨D cm, hpos cm hcm.2, fun c hc => ?_⟩
  rcases le_total c c0 with h | h
  · exact (hmin (Set.mem_Icc.mpr ⟨le_rfl, hc0x⟩)).trans (hbelow c h)
  · exact hmin (Set.mem_Icc.mpr ⟨h, hc⟩)

end

end RMReach2
