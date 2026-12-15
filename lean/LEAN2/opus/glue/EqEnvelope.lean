/-
EqEnvelope: concave-envelope facts and the contact principle for optimal payoffs at the price P.
Infrastructure for the existence criterion of eq:rdu:gamma (b) (Claude, wave 5, 11 Dec 2026).

Document objects: w a weighting function, wbar its concave envelope (EqBase.IsConcEnv), rho_w the
distortion functional (EqBase.rho), S_Y the survival function (EqBase.surv).

Proved:
* `env_le_one`, `env_one`, `env_ge_id`, `env_mono` : wbar <= 1, wbar(1) = 1, wbar(p) >= p,
  wbar nondecreasing on [0,1].
* `supporting` : for 0 < b < 1 there is a supporting line l(s) = wbar(b) + k (s - b) >= wbar on [0,1].
* `contact_convex` : the contact set {wbar = l} of a supporting line is an interval.
* `contact_ae` (the step "S_Y(s) ∈ T ∩ I_b" of the document's proof of eq:rdu:gamma, in a.e. form):
  if 0 <= Y <= 1, E Y = b and rho_w(Y) = wbar(b), then for Lebesgue-a.e. s in (0,1],
  w(S_Y(s)) = wbar(S_Y(s)) and wbar(S_Y(s)) = l(S_Y(s)). The document uses right-continuity to get
  "every s"; the a.e. form suffices for the criterion and needs no continuity of w.
-/
import EqBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set Filter EqBase

namespace EqEnvelope

variable {w wb : ℝ → ℝ}

lemma env_le_one (hw : IsWeight w) (henv : IsConcEnv w wb) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    wb s ≤ 1 := by
  have h1 : ConcaveOn ℝ (Icc 0 1) (fun _ : ℝ => (1:ℝ)) := by
    simpa using concaveOn_affine (Icc 0 1) (convex_Icc 0 1) 1 0
  exact henv.2.2 _ h1 (fun s hs => hw.one ▸ hw.mono hs (by simp) hs.2) s hs

lemma env_one (hw : IsWeight w) (henv : IsConcEnv w wb) : wb 1 = 1 := by
  have h1 : 1 ≤ wb 1 := by have := henv.2.1 1 (by simp); rwa [hw.one] at this
  exact le_antisymm (env_le_one hw henv (by simp)) h1

lemma env_ge_id (hw : IsWeight w) (henv : IsConcEnv w wb) {p : ℝ}
    (hp : p ∈ Icc (0:ℝ) 1) : p ≤ wb p := by
  have h0 : 0 ≤ wb 0 := by have := henv.2.1 0 (by simp); rwa [hw.zero] at this
  have h1 : 1 ≤ wb 1 := by have := henv.2.1 1 (by simp); rwa [hw.one] at this
  have := concave_chord henv.1 le_rfl zero_lt_one le_rfl hp.1 hp.2
  nlinarith [hp.1, hp.2]

lemma env_mono (hw : IsWeight w) (henv : IsConcEnv w wb) : MonotoneOn wb (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hxy.lt_or_eq with h | h
  · rcases hy.2.lt_or_eq with hy1 | hy1
    · have hc := concave_chord henv.1 hx.1 (h.trans hy1) le_rfl hxy hy1.le
      have h1 := env_one hw henv
      have h2 := env_le_one hw henv hx
      -- (1 - y) wb x + (y - x) wb 1 ≤ (1 - x) wb y
      nlinarith
    · subst hy1; rw [env_one hw henv]; exact env_le_one hw henv hx
  · rw [h]

/-- three-slope inequality -/
lemma slope_le (hc : ConcaveOn ℝ (Icc 0 1) wb) {x b t : ℝ} (hx : 0 ≤ x) (hxb : x < b)
    (hbt : b < t) (ht : t ≤ 1) :
    (wb t - wb b) / (t - b) ≤ (wb b - wb x) / (b - x) := by
  have h := concave_chord hc hx (hxb.trans hbt) ht hxb.le hbt.le
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- a supporting line of a concave function at an interior point -/
lemma supporting (hc : ConcaveOn ℝ (Icc 0 1) wb) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ k : ℝ, ∀ s ∈ Icc (0:ℝ) 1, wb s ≤ wb b + k * (s - b) := by
  let S : Set ℝ := (fun x => (wb b - wb x) / (b - x)) '' Ico 0 b
  have hSne : S.Nonempty := ⟨_, 0, ⟨le_rfl, hb0⟩, rfl⟩
  have hlow : ∀ r ∈ S, (wb 1 - wb b) / (1 - b) ≤ r := by
    rintro r ⟨x, hx, rfl⟩
    exact slope_le hc hx.1 hx.2 hb1 le_rfl
  have hSbdd : BddBelow S := ⟨_, hlow⟩
  refine ⟨sInf S, fun s hs => ?_⟩
  rcases lt_trichotomy s b with hsb | hsb | hsb
  · have hk : sInf S ≤ (wb b - wb s) / (b - s) := csInf_le hSbdd ⟨s, ⟨hs.1, hsb⟩, rfl⟩
    rw [le_div_iff₀ (by linarith)] at hk
    nlinarith
  · subst hsb; simp
  · have hk : (wb s - wb b) / (s - b) ≤ sInf S :=
      le_csInf hSne (by rintro r ⟨x, hx, rfl⟩; exact slope_le hc hx.1 hx.2 hsb hs.2)
    rw [div_le_iff₀ (by linarith)] at hk
    nlinarith

/-- the contact set of a supporting line is convex -/
lemma contact_convex (hc : ConcaveOn ℝ (Icc 0 1) wb) {a k : ℝ}
    (hl : ∀ s ∈ Icc (0:ℝ) 1, wb s ≤ a + k * s) {x y s : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1)
    (hxs : x ≤ s) (hsy : s ≤ y) (hwx : wb x = a + k * x) (hwy : wb y = a + k * y) :
    wb s = a + k * s := by
  apply le_antisymm (hl s ⟨hx.trans hxs, hsy.trans hy⟩)
  rcases (hxs.trans hsy).lt_or_eq with hxy | hxy
  · have h := concave_chord hc hx hxy hy hxs hsy
    rw [hwx, hwy] at h
    have hyx : 0 < y - x := by linarith
    nlinarith
  · have h1 : s = x := le_antisymm (hxy ▸ hsy) hxs
    rw [h1, hwx]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **contact principle**: an optimal payoff touches `w = wbar = l` at a.e. layer -/
theorem contact_ae (hw : IsWeight w) (henv : IsConcEnv w wb) {b k : ℝ}
    (hk : ∀ s ∈ Icc (0:ℝ) 1, wb s ≤ wb b + k * (s - b))
    {Y : Ω → ℝ} (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1)
    (hE : ∫ ω, Y ω ∂μ = b) (hrho : rho μ w Y = wb b) :
    ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) 1)),
      w (surv μ Y s) = wb (surv μ Y s) ∧ wb (surv μ Y s) = wb b + k * (surv μ Y s - b) := by
  have hS : IntervalIntegrable (surv μ Y) volume 0 1 := (surv_antitone Y).intervalIntegrable
  have hA : IntervalIntegrable (fun s => w (surv μ Y s)) volume 0 1 :=
    (wsurv_antitone hw Y).intervalIntegrable
  have hB : IntervalIntegrable (fun s => wb (surv μ Y s)) volume 0 1 :=
    (wsurv_antitone' (env_mono hw henv) Y).intervalIntegrable
  have hC : IntervalIntegrable (fun s => wb b + k * (surv μ Y s - b)) volume 0 1 :=
    intervalIntegrable_const.add ((hS.sub intervalIntegrable_const).const_mul k)
  have hAv : ∫ s in (0:ℝ)..1, w (surv μ Y s) = wb b := by
    rw [← rho_eq_interval hw.zero zero_le_one hY1, hrho]
  have hCv : ∫ s in (0:ℝ)..1, (wb b + k * (surv μ Y s - b)) = wb b := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hS.sub intervalIntegrable_const).const_mul k), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hS intervalIntegrable_const, ← integral_eq_surv hYm hY0
      zero_le_one hY1, hE]
    simp
  have hAB : ∀ s, w (surv μ Y s) ≤ wb (surv μ Y s) := fun s => henv.2.1 _ (surv_mem s)
  have hBC : ∀ s, wb (surv μ Y s) ≤ wb b + k * (surv μ Y s - b) := fun s => hk _ (surv_mem s)
  have hBA : ∫ s in (0:ℝ)..1, (wb (surv μ Y s) - w (surv μ Y s)) = 0 := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one hA hB (fun s _ => hAB s)
    have h2 := intervalIntegral.integral_mono_on zero_le_one hB hC (fun s _ => hBC s)
    rw [intervalIntegral.integral_sub hB hA]; linarith
  have hCB : ∫ s in (0:ℝ)..1, (wb b + k * (surv μ Y s - b) - wb (surv μ Y s)) = 0 := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one hA hB (fun s _ => hAB s)
    have h2 := intervalIntegral.integral_mono_on zero_le_one hB hC (fun s _ => hBC s)
    rw [intervalIntegral.integral_sub hC hB]; linarith
  have z1 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
    (Eventually.of_forall fun s => sub_nonneg.2 (hAB s)) (hB.sub hA)).1 hBA
  have z2 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
    (Eventually.of_forall fun s => sub_nonneg.2 (hBC s)) (hC.sub hB)).1 hCB
  filter_upwards [z1, z2] with s h1 h2
  simp only [Pi.zero_apply, sub_eq_zero] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

#print axioms contact_ae

end EqEnvelope
