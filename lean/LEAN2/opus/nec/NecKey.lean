/-
eq:layer:nec (APPROACH/claims/eq.tex, Theorem eq:layer:nec), file NecKey (opus/nec):
the deterministic core of the proof of Theorem eq:layer:nec (proofs/eq.tex, "Necessity").

`key` : under the hypotheses of the theorem, for every n ≥ 2 there are 0 ≤ c ≤ e, f ≤ d ≤ 1 with
e + f = c + d and h(e) + h(f) < g_n(c) + g_n(d), g_n = □^n h.

Proof as in the document, with one reorganisation: put s = min(1, 5t0/4) > t0. h is not concave on
[0,s]. Either g_n = h on [0,s] (then Step 1: a strict midpoint failure c < m < d inside [0,s],
e = f = m), or some d ∈ [0,s] has g_n(d) ≠ h(d); then d ∈ (t0, 5t0/4] and Step 2 runs with this d
(the document's z*, Z are not needed: Step 1 is applied to [0,s] directly).
Step 2: g_n(d) ≥ h(x) + h(y), x + y = d, 0 < y ≤ d/2 < t0 (NecBox.box_two_parts; y > 0 because
g_n(d) ≠ h(d)).  2a: c = t0 - y, e = x, f = t0.  2b: c = t0 - y + ε, e = x, f = t0 + ε with
ε ∈ (0, min(y, d - t0)) and h(t0+ε) - h(t0) < kε, which exists because the liminf is < k.
-/
import NecConc

open Set Filter
open scoped Topology

namespace LayerNec
open EqBase LayerOpus

variable {h : ℝ → ℝ}

theorem key (hw : IsWeight h) (hc : ContinuousOn h (Icc 0 1))
    (hτ : ∃ τ ∈ Ioo (0:ℝ) 1, ConcaveOn ℝ (Icc 0 τ) h) (hnc : ¬ ConcaveOn ℝ (Icc 0 1) h)
    (hND : ND h) {n : ℕ} (hn : 2 ≤ n) :
    ∃ c e f d : ℝ, 0 ≤ c ∧ c ≤ e ∧ e ≤ d ∧ c ≤ f ∧ f ≤ d ∧ d ≤ 1 ∧ e + f = c + d ∧
      h e + h f < boxn n h c + boxn n h d := by
  obtain ⟨τ, hτ01, hτc⟩ := hτ
  obtain ⟨hτt, ht1, hcc, hbeyond⟩ := tConc_facts hc hτ01 hτc hnc
  unfold ND at hND
  set t0 := tConc h with ht0
  have hpos : 0 < t0 := lt_of_lt_of_le hτ01.1 hτt
  have hne : t0 ≠ 0 := hpos.ne'
  have hn1 : 1 ≤ n := by omega
  set s := min 1 (5/4 * t0) with hs
  have hs1 : s ≤ 1 := min_le_left _ _
  have hts : t0 < s := lt_min ht1 (by linarith)
  have hs54 : s ≤ 5/4 * t0 := min_le_right _ _
  have hns : ¬ ConcaveOn ℝ (Icc 0 s) h := hbeyond s ⟨by linarith, hs1⟩ hts
  by_cases hZ : ∀ u ∈ Icc 0 s, boxn n h u = h u
  · -- Step 1
    obtain ⟨c, m, d, hc0, hcm, hmd, hds, hmid, hlt⟩ := mid_fail hc hs1 hns
    refine ⟨c, m, m, d, hc0, hcm.le, hmd.le, hcm.le, hmd.le, hds.trans hs1, by linarith, ?_⟩
    rw [hZ c ⟨hc0, by linarith⟩, hZ d ⟨by linarith, hds⟩]
    linarith
  push_neg at hZ
  obtain ⟨d, hd, hdne⟩ := hZ
  have hd1 : d ∈ Icc (0:ℝ) 1 := ⟨hd.1, hd.2.trans hs1⟩
  have htd : t0 < d := by
    by_contra hle
    push_neg at hle
    exact hdne (boxn_eq_of_conc hw hn1 ht1.le hcc ⟨hd.1, hle⟩)
  obtain ⟨y, hy0, hyd, hlow⟩ := box_two_parts hw hc hn1 hcc hd1 (by linarith [hd.2])
  have hypos : 0 < y := by
    rcases hy0.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      apply hdne
      rw [← h1, sub_zero, hw.zero, add_zero] at hlow
      exact le_antisymm (boxn_le_self hw hn1 hd1) hlow
  have hyt : y < t0 := by linarith [hd.2]
  have hcc0 : ∀ c ∈ Icc 0 t0, boxn n h c = h c := fun c hc' =>
    boxn_eq_of_conc hw hn1 ht1.le hcc hc'
  rcases hND with hna | ⟨haff, hlim⟩
  · -- Step 2a
    have hstrict : h t0 < h y + h (t0 - y) := by
      by_contra hge
      push_neg at hge
      exact hna ⟨h t0 / t0, 0, fun z hz => by
        rw [linear_of_split hpos hcc hw.zero hypos hyt hge z hz]; ring⟩
    refine ⟨t0 - y, d - y, t0, d, by linarith, by linarith, by linarith, by linarith, htd.le,
      hd1.2, by ring, ?_⟩
    rw [hcc0 (t0 - y) ⟨by linarith, by linarith⟩]
    linarith
  · -- Step 2b
    obtain ⟨a, b, hab⟩ := haff
    have hb0 : b = 0 := by
      have := hab 0 ⟨le_rfl, hpos.le⟩
      rw [hw.zero] at this
      linarith
    set k := h t0 / t0 with hk
    have ha : a = k := by
      have := hab t0 ⟨hpos.le, le_rfl⟩
      rw [hk, this, hb0, add_zero, mul_div_cancel_right₀ _ hne]
    have hlin : ∀ z ∈ Icc 0 t0, h z = k * z := by
      intro z hz
      rw [hab z hz, hb0, ha, add_zero]
    have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlim
    have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 (min y (d - t0)) :=
      Ioo_mem_nhdsGT (lt_min hypos (by linarith))
    obtain ⟨ε, hq, hε⟩ := (hfreq.and_eventually hev).exists
    rw [EReal.coe_lt_coe_iff] at hq
    have hεpos : 0 < ε := hε.1
    have hε1 : ε ≤ y := hε.2.le.trans (min_le_left _ _)
    have hε2 : ε ≤ d - t0 := hε.2.le.trans (min_le_right _ _)
    have hinc : h (t0 + ε) - h t0 < k * ε := by
      rwa [div_lt_iff₀ hε.1] at hq
    refine ⟨t0 - y + ε, d - y, t0 + ε, d, by linarith, by linarith, by linarith, by linarith,
      by linarith, hd1.2, by ring, ?_⟩
    have hcm : t0 - y + ε ∈ Icc 0 t0 := ⟨by linarith, by linarith⟩
    rw [hcc0 _ hcm, hlin _ hcm]
    have h1 := hlin y ⟨hy0, hyt.le⟩
    have h2 := hlin t0 ⟨hpos.le, le_rfl⟩
    have e : k * (t0 - y + ε) = k * t0 - k * y + k * ε := by ring
    linarith

end LayerNec
