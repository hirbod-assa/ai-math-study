/-
eq:layer:nec (APPROACH/claims/eq.tex, Theorem eq:layer:nec), file NecConc (opus/nec):
the definitions of the theorem (t0, affine, (ND), inverse-S) and the real-analysis facts about h.

Document objects:
* t0 = sup{t : h concave on [0,t]}  -> `tConc h := sSup {t ∈ [0,1] | ConcaveOn ℝ (Icc 0 t) h}`
  (h is defined on [0,1] in the document, so t ranges over [0,1]).
* "h affine on S"                    -> `IsAffineOn h S := ∃ a b, ∀ t ∈ S, h t = a*t + b`.
* (ND): either h is not affine on [0,t0], or h is affine on [0,t0] and
  liminf_{ε↓0} (h(t0+ε)-h(t0))/ε < k = h(t0)/t0         -> `ND h`, the liminf taken in EReal along
  𝓝[>] 0 (so it is the honest liminf, possibly -∞; no junk value of a real liminf).
* inverse-S: continuous, concave on [0,τ] and convex on [τ,1] for some τ ∈ (0,1), neither concave
  nor convex (on [0,1])               -> `IsInvS h`.

Proved here:
* `tConc_facts` : τ ≤ t0 < 1, h concave on the closed [0,t0], and not concave on [0,t] for t ∈ (t0,1]
  (proof text: "concavity on [0,t] for all t<t0 and continuity give concavity on [0,t0]").
* `mid_fail`    : a continuous h that is not concave on [0,s] has c < m < d in [0,s] with
  m = (c+d)/2 and 2h(m) < h(c)+h(d) (proof text: "a continuous midpoint-concave function is
  concave"; proved directly by minimising h minus a chord).
* `chord_le`, `linear_of_split` : for h concave on [0,t0] with h(0)=0, h ≥ chord, and
  h(t0) ≥ h(y)+h(t0-y) for one y ∈ (0,t0) forces h(t) = (h(t0)/t0) t on [0,t0] (Step 2a).
-/
import NecBox
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Order.OrderClosed

open Set Filter
open scoped Topology

namespace LayerNec
open EqBase LayerOpus

/-- the set {t ∈ [0,1] : h concave on [0,t]} -/
def concSet (h : ℝ → ℝ) : Set ℝ := {t ∈ Icc (0:ℝ) 1 | ConcaveOn ℝ (Icc 0 t) h}

/-- `t0 = sup{t : h concave on [0,t]}` -/
noncomputable def tConc (h : ℝ → ℝ) : ℝ := sSup (concSet h)

/-- `h` is affine on `S` -/
def IsAffineOn (h : ℝ → ℝ) (S : Set ℝ) : Prop := ∃ a b : ℝ, ∀ t ∈ S, h t = a * t + b

/-- the non-degeneracy condition (ND) of Theorem eq:layer:nec -/
def ND (h : ℝ → ℝ) : Prop :=
  ¬ IsAffineOn h (Icc 0 (tConc h)) ∨
  (IsAffineOn h (Icc 0 (tConc h)) ∧
    liminf (fun ε : ℝ => (((h (tConc h + ε) - h (tConc h)) / ε : ℝ) : EReal)) (𝓝[>] 0)
      < ((h (tConc h) / tConc h : ℝ) : EReal))

/-- inverse-S, as in the claims file -/
def IsInvS (h : ℝ → ℝ) : Prop :=
  ContinuousOn h (Icc 0 1) ∧
  (∃ τ ∈ Ioo (0:ℝ) 1, ConcaveOn ℝ (Icc 0 τ) h ∧ ConvexOn ℝ (Icc τ 1) h) ∧
  ¬ ConcaveOn ℝ (Icc 0 1) h ∧ ¬ ConvexOn ℝ (Icc 0 1) h

variable {h : ℝ → ℝ}

lemma tend_scale (hc : ContinuousOn h (Icc 0 1)) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    Tendsto (fun r : ℝ => h (r * z)) (𝓝[<] 1) (𝓝 (h z)) := by
  have hlim : Tendsto (fun r : ℝ => r * z) (𝓝[<] 1) (𝓝[Icc 0 1] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => r * z) (𝓝 1) (𝓝 (1 * z)) :=
        (continuous_id.mul continuous_const).tendsto 1
      rw [one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
      exact ⟨mul_nonneg hr.1.le hz.1, by nlinarith [hr.2, hz.2, hz.1, hr.1]⟩
  exact (hc z hz).tendsto.comp hlim

theorem tConc_facts (hc : ContinuousOn h (Icc 0 1)) {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hτc : ConcaveOn ℝ (Icc 0 τ) h) (hnc : ¬ ConcaveOn ℝ (Icc 0 1) h) :
    τ ≤ tConc h ∧ tConc h < 1 ∧ ConcaveOn ℝ (Icc 0 (tConc h)) h ∧
      ∀ t ∈ Icc (0:ℝ) 1, tConc h < t → ¬ ConcaveOn ℝ (Icc 0 t) h := by
  have hbdd : BddAbove (concSet h) := ⟨1, fun t ht => ht.1.2⟩
  have hmem : τ ∈ concSet h := ⟨⟨hτ.1.le, hτ.2.le⟩, hτc⟩
  have hne : (concSet h).Nonempty := ⟨τ, hmem⟩
  have hτt : τ ≤ tConc h := le_csSup hbdd hmem
  have ht1 : tConc h ≤ 1 := csSup_le hne (fun t ht => ht.1.2)
  have hpos : 0 < tConc h := lt_of_lt_of_le hτ.1 hτt
  -- concavity on the closed interval
  have hcc : ConcaveOn ℝ (Icc 0 (tConc h)) h := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans ht1⟩
    have hy1 : y ∈ Icc (0:ℝ) 1 := ⟨hy.1, hy.2.trans ht1⟩
    have hm1 : a * x + b * y ∈ Icc (0:ℝ) 1 := by
      constructor
      · nlinarith [hx.1, hy.1]
      · nlinarith [hx1.2, hy1.2, hx.1, hy.1]
    have hF : Tendsto (fun r : ℝ => a * h (r * x) + b * h (r * y)) (𝓝[<] 1)
        (𝓝 (a * h x + b * h y)) :=
      ((tend_scale hc hx1).const_mul a).add ((tend_scale hc hy1).const_mul b)
    have hG := tend_scale hc hm1
    refine le_of_tendsto_of_tendsto hF hG ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
    have hrt : r * tConc h < tConc h := by nlinarith [hr.2]
    obtain ⟨t', ht', hlt⟩ := exists_lt_of_lt_csSup hne hrt
    have hrx : r * x ∈ Icc 0 t' := ⟨mul_nonneg hr.1.le hx.1, by nlinarith [hx.2, hr.1]⟩
    have hry : r * y ∈ Icc 0 t' := ⟨mul_nonneg hr.1.le hy.1, by nlinarith [hy.2, hr.1]⟩
    have := ht'.2.2 hrx hry ha hb hab
    simp only [smul_eq_mul] at this
    have e : a * (r * x) + b * (r * y) = r * (a * x + b * y) := by ring
    rw [e] at this
    exact this
  have hlt1 : tConc h < 1 := by
    rcases ht1.lt_or_eq with h1 | h1
    · exact h1
    · rw [h1] at hcc; exact absurd hcc hnc
  refine ⟨hτt, hlt1, hcc, fun t ht htt hct => ?_⟩
  have : t ≤ tConc h := le_csSup hbdd ⟨ht, hct⟩
  linarith

/-! ## A strict midpoint failure -/

lemma mid_fail_aux (hc : ContinuousOn h (Icc 0 1)) {s : ℝ} (hs1 : s ≤ 1) {x y a b : ℝ}
    (hx : x ∈ Icc 0 s) (hy : y ∈ Icc 0 s) (hxy : x < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hlt : h (a * x + b * y) < a * h x + b * h y) :
    ∃ c m d : ℝ, 0 ≤ c ∧ c < m ∧ m < d ∧ d ≤ s ∧ m - c = d - m ∧ 2 * h m < h c + h d := by
  set k := (h y - h x) / (y - x) with hk
  have hyx : 0 < y - x := by linarith
  have hyxne : y - x ≠ 0 := hyx.ne'
  let ψ : ℝ → ℝ := fun t => h t - (h x + k * (t - x))
  have hsub : Icc x y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 (hy.2.trans hs1)
  have hcont : ContinuousOn ψ (Icc x y) :=
    (hc.mono hsub).sub (Continuous.continuousOn (by fun_prop))
  obtain ⟨m, hm, hmin⟩ := (isCompact_Icc : IsCompact (Icc x y)).exists_isMinOn
    (nonempty_Icc.2 hxy.le) hcont
  have hmin' : ∀ t ∈ Icc x y, ψ m ≤ ψ t := fun t ht => isMinOn_iff.1 hmin t ht
  have hψx : ψ x = 0 := by simp [ψ]
  have hψy : ψ y = 0 := by
    simp only [ψ, hk]; rw [div_mul_cancel₀ _ hyxne]; ring
  set m0 := a * x + b * y with hm0def
  have hm0 : m0 ∈ Icc x y := by
    refine ⟨?_, ?_⟩
    · calc x = a * x + b * x := by rw [← add_mul, hab, one_mul]
        _ ≤ m0 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy.le hb)
    · calc m0 ≤ a * y + b * y := add_le_add (mul_le_mul_of_nonneg_left hxy.le ha) le_rfl
        _ = y := by rw [← add_mul, hab, one_mul]
  have hψm0 : ψ m0 < 0 := by
    have e : k * (m0 - x) = b * (h y - h x) := by
      have : m0 - x = b * (y - x) := by rw [hm0def]; linear_combination x * hab
      rw [this, hk, div_mul_eq_mul_div, div_eq_iff hyxne]; ring
    have : ψ m0 = h m0 - (a * h x + b * h y) := by
      simp only [ψ]; rw [e]; linear_combination (h x) * hab
    rw [this]; linarith
  have hneg : ψ m < 0 := lt_of_le_of_lt (hmin' m0 hm0) hψm0
  have hmx : x < m := by
    rcases hm.1.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hneg; linarith
  have hmy : m < y := by
    rcases hm.2.lt_or_eq with h1 | h1
    · exact h1
    · rw [h1] at hneg; linarith
  set δ := min (m - x) (y - m) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ m - x := min_le_left _ _
  have hδ2 : δ ≤ y - m := min_le_right _ _
  have hc' : m - δ ∈ Icc x y := ⟨by linarith, by linarith⟩
  have hd' : m + δ ∈ Icc x y := ⟨by linarith, by linarith⟩
  have k1 := hmin' _ hc'
  have k2 := hmin' _ hd'
  have hstrict : 2 * ψ m < ψ (m - δ) + ψ (m + δ) := by
    rcases le_total (m - x) (y - m) with h1 | h1
    · have : δ = m - x := min_eq_left h1
      have e : m - δ = x := by linarith
      rw [e, hψx]; linarith
    · have : δ = y - m := min_eq_right h1
      have e : m + δ = y := by linarith
      rw [e, hψy]; linarith
  refine ⟨m - δ, m, m + δ, by linarith [hx.1], by linarith, by linarith,
    by linarith [hy.2], by ring, ?_⟩
  simp only [ψ] at hstrict
  linarith

theorem mid_fail (hc : ContinuousOn h (Icc 0 1)) {s : ℝ} (hs1 : s ≤ 1)
    (hnc : ¬ ConcaveOn ℝ (Icc 0 s) h) :
    ∃ c m d : ℝ, 0 ≤ c ∧ c < m ∧ m < d ∧ d ≤ s ∧ m - c = d - m ∧ 2 * h m < h c + h d := by
  have : ∃ x ∈ Icc 0 s, ∃ y ∈ Icc 0 s, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      h (a * x + b * y) < a * h x + b * h y := by
    by_contra hne
    push_neg at hne
    exact hnc ⟨convex_Icc 0 s, fun x hx y hy a b ha hb hab => by
      simpa [smul_eq_mul] using hne x hx y hy a b ha hb hab⟩
  obtain ⟨x, hx, y, hy, a, b, ha, hb, hab, hlt⟩ := this
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact mid_fail_aux hc hs1 hx hy hxy ha hb hab hlt
  · rw [← hxy] at hlt
    have e : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
    have e2 : a * h x + b * h x = h x := by rw [← add_mul, hab, one_mul]
    rw [e, e2] at hlt; exact absurd hlt (lt_irrefl _)
  · refine mid_fail_aux hc hs1 hy hx hxy hb ha (by linarith) ?_
    rw [add_comm (b * y), add_comm (b * h y)]; exact hlt

/-! ## The chord of a concave piece -/

lemma chord_le {t0 : ℝ} (hpos : 0 < t0) (hcc : ConcaveOn ℝ (Icc 0 t0) h) (h0 : h 0 = 0)
    {z : ℝ} (hz : z ∈ Icc 0 t0) : h t0 / t0 * z ≤ h z := by
  have hne : t0 ≠ 0 := hpos.ne'
  have h0m : (0:ℝ) ∈ Icc 0 t0 := ⟨le_rfl, hpos.le⟩
  have htm : t0 ∈ Icc 0 t0 := ⟨hpos.le, le_rfl⟩
  have hz1 : z / t0 ≤ 1 := (div_le_one hpos).2 hz.2
  have k := hcc.2 h0m htm (by linarith : 0 ≤ 1 - z / t0)
    (div_nonneg hz.1 hpos.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, h0] at k
  have e : z / t0 * t0 = z := div_mul_cancel₀ z hne
  rw [e] at k
  have e2 : h t0 / t0 * z = z / t0 * h t0 := by ring
  linarith

/-- Step 2a: if h(t0) ≥ h(y) + h(t0-y) for some y ∈ (0,t0), then h is linear on [0,t0] -/
theorem linear_of_split {t0 : ℝ} (hpos : 0 < t0) (hcc : ConcaveOn ℝ (Icc 0 t0) h) (h0 : h 0 = 0)
    {y : ℝ} (hy0 : 0 < y) (hyt : y < t0) (hge : h y + h (t0 - y) ≤ h t0) :
    ∀ z ∈ Icc 0 t0, h z = h t0 / t0 * z := by
  have hne : t0 ≠ 0 := hpos.ne'
  set k := h t0 / t0 with hk
  have hkt : h t0 = k * t0 := by rw [hk, div_mul_cancel₀ _ hne]
  have hym : y ∈ Icc 0 t0 := ⟨hy0.le, hyt.le⟩
  have h1 : k * y ≤ h y := chord_le hpos hcc h0 hym
  have h2 : k * (t0 - y) ≤ h (t0 - y) :=
    chord_le hpos hcc h0 (⟨by linarith, by linarith⟩ : t0 - y ∈ Icc 0 t0)
  have hyk : h y = k * y := by
    apply le_antisymm _ h1
    have : k * (t0 - y) = k * t0 - k * y := by ring
    linarith
  intro z hz
  refine le_antisymm ?_ (chord_le hpos hcc h0 hz)
  have htm : t0 ∈ Icc 0 t0 := ⟨hpos.le, le_rfl⟩
  have h0m : (0:ℝ) ∈ Icc 0 t0 := ⟨le_rfl, hpos.le⟩
  rcases lt_trichotomy z y with hzy | hzy | hzy
  · -- y = λ z + (1-λ) t0
    have hd : 0 < t0 - z := by linarith
    have hdne : t0 - z ≠ 0 := hd.ne'
    set l := (t0 - y) / (t0 - z) with hl
    have hl0 : 0 < l := div_pos (by linarith) hd
    have hl1 : l ≤ 1 := (div_le_one hd).2 (by linarith)
    have k1 := hcc.2 hz htm hl0.le (by linarith : 0 ≤ 1 - l) (by ring)
    simp only [smul_eq_mul] at k1
    have e0 : l * (t0 - z) = t0 - y := by rw [hl, div_mul_cancel₀ _ hdne]
    have e : l * z + (1 - l) * t0 = y := by linear_combination (-1:ℝ) * e0
    rw [e, hyk, hkt] at k1
    have : l * (h z - k * z) ≤ 0 := by
      have : k * y = k * (l * z + (1 - l) * t0) := by rw [e]
      nlinarith
    have := (mul_nonpos_iff.1 this)
    rcases this with ⟨_, h3⟩ | ⟨h3, _⟩
    · linarith
    · linarith
  · rw [hzy, hyk]
  · have hzp : 0 < z := by linarith
    have hzne : z ≠ 0 := hzp.ne'
    set l := y / z with hl
    have hl0 : 0 < l := div_pos hy0 hzp
    have hl1 : l ≤ 1 := (div_le_one hzp).2 hzy.le
    have k1 := hcc.2 hz h0m hl0.le (by linarith : 0 ≤ 1 - l) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, h0] at k1
    have e : l * z = y := by rw [hl, div_mul_cancel₀ _ hzne]
    rw [e, hyk] at k1
    have : l * (h z - k * z) ≤ 0 := by
      have : k * y = k * (l * z) := by rw [e]
      nlinarith
    rcases mul_nonpos_iff.1 this with ⟨_, h3⟩ | ⟨h3, _⟩
    · linarith
    · linarith

end LayerNec
