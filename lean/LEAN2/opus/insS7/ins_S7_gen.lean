/-
ins:thm:S, open points P1-P3 (generic part).  Claim: claims/ins.tex, Theorem ins:thm:S;
proof: proofs/ins.tex, insP:thm:S, Steps 5-6.  Imports ins_S6 (opus/insS6), which imports
ins_S_kkt (opus/insS) and the base haiku/insT0 (`InsB.Setup`, `InsS.Std`, `InsS.KKT`, ...).

This file proves, for an ARBITRARY instance of the standing assumptions (`Setup`, `Std`) with
exponential utility and an optimum of Proposition-B type (built by `InsB.T_ii_core`), what the
bands of the optimum are, when the loss density `m` is chosen as follows (`A = A_T = -T''/T'`):
  * `Gap`  : on a gap `(y1,x2) ⊆ [s0,a]` minus a set `E`: `m = A/α` (no cover, `G*' = m`);
             elsewhere `m = 2 max(A,0)/α + 1` (partial cover on the arc).
  * `Flat` : `m = 2 max(A,0)/α + 1` everywhere and `T'' = 0` on a set `E` of positive measure.
The concrete instances (an explicit `T`, a closed nowhere dense `E`) are in ins_S7_T0.lean.

Also: the TRUE half of the P3 sentence (`threefold_no_band`: a deductible / threefold optimum
has no coinsurance band, in either reading), with no extra hypothesis.
-/
import ins_S6

open MeasureTheory Set intervalIntegral Filter Topology

namespace InsS7
open InsB InsS InsS6

/-! ## small measure-theoretic helpers -/

lemma ae_false_set {A : Set ℝ} (hA : 0 < volume A) (h : ∀ᵐ z, z ∈ A → False) : False := by
  have : volume A = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with z hz hzA
    exact hz hzA
  exact hA.ne' this

lemma vol_Ioo_pos {x y : ℝ} (hxy : x < y) : 0 < volume (Ioo x y) := by
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hxy)

lemma ae_false {x y : ℝ} (hxy : x < y) (h : ∀ᵐ z, z ∈ Ioo x y → False) : False :=
  ae_false_set (vol_Ioo_pos hxy) h

lemma vol_pos_of_ae {A B : Set ℝ} (hA : 0 < volume A) (h : ∀ᵐ z, z ∈ A → z ∈ B) :
    0 < volume B :=
  lt_of_lt_of_le hA (measure_mono_ae h)

variable {S : Setup}

lemma a_lt_one' (R : Std S) : R.a < 1 := by linarith [R.hab, S.hb1]

/-- `A_T = -T''/T'` -/
noncomputable def AT (R : Std S) (z : ℝ) : ℝ := -R.Tpp z / S.Tp z

/-! ## the TRUE half of the P3 sentence: threefold / deductible ⇒ no coinsurance band -/

/-- `T'` is not constant on any open subinterval of `(0,1)` (strict monotonicity pieces) -/
lemma Tp_not_flat (R : Std S) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (h0 : ∀ᵐ z, z ∈ Ioo x y → R.Tpp z = 0) : False := by
  -- a closed subinterval [x', y'] ⊂ (x,y) inside (0,b) or inside (b,1)
  have key : ∀ x' y', x < x' → x' < y' → y' < y → S.Tp x' = S.Tp y' := by
    intro x' y' h1 h2 h3
    have hsub : Icc x' y' ⊆ Ioo (0:ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hderiv : ∀ t ∈ uIcc x' y', HasDerivAt S.Tp (R.Tpp t) t := by
      intro t ht; rw [uIcc_of_le h2.le] at ht; exact R.hTpp t (hsub ht)
    have hii : IntervalIntegrable R.Tpp volume x' y' := by
      have : IntervalIntegrable (fun _ => (0:ℝ)) volume x' y' := intervalIntegrable_const
      refine this.congr_ae ?_
      rw [uIoc_of_le h2.le]
      have : ∀ᵐ z ∂(volume.restrict (Ioc x' y')), R.Tpp z = 0 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [h0, InsS.ae_ne' y'] with z hz hz' hzI
        exact hz ⟨by linarith [hzI.1], by linarith [hzI.2, lt_of_le_of_ne hzI.2 hz']⟩
      filter_upwards [this] with z hz; rw [hz]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii
    have hz : ∫ t in x'..y', R.Tpp t = 0 := by
      rw [intervalIntegral.integral_of_le h2.le]
      have : ∀ᵐ z ∂(volume.restrict (Ioc x' y')), R.Tpp z = 0 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [h0, InsS.ae_ne' y'] with z hz hz' hzI
        exact hz ⟨by linarith [hzI.1], by linarith [hzI.2, lt_of_le_of_ne hzI.2 hz']⟩
      rw [integral_congr_ae this]; simp
    linarith
  by_cases hb : x < S.b
  · set y0 := min y S.b with hy0
    have hxy0 : x < y0 := lt_min hxy hb
    have e := key (x + (y0 - x)/3) (x + 2*(y0 - x)/3) (by linarith) (by linarith)
      (by linarith [min_le_left y S.b])
    have h1 : x + (y0 - x)/3 ∈ Ioo (0:ℝ) S.b := ⟨by linarith, by linarith [min_le_right y S.b]⟩
    have h2 : x + 2*(y0 - x)/3 ∈ Ioo (0:ℝ) S.b := ⟨by linarith, by linarith [min_le_right y S.b]⟩
    have := S.Tp_anti h1 h2 (by linarith)
    linarith
  · push Not at hb
    have e := key (x + (y - x)/3) (x + 2*(y - x)/3) (by linarith) (by linarith) (by linarith)
    have h1 : x + (y - x)/3 ∈ Ioo S.b 1 := ⟨by linarith, by linarith⟩
    have h2 : x + 2*(y - x)/3 ∈ Ioo S.b 1 := ⟨by linarith, by linarith⟩
    have := S.Tp_mono h1 h2 (by linarith)
    linarith

/-- **P3, first half (TRUE, no extra hypothesis)**: if the optimum is a deductible or a threefold
contract (`G*' = m·1_{(s,z1)}` a.e., the G-form of these contracts), it has no coinsurance band,
neither in the proof's sense (`Band`: `0 < I*' < 1` a.e. on a maximal interval) nor as a
Z-band (`ZBand`: maximal interval of `Z = {N = 0}` with `I*' > 0` a.e.). -/
theorem threefold_no_band (K : KKT S) (R : Std S) {s z1 : ℝ}
    (h3 : ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → deriv K.G z = if s < z ∧ z < z1 then S.m z else 0) :
    (∀ x y, ¬ Band K x y) ∧ (∀ x y, ¬ ZBand K x y) := by
  constructor
  · intro x y hb
    have hc := hb.1
    refine ae_false hc.2.1 ?_
    filter_upwards [hc.2.2.2, h3] with z hz h3z hzI
    have hzI' : z ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hzI.1, hc.1], by linarith [hzI.2, hc.2.2.1]⟩
    have e := h3z hzI'
    have hh := hz hzI
    split_ifs at e
    · linarith [hh.2]
    · linarith [hh.1]
  · intro x y hb
    have hz := hb.1
    refine Tp_not_flat R hz.1 hz.2.1 hz.2.2.1 ?_
    filter_upwards [hz.2.2.2.2, h3, slope_on_Z K R] with z hlt h3z hsl hzI
    have hzI' : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hzI.1, hz.1], by linarith [hzI.2, hz.2.2.1]⟩
    have e := h3z ⟨hzI'.1, hzI'.2.le⟩
    have hd0 : deriv K.G z = 0 := by
      split_ifs at e
      · linarith [hlt hzI]
      · exact e
    have := hsl hzI' (hz.2.2.2.1 z hzI)
    rw [hd0, zero_mul] at this
    have hT := S.Tp_pos z hzI'
    have : -R.Tpp z = 0 := by
      have h' := this.symm
      rwa [div_eq_zero_iff, or_iff_left hT.ne'] at h'
    linarith

/-! ## Proposition-B instances with exponential utility -/

/-- exponential utility `u' = α e^{-α y}`, `T''` continuous, a start `s0 ∈ (0,a)` of the arc,
the arc stays in the wealth domain, and condition (H) `A_T ≤ α m` on `(s0,a)` -/
structure Base (S : Setup) (R : Std S) where
  α : ℝ
  hα : 0 < α
  hu' : ∀ y, S.u' y = α * Real.exp (-α * y)
  hTppc : ContinuousOn R.Tpp (Ioo 0 1)
  s0 : ℝ
  hs0 : 0 < s0
  hs0a : s0 < R.a
  hdom : ∀ z ∈ Icc s0 R.a, 0 < S.w - (1/α) * (Real.log (S.Tp s0) - Real.log (S.Tp z))
  hH : ∀ z ∈ Ioo s0 R.a, AT R z ≤ α * S.m z

namespace Base
variable {R : Std S} (B : Base S R)

/-- the Proposition-B data (arc on `[s0,a]`) -/
noncomputable def F : Fam S := (T_ii_core S B.hα B.hu' R.Tpp R.hTpp B.hTppc B.hs0 B.hs0a R.hab R.ha
  B.hdom B.hH).choose

lemma F_s0 : B.F.s0 = B.s0 := (T_ii_core S B.hα B.hu' R.Tpp R.hTpp B.hTppc B.hs0 B.hs0a R.hab R.ha
  B.hdom B.hH).choose_spec.1

lemma F_a : B.F.a = R.a := (T_ii_core S B.hα B.hu' R.Tpp R.hTpp B.hTppc B.hs0 B.hs0a R.hab R.ha
  B.hdom B.hH).choose_spec.2.1

lemma F_Gh : ∀ z ∈ Icc B.s0 R.a, B.F.Gh z = (1/B.α) * (Real.log (S.Tp B.s0) - Real.log (S.Tp z)) :=
  (T_ii_core S B.hα B.hu' R.Tpp R.hTpp B.hTppc B.hs0 B.hs0a R.hab R.ha B.hdom B.hH).choose_spec.2.2.1

/-- the budget `Δ = ∫ G*` of the Proposition-B optimum -/
noncomputable def Δ : ℝ := ∫ z in (0:ℝ)..1, B.F.Gs z

lemma Δ_pos : 0 < B.Δ := by
  have hG := B.F.Gs_adm
  have ha := B.F_a
  have hs := B.F_s0
  have haI : R.a ∈ Icc (0:ℝ) 1 := ⟨R.ha0.le, by linarith [R.hab, S.hb1]⟩
  have hii : IntervalIntegrable B.F.Gs volume 0 1 := ii_Icc (hG.contOn S)
  have i1 : IntervalIntegrable B.F.Gs volume 0 R.a :=
    hii.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ haI)
  have i2 : IntervalIntegrable B.F.Gs volume R.a 1 :=
    hii.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc haI ⟨zero_le_one, le_rfl⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have h0 : 0 ≤ ∫ z in (0:ℝ)..R.a, B.F.Gs z := by
    refine intervalIntegral.integral_nonneg R.ha0.le (fun z hz => ?_)
    exact (hG.bounds S ⟨hz.1, hz.2.trans haI.2⟩).1
  have hc : ∫ z in R.a..1, B.F.Gs z = ∫ z in R.a..1, B.F.Gh B.F.a := by
    refine intervalIntegral.integral_congr (fun z hz => ?_)
    rw [uIcc_of_le haI.2] at hz
    exact B.F.Gs_hi (by rw [ha]; exact hz)
  have hpos : 0 < B.F.Gh B.F.a := by
    have := B.F.Gh_mono ⟨le_rfl, B.F.hs0a.le⟩ ⟨B.F.hs0a.le, le_rfl⟩ B.F.hs0a
    rw [B.F.Gh0] at this; exact this
  have h1 : 0 < ∫ z in R.a..1, B.F.Gs z := by
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]
    exact mul_pos (by linarith [R.hab, S.hb1]) hpos
  unfold Δ; linarith

/-- the optimum as a `KKT` object (sign rule from Proposition B: `N ≤ 0`, `N·G' = 0`) -/
noncomputable def K0 : KKT S where
  G := B.F.Gs
  lam := B.F.lam
  Δ := B.Δ
  adm := B.F.Gs_adm
  lam_nn := B.F.lam_pos.le
  Δ_pos := B.Δ_pos
  budget := rfl
  SR := by
    filter_upwards [B.F.NG] with z hz hzI
    have hNle := B.F.N_le z ⟨hzI.1.le, hzI.2⟩
    refine ⟨fun hN => ?_, fun hN => absurd hNle (not_le.2 hN)⟩
    rcases mul_eq_zero.1 (hz hzI) with h | h
    · linarith
    · exact h

/-- every optimum with the same budget is the Proposition-B optimum -/
lemma K_eq (K : KKT S) (hK : K.Δ = B.Δ) : ∀ z ∈ Icc (0:ℝ) 1, K.G z = B.F.Gs z := by
  have hb : ∫ z in (0:ℝ)..1, K.G z = ∫ z in (0:ℝ)..1, B.F.Gs z := by rw [K.budget, hK]; rfl
  have hU := propB_optimal B.F K.adm hb.symm.le
  intro z hz
  exact (K_unique K B.F.Gs_adm (by rw [hK]; exact le_rfl) hU z hz).symm

/-- the arc derivative: `G*' = A_T/α` on `(s0,a)`, `0` on `(0,s0)` and `(a,1)` (a.e.) -/
lemma deriv_eq (K : KKT S) (hK : K.Δ = B.Δ) :
    ∀ᵐ z, z ∈ Ioo (0:ℝ) 1 → deriv K.G z = if B.s0 < z ∧ z < R.a then AT R z / B.α else 0 := by
  filter_upwards [B.F.deriv_Gs_ae, InsS.ae_ne' R.a] with z h1 h2 hz
  have hloc : K.G =ᶠ[𝓝 z] B.F.Gs := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    exact B.K_eq K hK t ⟨ht.1.le, ht.2.le⟩
  rw [hloc.deriv_eq, h1 ⟨hz.1, hz.2.le⟩]
  simp only [Fam.g, B.F_s0, B.F_a]
  by_cases hc : B.s0 < z ∧ z < R.a
  · rw [if_pos ⟨hc.1, hc.2.le⟩, if_pos hc]
    have hloc2 : B.F.Gh =ᶠ[𝓝 z] fun t => (1/B.α) * (Real.log (S.Tp B.s0) - Real.log (S.Tp t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hc] with t ht
      exact B.F_Gh t ⟨ht.1.le, ht.2.le⟩
    rw [hloc2.deriv_eq]
    have hT := S.Tp_pos z hz
    have hd := (((R.hTpp z hz).log hT.ne').const_sub (Real.log (S.Tp B.s0))).const_mul (1/B.α)
    rw [hd.deriv]
    unfold AT; field_simp
  · rw [if_neg hc, if_neg]
    rintro ⟨h3, h4⟩
    exact hc ⟨h3, lt_of_le_of_ne h4 h2⟩

/-- exponential utility: `A_u ≡ α` -/
lemma Au_eq {y : ℝ} (hy : 0 < y) : -R.u2 y / S.u' y = B.α := by
  have h1 := R.hu2 y hy
  have hf : S.u' = fun y => B.α * Real.exp (-B.α * y) := funext B.hu'
  have h2 : HasDerivAt S.u' (B.α * (Real.exp (-B.α * y) * (-B.α * 1))) y := by
    rw [hf]
    exact (((hasDerivAt_id' y).const_mul (-B.α)).exp).const_mul B.α
  rw [h1.unique h2, B.hu' y]
  have : 0 < Real.exp (-B.α * y) := Real.exp_pos _
  field_simp

lemma Dfun_eq (K : KKT S) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    Dfun K R z = B.α * S.m z - AT R z := by
  unfold Dfun AT
  rw [B.Au_eq (wealth_pos K hz)]

end Base

/-! ## P2 / P3: coinsurance on a nowhere dense set in a gap -/

/-- the gap instance: on `(y1,x2) \ E` the density is `m = A_T/α` (so `G*' = m`, no cover,
`D = 0`), elsewhere `m = 2 max(A_T,0)/α + 1` (so `0 < G*' < m` on the arc, `D > 0`).
`E ⊆ (y1,x2)` has positive measure but its complement meets every subinterval of the gap in
positive measure (e.g. `E` closed with empty interior). -/
structure Gap {R : Std S} (B : Base S R) where
  y1 : ℝ
  x2 : ℝ
  E : Set ℝ
  hs0y1 : B.s0 ≤ y1
  hy1x2 : y1 < x2
  hx2a : x2 ≤ R.a
  hEsub : E ⊆ Ioo y1 x2
  hEpos : 0 < volume E
  hEnd : ∀ x y, y1 ≤ x → x < y → y ≤ x2 → 0 < volume (Ioo x y \ E)
  hApos : ∀ z ∈ Ioo B.s0 R.a, 0 < AT R z
  hAne : ∀ᵐ z, z ∈ Ioo (0:ℝ) 1 → AT R z ≠ 0
  hm_gap : ∀ z ∈ Ioo y1 x2, z ∉ E → S.m z = AT R z / B.α
  hm_else : ∀ z ∈ Ioo (0:ℝ) 1, (z ∈ Ioo y1 x2 → z ∈ E) → S.m z = 2 * max (AT R z) 0 / B.α + 1

namespace Gap
variable {R : Std S} {B : Base S R} (Gp : Gap B) (K : KKT S) (hK : K.Δ = B.Δ)
include Gp hK

/-- on every subinterval of the gap there is a set of positive measure with no cover and `D = 0` -/
lemma gap_noC {x y : ℝ} (hx : Gp.y1 ≤ x) (hxy : x < y) (hy : y ≤ Gp.x2) :
    0 < volume {z | z ∈ Ioo x y ∧ deriv K.G z = S.m z ∧ Dfun K R z = 0} := by
  refine vol_pos_of_ae (Gp.hEnd x y hx hxy hy) ?_
  filter_upwards [B.deriv_eq K hK] with z hd hz
  have hzg : z ∈ Ioo Gp.y1 Gp.x2 := ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hs : B.s0 < z ∧ z < R.a := ⟨by linarith [Gp.hs0y1, hzg.1], by linarith [Gp.hx2a, hzg.2]⟩
  have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [B.hs0], by linarith [a_lt_one' R]⟩
  have hm := Gp.hm_gap z hzg hz.2
  refine ⟨hz.1, ?_, ?_⟩
  · rw [hd hzI, if_pos hs, hm]
  · rw [B.Dfun_eq K ⟨hzI.1.le, hzI.2.le⟩, hm, mul_div_cancel₀ _ B.hα.ne', sub_self]

/-- partial cover (`0 < G*' < m`) and `D > 0` at a.e. arc point outside the no-cover part -/
lemma arc_coins : ∀ᵐ z, z ∈ Ioo B.s0 R.a → (z ∈ Ioo Gp.y1 Gp.x2 → z ∈ Gp.E) →
    0 < deriv K.G z ∧ deriv K.G z < S.m z := by
  filter_upwards [B.deriv_eq K hK] with z hd hz hE
  have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [B.hs0, hz.1], by linarith [a_lt_one' R, hz.2]⟩
  rw [hd hzI, if_pos ⟨hz.1, hz.2⟩, Gp.hm_else z hzI hE]
  have hA := Gp.hApos z hz
  have hα := B.hα
  rw [max_eq_left hA.le]
  constructor
  · exact div_pos hA hα
  · have : AT R z / B.α < 2 * AT R z / B.α := by
      rw [div_lt_div_iff_of_pos_right hα]; linarith
    linarith

/-- `D > 0` off the no-cover part of the gap -/
lemma D_pos_off {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (hE : z ∈ Ioo Gp.y1 Gp.x2 → z ∈ Gp.E) :
    0 < Dfun K R z := by
  rw [B.Dfun_eq K ⟨hz.1.le, hz.2.le⟩, Gp.hm_else z hz hE]
  have hα := B.hα
  have e : B.α * (2 * max (AT R z) 0 / B.α + 1) = 2 * max (AT R z) 0 + B.α := by
    rw [mul_add, mul_div_cancel₀ _ hα.ne', mul_one]
  rw [e]
  have h1 := le_max_left (AT R z) 0
  have h2 := le_max_right (AT R z) 0
  linarith

/-- any interval with `0 < G*' < m` a.e. lies in `[s0, y1]` or in `[x2, a]` -/
lemma CIv_side {x y : ℝ} (h : CIv K x y) :
    (B.s0 ≤ x ∧ y ≤ Gp.y1) ∨ (Gp.x2 ≤ x ∧ y ≤ R.a) := by
  obtain ⟨hx0, hxy, hy1, hae⟩ := h
  have hs0x : B.s0 ≤ x := by
    by_contra hc
    push Not at hc
    refine ae_false (lt_min hxy hc) ?_
    filter_upwards [hae, B.deriv_eq K hK] with z h1 h2 hz
    have hzxy : z ∈ Ioo x y := ⟨hz.1, lt_of_lt_of_le hz.2 (min_le_left _ _)⟩
    have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hzxy.2]⟩
    have e := h2 hzI
    rw [if_neg (fun hh => by linarith [hh.1, hz.2, min_le_right y B.s0])] at e
    linarith [(h1 hzxy).1]
  have hya : y ≤ R.a := by
    by_contra hc
    push Not at hc
    refine ae_false (max_lt hxy hc) ?_
    filter_upwards [hae, B.deriv_eq K hK] with z h1 h2 hz
    have hzxy : z ∈ Ioo x y := ⟨lt_of_le_of_lt (le_max_left _ _) hz.1, hz.2⟩
    have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hzxy.1], by linarith [hz.2]⟩
    have e := h2 hzI
    rw [if_neg (fun hh => by linarith [hh.2, hz.1, le_max_right x R.a])] at e
    linarith [(h1 hzxy).1]
  by_cases hyy : y ≤ Gp.y1
  · exact Or.inl ⟨hs0x, hyy⟩
  · push Not at hyy
    by_cases hxx : Gp.x2 ≤ x
    · exact Or.inr ⟨hxx, hya⟩
    · push Not at hxx
      exfalso
      have hJ : max x Gp.y1 < min y Gp.x2 :=
        max_lt (lt_min hxy hxx) (lt_min hyy Gp.hy1x2)
      have := Gp.gap_noC K hK (le_max_right _ _) hJ (min_le_right _ _)
      refine ae_false_set this ?_
      filter_upwards [hae] with z h1 hz
      have hzxy : z ∈ Ioo x y :=
        ⟨lt_of_le_of_lt (le_max_left _ _) hz.1.1, lt_of_lt_of_le hz.1.2 (min_le_left _ _)⟩
      linarith [(h1 hzxy).2, hz.2.1]

lemma CIv_left (h : B.s0 < Gp.y1) : CIv K B.s0 Gp.y1 := by
  refine ⟨B.hs0.le, h, by linarith [Gp.hy1x2, Gp.hx2a, a_lt_one' R], ?_⟩
  filter_upwards [Gp.arc_coins K hK] with z hz hzI
  exact hz ⟨hzI.1, by linarith [hzI.2, Gp.hy1x2, Gp.hx2a]⟩
    (fun hh => absurd hh.1 (not_lt.2 hzI.2.le))

lemma CIv_right (h : Gp.x2 < R.a) : CIv K Gp.x2 R.a := by
  refine ⟨by linarith [B.hs0, Gp.hs0y1, Gp.hy1x2], h, (a_lt_one' R).le, ?_⟩
  filter_upwards [Gp.arc_coins K hK] with z hz hzI
  exact hz ⟨by linarith [hzI.1, B.hs0, Gp.hs0y1, Gp.hy1x2], hzI.2⟩
    (fun hh => absurd hh.2 (not_lt.2 hzI.1.le))

/-- the bands of the optimum are exactly `(s0,y1)` (if `s0 < y1`) and `(x2,a)` (if `x2 < a`) -/
theorem band_cases {x y : ℝ} (h : Band K x y) :
    (x = B.s0 ∧ y = Gp.y1) ∨ (x = Gp.x2 ∧ y = R.a) := by
  rcases Gp.CIv_side K hK h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hlt : B.s0 < Gp.y1 := by linarith [h.1.2.1]
    obtain ⟨e1, e2⟩ := h.2 _ _ (Gp.CIv_left K hK hlt) h1 h2
    exact Or.inl ⟨e1.symm, e2.symm⟩
  · have hlt : Gp.x2 < R.a := by linarith [h.1.2.1]
    obtain ⟨e1, e2⟩ := h.2 _ _ (Gp.CIv_right K hK hlt) h1 h2
    exact Or.inr ⟨e1.symm, e2.symm⟩

theorem band_left (h : B.s0 < Gp.y1) : Band K B.s0 Gp.y1 := by
  refine ⟨Gp.CIv_left K hK h, fun x' y' h' hx hy => ?_⟩
  rcases Gp.CIv_side K hK h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨le_antisymm hx h1, le_antisymm h2 hy⟩
  · exfalso; linarith [Gp.hy1x2]

theorem band_right (h : Gp.x2 < R.a) : Band K Gp.x2 R.a := by
  refine ⟨Gp.CIv_right K hK h, fun x' y' h' hx hy => ?_⟩
  rcases Gp.CIv_side K hK h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso; linarith [Gp.hy1x2]
  · exact ⟨le_antisymm hx h1, le_antisymm h2 hy⟩

/-- coinsurance (`0 < G*' < m`) on a subset of the gap of positive measure -/
theorem gap_coins :
    0 < volume {z | z ∈ Ioo Gp.y1 Gp.x2 ∧ 0 < deriv K.G z ∧ deriv K.G z < S.m z} := by
  refine vol_pos_of_ae Gp.hEpos ?_
  filter_upwards [Gp.arc_coins K hK] with z hz hzE
  have hzg := Gp.hEsub hzE
  exact ⟨hzg, hz ⟨by linarith [hzg.1, Gp.hs0y1], by linarith [hzg.2, Gp.hx2a]⟩ (fun _ => hzE)⟩

/-- hence the gap is NOT a no-cover band -/
theorem gap_not_nocover : ¬ ∀ᵐ z, z ∈ Ioo Gp.y1 Gp.x2 → deriv K.G z = S.m z := by
  intro h
  refine ae_false_set (Gp.gap_coins K hK) ?_
  filter_upwards [h] with z hz hzA
  linarith [hz hzA.1, hzA.2.2]

/-- the optimum is neither a deductible nor a threefold contract -/
theorem not_threefold :
    ¬ ∃ s z1 : ℝ, ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 → deriv K.G z = if s < z ∧ z < z1 then S.m z else 0 := by
  rintro ⟨s, z1, h⟩
  refine ae_false_set (Gp.gap_coins K hK) ?_
  filter_upwards [h] with z hz hzA
  have hzI : z ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hzA.1.1, Gp.hs0y1, B.hs0],
    by linarith [hzA.1.2, Gp.hx2a, a_lt_one' R]⟩
  have e := hz hzI
  split_ifs at e
  · linarith [hzA.2.2]
  · linarith [hzA.2.1]

/-- the `{D > 0}`-intervals avoid the gap -/
lemma KIv_side {c x y : ℝ} (h : KIv K R c x y) : y ≤ Gp.y1 ∨ Gp.x2 ≤ x := by
  by_contra hc
  push Not at hc
  obtain ⟨hyy, hxx⟩ := hc
  obtain ⟨hx0, hxy, hyc, hae⟩ := h
  have hJ : max x Gp.y1 < min y Gp.x2 := max_lt (lt_min hxy hxx) (lt_min hyy Gp.hy1x2)
  refine ae_false_set (Gp.gap_noC K hK (le_max_right _ _) hJ (min_le_right _ _)) ?_
  filter_upwards [hae] with z h1 hz
  have hzxy : z ∈ Ioo x y :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hz.1.1, lt_of_lt_of_le hz.1.2 (min_le_left _ _)⟩
  linarith [h1 hzxy, hz.2.2]

/-- the hypothesis of the count holds: the maximal open intervals inside `[0,c]` on which
`A_u m - A_T > 0` a.e. are among `(0,y1)`, `(x2,c)`; in particular finitely many -/
theorem maxK_sub {c : ℝ} (hc : R.a ≤ c) (hc1 : c ≤ 1) :
    {k : ℝ × ℝ | MaxK K R c k.1 k.2} ⊆ {(0, Gp.y1), (Gp.x2, c)} := by
  rintro ⟨x, y⟩ hk
  simp only [mem_setOf_eq] at hk
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  have hy1 : 0 < Gp.y1 := lt_of_lt_of_le B.hs0 Gp.hs0y1
  rcases Gp.KIv_side K hK hk.1 with h | h
  · have hK1 : KIv K R c 0 Gp.y1 := by
      refine ⟨le_rfl, hy1, by linarith [Gp.hy1x2, Gp.hx2a], Filter.Eventually.of_forall ?_⟩
      intro z hz
      exact Gp.D_pos_off K hK ⟨hz.1, by linarith [hz.2, Gp.hy1x2, Gp.hx2a, a_lt_one' R]⟩
        (fun hh => absurd hh.1 (not_lt.2 hz.2.le))
    obtain ⟨e1, e2⟩ := hk.2 0 Gp.y1 hK1 hk.1.1 h
    exact Or.inl ⟨e1.symm, e2.symm⟩
  · have hK2 : KIv K R c Gp.x2 c := by
      refine ⟨by linarith [Gp.hy1x2], by linarith [hk.1.2.1, hk.1.2.2.1], le_rfl,
        Filter.Eventually.of_forall ?_⟩
      intro z hz
      exact Gp.D_pos_off K hK ⟨by linarith [hz.1, Gp.hy1x2], by linarith [hz.2]⟩
        (fun hh => absurd hh.2 (not_lt.2 hz.1.le))
    obtain ⟨e1, e2⟩ := hk.2 Gp.x2 c hK2 h hk.1.2.2.1
    exact Or.inr ⟨e1.symm, e2.symm⟩

theorem maxK_finite {c : ℝ} (hc : R.a ≤ c) (hc1 : c ≤ 1) :
    {k : ℝ × ℝ | MaxK K R c k.1 k.2}.Finite :=
  (Set.toFinite _).subset (Gp.maxK_sub K hK hc hc1)

/-- in this instance Z-bands and bands coincide -/
lemma zIv_cIv {x y : ℝ} (h : ZIv K x y) : CIv K x y := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  filter_upwards [h.2.2.2.2, slope_on_Z K R, Gp.hAne, K.adm.2.2] with z hm hs hA hadm hz
  have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1, h.1], by linarith [hz.2, h.2.2.1]⟩
  have hsl := hs hzI (h.2.2.2.1 z hz)
  rw [B.Au_eq (wealth_pos K ⟨hzI.1.le, hzI.2.le⟩)] at hsl
  have hd0 : deriv K.G z ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hsl; exact hA hzI (by unfold AT; linarith)
  exact ⟨lt_of_le_of_ne (hadm ⟨hzI.1, hzI.2.le⟩).1 (Ne.symm hd0), hm hz⟩

theorem band_iff_zband {x y : ℝ} : Band K x y ↔ ZBand K x y := by
  constructor
  · intro h
    exact ⟨CIv.zIv K h.1, fun x' y' h' hx hy => h.2 x' y' (Gp.zIv_cIv K hK h') hx hy⟩
  · intro h
    exact ⟨Gp.zIv_cIv K hK h.1, fun x' y' h' hx hy => h.2 x' y' (CIv.zIv K h') hx hy⟩

/-- weak reading of the separation sentence: if moreover `E` meets every subinterval of the gap
in positive measure, the gap contains NO interval of no cover at all -/
theorem gap_no_nocover_interval
    (hEd : ∀ x y, Gp.y1 ≤ x → x < y → y ≤ Gp.x2 → 0 < volume (Ioo x y ∩ Gp.E))
    {x y : ℝ} (hx : Gp.y1 ≤ x) (hxy : x < y) (hy : y ≤ Gp.x2) :
    ¬ ∀ᵐ z, z ∈ Ioo x y → deriv K.G z = S.m z := by
  intro h
  refine ae_false_set (hEd x y hx hxy hy) ?_
  filter_upwards [h, Gp.arc_coins K hK] with z h1 h2 hz
  have hzg := Gp.hEsub hz.2
  have := h2 ⟨by linarith [hzg.1, Gp.hs0y1], by linarith [hzg.2, Gp.hx2a]⟩ (fun _ => hz.2)
  linarith [h1 hz.1, this.2]

end Gap

/-! ## P1: `T'' = 0` on a set of positive measure inside a coinsurance arc -/

/-- the flat instance: `m = 2 max(A_T,0)/α + 1` on `(0,1)`, `A_T > 0` on `(s0,y1) ∪ (x2,a)`,
`T'' = 0` on a set `E ⊆ (y1,x2)` of positive measure (`T'` is still strictly decreasing on
`(0,b)` when `E` has empty interior) -/
structure Flat {R : Std S} (B : Base S R) where
  y1 : ℝ
  x2 : ℝ
  E : Set ℝ
  hs0y1 : B.s0 < y1
  hy1x2 : y1 < x2
  hx2a : x2 < R.a
  hEsub : E ⊆ Ioo y1 x2
  hEpos : 0 < volume E
  hflat : ∀ z ∈ E, R.Tpp z = 0
  hApos : ∀ z ∈ Ioo B.s0 y1 ∪ Ioo x2 R.a, 0 < AT R z
  hm : ∀ z ∈ Ioo (0:ℝ) 1, S.m z = 2 * max (AT R z) 0 / B.α + 1

namespace Flat
variable {R : Std S} {B : Base S R} (Fl : Flat B) (K : KKT S) (hK : K.Δ = B.Δ)
include Fl hK

lemma D_pos {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : 0 < Dfun K R z := by
  rw [B.Dfun_eq K ⟨hz.1.le, hz.2.le⟩, Fl.hm z hz]
  have hα := B.hα
  have e : B.α * (2 * max (AT R z) 0 / B.α + 1) = 2 * max (AT R z) 0 + B.α := by
    rw [mul_add, mul_div_cancel₀ _ hα.ne', mul_one]
  rw [e]
  have h1 := le_max_left (AT R z) 0
  have h2 := le_max_right (AT R z) 0
  linarith

/-- the hypothesis of the count holds with exactly ONE maximal interval `(0,c)` -/
theorem maxK_eq {c : ℝ} (hc : R.a ≤ c) (hc1 : c ≤ 1) :
    {k : ℝ × ℝ | MaxK K R c k.1 k.2} = {(0, c)} := by
  have hc0 : 0 < c := lt_of_lt_of_le R.ha0 hc
  have hK0 : KIv K R c 0 c := ⟨le_rfl, hc0, le_rfl, Filter.Eventually.of_forall (fun z hz =>
    Fl.D_pos K hK ⟨hz.1, lt_of_lt_of_le hz.2 hc1⟩)⟩
  ext ⟨x, y⟩
  simp only [mem_setOf_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hk
    obtain ⟨e1, e2⟩ := hk.2 0 c hK0 hk.1.1 hk.1.2.2.1
    exact ⟨e1.symm, e2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨hK0, fun x' y' h' hx hy => ⟨le_antisymm hx h'.1, le_antisymm h'.2.2.1 hy⟩⟩

lemma arc_coins : ∀ᵐ z, z ∈ Ioo B.s0 Fl.y1 ∪ Ioo Fl.x2 R.a →
    0 < deriv K.G z ∧ deriv K.G z < S.m z := by
  filter_upwards [B.deriv_eq K hK] with z hd hz
  have hz' : B.s0 < z ∧ z < R.a := by
    rcases hz with h | h
    · exact ⟨h.1, by linarith [h.2, Fl.hy1x2, Fl.hx2a]⟩
    · exact ⟨by linarith [h.1, Fl.hs0y1, Fl.hy1x2], h.2⟩
  have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [B.hs0, hz'.1], by linarith [a_lt_one' R, hz'.2]⟩
  rw [hd hzI, if_pos hz', Fl.hm z hzI]
  have hA := Fl.hApos z hz
  have hα := B.hα
  rw [max_eq_left hA.le]
  constructor
  · exact div_pos hA hα
  · have : AT R z / B.α < 2 * AT R z / B.α := by
      rw [div_lt_div_iff_of_pos_right hα]; linarith
    linarith

/-- two different coinsurance bands (proof's definition) -/
theorem two_bands : ∃ b1 b2 : ℝ × ℝ, Band K b1.1 b1.2 ∧ Band K b2.1 b2.2 ∧ b1 ≠ b2 := by
  have h1 : CIv K B.s0 Fl.y1 := ⟨B.hs0.le, Fl.hs0y1,
    by linarith [Fl.hy1x2, Fl.hx2a, a_lt_one' R], by
      filter_upwards [Fl.arc_coins K hK] with z hz hzI; exact hz (Or.inl hzI)⟩
  have h2 : CIv K Fl.x2 R.a := ⟨by linarith [B.hs0, Fl.hs0y1, Fl.hy1x2], Fl.hx2a,
    (a_lt_one' R).le, by
      filter_upwards [Fl.arc_coins K hK] with z hz hzI; exact hz (Or.inr hzI)⟩
  obtain ⟨x1, y1', hb1, hx1, hy1⟩ := exists_maxIv h1
  obtain ⟨x2', y2, hb2, hx2, hy2⟩ := exists_maxIv h2
  refine ⟨(x1, y1'), (x2', y2), hb1, hb2, ?_⟩
  intro he
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, e2⟩ := he
  -- the band (x1, y1') = (x2', y2) contains E, where G*' = A_T/α = 0
  refine ae_false_set Fl.hEpos ?_
  filter_upwards [hb1.1.2.2.2, B.deriv_eq K hK] with z hc hd hzE
  have hzg := Fl.hEsub hzE
  have hzb : z ∈ Ioo x1 y1' := ⟨by linarith [hzg.1, Fl.hs0y1], by linarith [hzg.2, Fl.hx2a]⟩
  have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [B.hs0, hzg.1, Fl.hs0y1],
    by linarith [hzg.2, Fl.hx2a, a_lt_one' R]⟩
  have e := hd hzI
  rw [if_pos ⟨by linarith [hzg.1, Fl.hs0y1], by linarith [hzg.2, Fl.hx2a]⟩] at e
  have hA : AT R z = 0 := by unfold AT; rw [Fl.hflat z hzE]; simp
  rw [hA, zero_div] at e
  linarith [(hc hzb).1]

/-- **the band count fails** for the proof's definition of a band: one maximal `{D > 0}` interval,
but at least two bands -/
theorem count_fails {c : ℝ} (hc : R.a ≤ c) (hc1 : c ≤ 1) :
    ¬ ({b : ℝ × ℝ | Band K b.1 b.2}.Finite ∧
      {b : ℝ × ℝ | Band K b.1 b.2}.ncard ≤ {k : ℝ × ℝ | MaxK K R c k.1 k.2}.ncard) := by
  rintro ⟨hfin, hle⟩
  rw [Fl.maxK_eq K hK hc hc1, Set.ncard_singleton] at hle
  obtain ⟨b1, b2, hb1, hb2, hne⟩ := Fl.two_bands K hK
  have hsub : ({b1, b2} : Set (ℝ × ℝ)) ⊆ {b : ℝ × ℝ | Band K b.1 b.2} := by
    intro b hb
    rcases hb with rfl | rfl
    · exact hb1
    · exact hb2
  have h2 := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_pair hne] at h2
  omega

end Flat

end InsS7
