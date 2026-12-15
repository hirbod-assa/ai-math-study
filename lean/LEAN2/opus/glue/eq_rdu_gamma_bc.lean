/-
eq:rdu:gamma, the price clause of (b) and part (c) (Claude, wave 5, 11 Dec 2026).

Document (APPROACH/claims/eq.tex l.139, current): "Let P be atomless, w continuous nondecreasing with
beta(w) > 0, w = wbar on [0, beta(w)] and (W3_gamma). Write gamma = gamma(w). (a) ... (b) If
b_1 > gamma and P(xi_1 < 1) > 0, then every equilibrium has Q = P (also with arbitrary Q in the
pointwise model, where sum_i xi_i = 1 everywhere), and an equilibrium exists iff w is linear on
[0, p*_gamma] ...; in that case p*_gamma <= beta(w). (c) If xi_1 = 1, the equilibrium prices are
exactly the Q ~ P, with allocation (1, 0, ..., 0)."
Setting: x = 1, distortion agents rho_w, choice set {0 <= Y <= 1}, b_i = E xi_i, (W3_gamma):
gamma < 1 and w < wbar on (gamma, 1).

Lean:
* `W0_of_W3` : (W3_gamma) + IsWeight + concave envelope => (W0) (simpler than the document's Step 0:
  if w(p) = 1 for some p < 1 then w = 1 = wbar at a point of (max(p,gamma), 1)).
* `We_of_contact` : w = wbar on [0, beta], beta > 0 => (W_eps) with eps = beta.
* `part_b_price` : under the hypotheses of (b) [atomless P, IsWeight w, envelope wb, beta > 0 with
  w = wb on [0,beta], 0 <= gamma < 1 with w < wb on (gamma,1), b_1 = E_P xi_1 > gamma,
  P(xi_1 < 1) > 0], every equilibrium of the pointwise model with an ARBITRARY probability Q has
  Q << P and Q = P (this contains the Q << P case). Via EqRduSingFull.sing.
* `part_c_nec`, `part_c_suff` : with xi_{i1} = 1 everywhere (and n >= 2): every equilibrium with
  Q << P has P << Q (i.e. Q ~ P), Y_{i1} = 1 a.s. and Y_j = 0 a.s. for j != i1; conversely for every
  Q with Q << P and P << Q the allocation (1, 0, ..., 0) is an equilibrium at Q.
Differences: continuity of w is not used; gamma, beta are any numbers with the displayed contact
properties (the document's gamma(w), beta(w) have them); "Q ~ P" is written as mutual absolute
continuity (equivalent to q > 0 a.s. for Q << P). The existence criterion of (b) ("iff w linear on
[0, p*_gamma]", and p*_gamma <= beta) is NOT formalised here.
-/
import EqBase
import EqAtomless
import eq_rdu_sing_fix
import eq_rdu_price_full
import eq_rdu_sing_full

open MeasureTheory Set Filter EqBase
open scoped ENNReal

namespace EqRduGammaBC

variable {Ω : Type*} [MeasurableSpace Ω]

lemma env_le_one {w wb : ℝ → ℝ} (hw : IsWeight w) (henv : IsConcEnv w wb) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : wb s ≤ 1 := by
  have h1 : ConcaveOn ℝ (Icc 0 1) (fun _ : ℝ => (1:ℝ)) := by
    simpa using concaveOn_affine (Icc 0 1) (convex_Icc 0 1) 1 0
  exact henv.2.2 _ h1 (fun s hs => hw.one ▸ hw.mono hs (by simp) hs.2) s hs

lemma W0_of_W3 {w wb : ℝ → ℝ} (hw : IsWeight w) (henv : IsConcEnv w wb) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hW3 : ∀ s ∈ Ioo γ 1, w s < wb s) : ∀ p ∈ Ico (0:ℝ) 1, w p < 1 := by
  intro p hp
  by_contra h
  push_neg at h
  have hm1 : max p γ < 1 := max_lt hp.2 hγ1
  obtain ⟨s, hs1, hs2⟩ : ∃ s, max p γ < s ∧ s < 1 := ⟨(max p γ + 1)/2, by linarith, by linarith⟩
  have hs : s ∈ Ioo γ 1 := ⟨lt_of_le_of_lt (le_max_right p γ) hs1, hs2⟩
  have hps : p ≤ s := (le_max_left p γ).trans hs1.le
  have hsI : s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1], hs.2.le⟩
  have hws : 1 ≤ w s := h.trans (hw.mono ⟨hp.1, hp.2.le⟩ hsI hps)
  have := hW3 s hs
  have := env_le_one hw henv hsI
  linarith

lemma env_ge_id {w wb : ℝ → ℝ} (hw : IsWeight w) (henv : IsConcEnv w wb) {p : ℝ}
    (hp : p ∈ Icc (0:ℝ) 1) : p ≤ wb p := by
  have h0 : 0 ≤ wb 0 := by have := henv.2.1 0 (by simp); rwa [hw.zero] at this
  have h1 : 1 ≤ wb 1 := by have := henv.2.1 1 (by simp); rwa [hw.one] at this
  have := concave_chord henv.1 le_rfl zero_lt_one le_rfl hp.1 hp.2
  nlinarith [hp.1, hp.2]

lemma We_of_contact {w wb : ℝ → ℝ} (hw : IsWeight w) (henv : IsConcEnv w wb) {β : ℝ}
    (hβ1 : β ≤ 1) (hcon : ∀ s ∈ Icc (0:ℝ) β, w s = wb s) : ∀ p ∈ Icc 0 β, p ≤ w p := fun p hp => by
  rw [hcon p hp]; exact env_ge_id hw henv ⟨hp.1, hp.2.trans hβ1⟩

/-- (b), price clause, in the pointwise model with an arbitrary probability `Q` -/
theorem part_b_price {n : ℕ} (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ha : EqAtomless.Atomless P) {w wb : ℝ → ℝ} (hw : IsWeight w) (henv : IsConcEnv w wb)
    {β γ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hcon : ∀ s ∈ Icc (0:ℝ) β, w s = wb s)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hW3 : ∀ s ∈ Ioo γ 1, w s < wb s)
    (xi : Fin n → Ω → ℝ) (hxm : ∀ i, Measurable (xi i)) (hx0 : ∀ i ω, 0 ≤ xi i ω)
    (hxs : ∀ ω, ∑ i, xi i ω = 1) (i1 : Fin n) (hb1 : γ < ∫ ω, xi i1 ω ∂P)
    (hlt1 : 0 < P.real {ω | xi i1 ω < 1})
    (Y : Fin n → Ω → ℝ) (hYm : ∀ i, Measurable (Y i)) (hY0 : ∀ i ω, 0 ≤ Y i ω)
    (hY1 : ∀ i ω, Y i ω ≤ 1) (hYs : ∀ᵐ ω ∂P, ∑ i, Y i ω = 1)
    (hbud : ∀ i, ∫ ω, Y i ω ∂Q ≤ ∫ ω, xi i ω ∂Q)
    (hopt : ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
      ∫ ω, Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q → rho P w Z ≤ rho P w (Y i)) :
    Q ≪ P ∧ Q = P := by
  classical
  have hW0 := W0_of_W3 hw henv hγ0 hγ1 hW3
  have hWe := We_of_contact hw henv hβ1 hcon
  -- (N)
  have hpos1 : 0 < P.real {ω | 0 < xi i1 ω} := by
    by_contra h
    push_neg at h
    have hnull : P {ω | 0 < xi i1 ω} = 0 :=
      (measureReal_eq_zero_iff (μ := P)).1 (le_antisymm h measureReal_nonneg)
    have hz : (fun ω => xi i1 ω) =ᵐ[P] fun _ => (0:ℝ) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
      exact le_antisymm (not_lt.1 hω) (hx0 i1 ω)
    rw [integral_congr_ae hz, integral_zero] at hb1
    linarith
  obtain ⟨j, hj1, hjpos⟩ : ∃ j, j ≠ i1 ∧ 0 < P.real {ω | 0 < xi j ω} := by
    by_contra h
    push_neg at h
    have hsub : {ω | xi i1 ω < 1} ⊆ ⋃ j ∈ (Finset.univ.erase i1), {ω | 0 < xi j ω} := by
      intro ω hω
      have hs := hxs ω
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1)] at hs
      have hpos : 0 < ∑ k ∈ Finset.univ.erase i1, xi k ω := by
        have : xi i1 ω < 1 := hω; linarith
      obtain ⟨k, hk, hkp⟩ : ∃ k ∈ Finset.univ.erase i1, 0 < xi k ω := by
        by_contra hc
        push_neg at hc
        have := Finset.sum_nonpos hc
        linarith
      exact mem_iUnion₂.2 ⟨k, hk, hkp⟩
    have hnull : P {ω | xi i1 ω < 1} = 0 := by
      refine measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).2 ?_)
      intro k hk
      exact (measureReal_eq_zero_iff (μ := P)).1
        (le_antisymm (h k (Finset.ne_of_mem_erase hk)) measureReal_nonneg)
    simp [measureReal_def, hnull] at hlt1
  have hN : ∃ i j, i ≠ j ∧ 0 < P.real {ω | 0 < xi i ω} ∧ 0 < P.real {ω | 0 < xi j ω} :=
    ⟨i1, j, hj1.symm, hpos1, hjpos⟩
  exact EqRduSingFull.sing P Q ha hw hW0 hβ0 hWe xi hxm hx0 hxs hN Y hYm hY0 hY1 hYs hbud hopt

#print axioms part_b_price

/-- `ρ ≤ 1` on the choice set -/
lemma rho_le_one {P : Measure Ω} [IsProbabilityMeasure P] {w : ℝ → ℝ} (hw : IsWeight w)
    {Z : Ω → ℝ} (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1) :
    rho P w Z ≤ 1 := by
  have := rho_le_affine (μ := P) hw (a := 1) (b := 0)
    (fun s hs => by simpa [hw.one] using hw.mono hs (by simp) hs.2) hZm hZ0 hZ1
  simpa using this

/-- under (W0), `ρ(Y) < 1` when `P(Y < 1) > 0` -/
lemma rho_lt_one {P : Measure Ω} [IsProbabilityMeasure P] {w : ℝ → ℝ} (hw : IsWeight w)
    (hW0 : ∀ p ∈ Ico (0:ℝ) 1, w p < 1) {Y : Ω → ℝ} (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hY1 : ∀ ω, Y ω ≤ 1) (hlt : 0 < P.real {ω | Y ω < 1}) : rho P w Y < 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < P.real {ω | Y ω ≤ 1 - 1 / ((m:ℝ) + 2)} := by
    by_contra hcon
    push_neg at hcon
    have hnull : ∀ m : ℕ, P {ω | Y ω ≤ 1 - 1 / ((m:ℝ) + 2)} = 0 := fun m => by
      have h0 := le_antisymm (hcon m) measureReal_nonneg
      rwa [measureReal_eq_zero_iff] at h0
    have hU : {ω | Y ω < 1} ⊆ ⋃ m : ℕ, {ω | Y ω ≤ 1 - 1 / ((m:ℝ) + 2)} := by
      intro ω hω
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (show Y ω < 1 from hω))
      refine mem_iUnion.mpr ⟨m, ?_⟩
      show Y ω ≤ 1 - 1 / ((m:ℝ) + 2)
      have : 1 / ((m:ℝ) + 2) ≤ 1 / ((m:ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have h0 : P {ω | Y ω < 1} = 0 := measure_mono_null hU (measure_iUnion_null hnull)
    simp [measureReal_def, h0] at hlt
  have hδ : (0:ℝ) < 1 / ((m:ℝ) + 2) := by positivity
  have hδ1 : 1 / ((m:ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [show (0:ℝ) ≤ m from m.cast_nonneg]
  have hg := EqRduSingFix.shift_gain hw hW0 hYm hY0 hY1 hδ hδ1 hm
  have := rho_le_one (P := P) hw (Z := fun ω => min 1 (Y ω + 1 / ((m:ℝ) + 2)))
    (measurable_const.min (hYm.add measurable_const))
    (fun ω => le_min zero_le_one (by linarith [hY0 ω])) (fun ω => min_le_left _ _)
  linarith

/-- (c), necessity: with `ξ_{i1} ≡ 1`, every equilibrium with `Q ≪ P` has `Q ~ P` and allocation
`(1,0,…,0)` -/
theorem part_c_nec {n : ℕ} (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ha : EqAtomless.Atomless P) (hQP : Q ≪ P) {w wb : ℝ → ℝ} (hw : IsWeight w)
    (henv : IsConcEnv w wb) {β γ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hcon : ∀ s ∈ Icc (0:ℝ) β, w s = wb s) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hW3 : ∀ s ∈ Ioo γ 1, w s < wb s)
    (xi : Fin n → Ω → ℝ) (hx0 : ∀ i ω, 0 ≤ xi i ω) (hxs : ∀ ω, ∑ i, xi i ω = 1) (i1 : Fin n)
    (hx1 : ∀ ω, xi i1 ω = 1) (hn : ∃ j, j ≠ i1)
    (Y : Fin n → Ω → ℝ) (hYm : ∀ i, Measurable (Y i)) (hY0 : ∀ i ω, 0 ≤ Y i ω)
    (hY1 : ∀ i ω, Y i ω ≤ 1) (hYs : ∀ᵐ ω ∂P, ∑ i, Y i ω = 1)
    (hopt : ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
      ∫ ω, Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q → rho P w Z ≤ rho P w (Y i)) :
    P ≪ Q ∧ (Y i1 =ᵐ[P] fun _ => 1) ∧ ∀ j, j ≠ i1 → Y j =ᵐ[P] fun _ => 0 := by
  classical
  have hW0 := W0_of_W3 hw henv hγ0 hγ1 hW3
  have hWe := We_of_contact hw henv hβ1 hcon
  have hxj : ∀ j, j ≠ i1 → ∀ ω, xi j ω = 0 := by
    intro j hj ω
    have hs := hxs ω
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1), hx1 ω] at hs
    have hz : ∑ k ∈ Finset.univ.erase i1, xi k ω = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hx0 k ω)).1 hz j
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  -- agent `i1` takes everything
  have h1 : rho P w (Y i1) = 1 := by
    have := hopt i1 (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
      (by simp [hx1])
    rw [rho_const hw zero_le_one] at this
    exact le_antisymm (rho_le_one hw (hYm i1) (hY0 i1) (hY1 i1)) this
  have hY1ae : Y i1 =ᵐ[P] fun _ => 1 := by
    have hnull : P {ω | Y i1 ω < 1} = 0 := by
      by_contra h
      have hpos : 0 < P.real {ω | Y i1 ω < 1} := ENNReal.toReal_pos h (measure_ne_top P _)
      have := rho_lt_one hw hW0 (hYm i1) (hY0 i1) (hY1 i1) hpos
      linarith
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
    exact le_antisymm (hY1 i1 ω) (not_lt.1 hω)
  have hYj : ∀ j, j ≠ i1 → Y j =ᵐ[P] fun _ => 0 := by
    intro j hj
    filter_upwards [hYs, hY1ae] with ω hs1 hk1
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({j, i1} : Finset (Fin n))) (f := fun i => Y i ω) (fun i _ _ => hY0 i ω)
    rw [Finset.sum_pair hj, hs1, hk1] at hpair
    exact le_antisymm (by linarith) (hY0 j ω)
  refine ⟨?_, hY1ae, hYj⟩
  -- no free event: `P ≪ Q`
  obtain ⟨j, hj⟩ := hn
  intro A hQA
  by_contra hPA
  set A' := toMeasurable Q A
  have hA'm : MeasurableSet A' := measurableSet_toMeasurable Q A
  have hQA' : Q A' = 0 := by rw [measure_toMeasurable]; exact hQA
  have hPA' : 0 < P.real A' := ENNReal.toReal_pos
    (fun h => hPA (measure_mono_null (subset_toMeasurable Q A) h)) (measure_ne_top P _)
  obtain ⟨B, hBA, hBm, hBpos, hBβ⟩ := EqAtomless.small P ha hA'm hPA' hβ0
  have hQB : Q B = 0 := measure_mono_null hBA hQA'
  have hcost : ∫ ω, B.indicator (fun _ => (1:ℝ)) ω ∂Q ≤ ∫ ω, xi j ω ∂Q := by
    rw [integral_indicator_const _ hBm]
    simp [measureReal_def, hQB, hxj j hj]
  have hle := hopt j _ (measurable_const.indicator hBm)
    (fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω)
    (fun ω => by by_cases h : ω ∈ B <;> simp [h]) hcost
  rw [rho_ind hw B zero_le_one, one_mul, rho_congr_ae (hYj j hj), rho_const hw le_rfl] at hle
  have := hWe _ ⟨measureReal_nonneg, hBβ⟩
  linarith

/-- (c), sufficiency: for every `Q ~ P` the allocation `(1,0,…,0)` is an equilibrium at `Q` -/
theorem part_c_suff {n : ℕ} (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) {w : ℝ → ℝ} (hw : IsWeight w)
    (xi : Fin n → Ω → ℝ) (hx0 : ∀ i ω, 0 ≤ xi i ω) (hxs : ∀ ω, ∑ i, xi i ω = 1) (i1 : Fin n)
    (hx1 : ∀ ω, xi i1 ω = 1) :
    let Y : Fin n → Ω → ℝ := fun i _ => if i = i1 then 1 else 0
    (∀ ω, ∑ i, Y i ω = 1) ∧ (∀ i, ∫ ω, Y i ω ∂Q ≤ ∫ ω, xi i ω ∂Q) ∧
    ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
      ∫ ω, Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q → rho P w Z ≤ rho P w (Y i) := by
  classical
  intro Y
  have hxj : ∀ j, j ≠ i1 → ∀ ω, xi j ω = 0 := by
    intro j hj ω
    have hs := hxs ω
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1), hx1 ω] at hs
    have hz : ∑ k ∈ Finset.univ.erase i1, xi k ω = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hx0 k ω)).1 hz j
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  refine ⟨fun ω => by simp [Y], fun i => ?_, fun i Z hZm hZ0 hZ1 hZb => ?_⟩
  · by_cases hi : i = i1
    · subst hi; simp [Y, hx1]
    · simp [Y, hi, hxj i hi]
  · by_cases hi : i = i1
    · subst hi
      show rho P w Z ≤ rho P w (fun _ => if i = i then (1:ℝ) else 0)
      simp only [if_true]
      rw [rho_const hw zero_le_one]; exact rho_le_one hw hZm hZ0 hZ1
    · simp only [Y, if_neg hi]
      rw [rho_const hw le_rfl]
      have hb : ∫ ω, xi i ω ∂Q = 0 := by simp [hxj i hi]
      rw [hb] at hZb
      have hZi : Integrable Z Q := integrable_of_bounded hZm hZ0 hZ1
      have hz : Z =ᵐ[Q] 0 := (integral_eq_zero_iff_of_nonneg hZ0 hZi).1
        (le_antisymm hZb (integral_nonneg hZ0))
      rw [rho_congr_ae (hPQ.ae_le hz)]
      exact (rho_const (μ := P) hw le_rfl).le

#print axioms part_c_nec
#print axioms part_c_suff

end EqRduGammaBC
