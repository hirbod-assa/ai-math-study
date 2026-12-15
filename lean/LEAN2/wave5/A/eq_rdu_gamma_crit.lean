/-
eq:rdu:gamma (b), the existence criterion (Claude, wave 5, 11 Dec 2026).

Document (APPROACH/claims/eq.tex l.139): "Let P be atomless, w continuous nondecreasing with
beta(w) > 0, w = wbar on [0, beta(w)] and (W3_gamma). Write gamma = gamma(w). ... (b) If b_1 > gamma
and P(xi_1 < 1) > 0, then every equilibrium has Q = P (...), and an equilibrium exists iff w is
linear on [0, p*_gamma], where t_gamma = (b_1 - gamma)/(1 - gamma) and
p*_gamma = max_{j != 1} b_j/(1 - t_gamma); in that case p*_gamma <= beta(w)."
"w linear on [0,p]" means w(s) = kappa s there with kappa > 0.

Lean hypotheses (`Hyp`): P probability, atomless; w : IsWeight; wb its concave envelope
(EqBase.IsConcEnv); numbers beta, gamma with
* beta > 0, beta <= p whenever wb is affine on [p, 1] (p in [0,1]), and for every p > beta some
  p' in [beta, p) with wb affine on [p', 1]: exactly "beta = inf {p : wbar affine on [p,1]}"
  (no attainment needed);
* w = wb on [0, beta] (document's hypothesis) and on [0, gamma], 0 <= gamma < 1, w < wb on
  (gamma, 1) ((W3_gamma)), wb affine on [gamma, 1] (gamma(w) has these properties; for cavex w all of
  this is Lemma eq:rdu:lemS, see eq_rdu_cor_iii.lean).
Continuity of w is not used.

Proved:
* `pstar_le_beta` : if w(s) = kappa s on [0,p] (kappa > 0, p <= 1) then p <= beta.
* `crit_nec` (necessity, the non-existence half): xi a pointwise measurable allocation of 1,
  b_1 = E xi_{i1} > gamma, P(xi_{i1} < 1) > 0, and an equilibrium at Q = P (demands measurable in
  [0,1], clearing P-a.s., budgets E Y_i <= E xi_i, optimal for rho_w under P). Then for every
  j != i1, w is linear on [0, b_j/(1 - t_gamma)] -- in particular on [0, p*_gamma] (take j attaining
  the maximum).
* `crit_nec_any_price` : the same for an equilibrium at an ARBITRARY price Q in the pointwise model
  (Q = P first, by EqRduGammaBC.part_b_price).
* `crit_suff` (sufficiency): if w is linear on [0, b_j/(1-t_gamma)] for every j != i1, the
  document's allocation Y_1 = t + (1-t) 1_E, Y_j = (1-t) 1_{A_j} (P(E) = gamma, (A_j) a partition
  of E^c) is an equilibrium at Q = P (EqRduCor.IsEquilibriumAtReference, pointwise allocation).
Proof of necessity follows the document, with the contact property "S_Y(s) in T ∩ I_b" used for
Lebesgue-a.e. s (EqEnvelope.contact_ae) instead of every s, which removes the need for continuity.
-/
import EqBase
import EqAtomless
import EqEnvelope
import eq_rdu_gamma_a
import eq_rdu_gamma_bc

open MeasureTheory Set Filter EqBase EqEnvelope
open scoped ENNReal

namespace EqRduGammaCrit

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the hypotheses of eq:rdu:gamma on `w` -/
structure Hyp (w wb : ℝ → ℝ) (β γ : ℝ) : Prop where
  weight : IsWeight w
  env : IsConcEnv w wb
  beta_pos : 0 < β
  beta_approx : ∀ p, β < p → ∃ p' ∈ Ico β p, ∃ a c : ℝ, ∀ s ∈ Icc p' 1, wb s = a + c * s
  gamma_aff : ∃ a c : ℝ, ∀ s ∈ Icc γ 1, wb s = a + c * s
  beta_min : ∀ p ∈ Icc (0:ℝ) 1, (∃ a c : ℝ, ∀ s ∈ Icc p 1, wb s = a + c * s) → β ≤ p
  con_beta : ∀ s ∈ Icc (0:ℝ) β, w s = wb s
  con_gamma : ∀ s ∈ Icc (0:ℝ) γ, w s = wb s
  gamma_nonneg : 0 ≤ γ
  gamma_lt : γ < 1
  W3 : ∀ s ∈ Ioo γ 1, w s < wb s

variable {w wb : ℝ → ℝ} {β γ : ℝ}

lemma Hyp.beta_le_one (h : Hyp w wb β γ) : β ≤ 1 :=
  h.beta_min 1 (by simp) ⟨wb 1, 0, fun s hs => by
    have : s = 1 := le_antisymm hs.2 hs.1
    subst this; simp⟩

lemma Hyp.beta_le_gamma (h : Hyp w wb β γ) : β ≤ γ := by
  by_contra hc
  push_neg at hc
  have hs : (γ + β)/2 ∈ Ioo γ 1 := ⟨by linarith, by linarith [h.beta_le_one]⟩
  have := h.W3 _ hs
  rw [h.con_beta _ ⟨by linarith [h.beta_pos, h.gamma_nonneg], by linarith⟩] at this
  · exact lt_irrefl _ this

lemma Hyp.gamma_pos (h : Hyp w wb β γ) : 0 < γ := h.beta_pos.trans_le h.beta_le_gamma

lemma Hyp.wb_zero (h : Hyp w wb β γ) : wb 0 = 0 := by
  rw [← h.con_beta 0 ⟨le_rfl, h.beta_pos.le⟩, h.weight.zero]

/-- `wb` is affine on `[γ,1]`: `wb s = wb γ + (1 - wb γ)(s - γ)/(1 - γ)` -/
lemma Hyp.aff_gamma (h : Hyp w wb β γ) {s : ℝ} (hs : s ∈ Icc γ 1) :
    wb s = ((1 - s) * wb γ + (s - γ) * 1) / (1 - γ) := by
  obtain ⟨a, c, hac⟩ := h.gamma_aff
  have h1 := hac 1 ⟨h.gamma_lt.le, le_rfl⟩
  rw [env_one h.weight h.env] at h1
  rw [hac s hs, hac γ ⟨le_rfl, h.gamma_lt.le⟩, eq_div_iff (by linarith [h.gamma_lt])]
  have : a = 1 - c := by linarith
  subst this; ring

/-- `p*_γ ≤ β` -/
theorem pstar_le_beta (h : Hyp w wb β γ) {κ p : ℝ} (hp1 : p ≤ 1)
    (hlin : ∀ s ∈ Icc (0:ℝ) p, w s = κ * s) : p ≤ β := by
  by_contra hc
  push_neg at hc
  have hβ0 := h.beta_pos
  have hwbβ : wb β = κ * β := by rw [← h.con_beta β ⟨hβ0.le, le_rfl⟩]; exact hlin β ⟨hβ0.le, hc.le⟩
  -- `wb = κ s` on `[0,p]`
  have hle : ∀ s ∈ Icc β p, wb s ≤ κ * s := by
    intro s hs
    rcases hs.1.lt_or_eq with hlt | heq
    · have := concave_chord h.env.1 le_rfl (hβ0.trans hlt) (hs.2.trans hp1) hβ0.le hlt.le
      rw [h.wb_zero, hwbβ] at this
      have hs0 : 0 < s := hβ0.trans hlt
      nlinarith
    · rw [← heq, hwbβ]
  have heqp : ∀ s ∈ Icc β p, wb s = κ * s := fun s hs => le_antisymm (hle s hs)
    (by rw [← hlin s ⟨hβ0.le.trans hs.1, hs.2⟩]; exact h.env.2.1 s ⟨hβ0.le.trans hs.1, hs.2.trans hp1⟩)
  obtain ⟨p', hp', a, c, hac⟩ := h.beta_approx p hc
  have hp'0 : 0 < p' := hβ0.trans_le hp'.1
  have heqp' : ∀ s ∈ Icc (0:ℝ) p, wb s = κ * s := by
    intro s hs
    rcases le_total s β with hsβ | hsβ
    · rw [← h.con_beta s ⟨hs.1, hsβ⟩, hlin s hs]
    · exact heqp s ⟨hsβ, hs.2⟩
  have e1 := hac p' ⟨le_rfl, hp'.2.le.trans hp1⟩
  have e2 := hac p ⟨hp'.2.le, hp1⟩
  rw [heqp' p' ⟨hp'0.le, hp'.2.le⟩] at e1
  rw [heqp' p ⟨hc.le.trans' hβ0.le, le_rfl⟩] at e2
  have hc' : c = κ := by
    have : (c - κ) * (p - p') = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith [hp'.2]
  have ha' : a = 0 := by rw [hc'] at e1; linarith
  have haff : ∀ s ∈ Icc (0:ℝ) 1, wb s = 0 + κ * s := by
    intro s hs
    rcases le_total s p with hsp | hsp
    · rw [heqp' s ⟨hs.1, hsp⟩]; ring
    · rw [hac s ⟨hp'.2.le.trans hsp, hs.2⟩, ha', hc']
  have := h.beta_min 0 (by simp) ⟨0, κ, haff⟩
  linarith

/-- contact with the envelope forces `x ≤ γ` or `x = 1` -/
lemma Hyp.T_of_contact (h : Hyp w wb β γ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hc : w x = wb x) :
    x ≤ γ ∨ x = 1 := by
  by_contra hn
  push_neg at hn
  have := h.W3 x ⟨hn.1, lt_of_le_of_ne hx.2 hn.2⟩
  linarith

/-- a property holding a.e. on `(0,1]` holds somewhere in every subinterval -/
lemma exists_good {p : ℝ → Prop} (hp : ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) 1)), p s) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : ∃ s ∈ Ioo u v, p s := by
  have h1 : ∀ᵐ s ∂(volume.restrict (Ioo u v)), p s :=
    ae_restrict_of_ae_restrict_of_subset
      (show Ioo u v ⊆ Ioc (0:ℝ) 1 from fun s hs => ⟨hu.trans_lt hs.1, hs.2.le.trans hv⟩) hp
  have h2 : ∀ᵐ s ∂(volume.restrict (Ioo u v)), s ∈ Ioo u v ∧ p s :=
    (ae_restrict_mem measurableSet_Ioo).and h1
  have : (ae (volume.restrict (Ioo u v))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simpa using huv
  obtain ⟨s, hs, hps⟩ := h2.exists
  exact ⟨s, hs, hps⟩

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- the value `wb(b)` is attained at the price `P` -/
lemma attain (h : Hyp w wb β γ) (ha : EqAtomless.Atomless P) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) : ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ ω, 0 ≤ Z ω) ∧ (∀ ω, Z ω ≤ 1) ∧
      ∫ ω, Z ω ∂P = b ∧ rho P w Z = wb b := by
  have hw := h.weight
  rcases le_or_gt b γ with hbγ | hbγ
  · obtain ⟨B, -, hBm, hPB⟩ := EqAtomless.divide P ha MeasurableSet.univ hb0.le
      (by simp; exact hb1.le)
    refine ⟨B.indicator (fun _ => 1), measurable_const.indicator hBm,
      fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω,
      fun ω => by by_cases hω : ω ∈ B <;> simp [hω], ?_, ?_⟩
    · rw [integral_indicator_const _ hBm, smul_eq_mul, mul_one, hPB]
    · rw [rho_ind hw B zero_le_one, one_mul, hPB, h.con_gamma b ⟨hb0.le, hbγ⟩]
  · have hγ1 := h.gamma_lt
    obtain ⟨E, -, hEm, hPE⟩ := EqAtomless.divide P ha MeasurableSet.univ h.gamma_nonneg
      (by simp; exact hγ1.le)
    set t := (b - γ) / (1 - γ) with ht
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
    refine ⟨fun ω => t + E.indicator (fun _ => 1 - t) ω,
      measurable_const.add (measurable_const.indicator hEm), fun ω => ?_, fun ω => ?_, ?_, ?_⟩
    · by_cases hω : ω ∈ E <;> simp [hω] <;> linarith
    · by_cases hω : ω ∈ E <;> simp [hω] <;> linarith
    · rw [integral_add (integrable_const t) ((integrable_const _).indicator hEm), integral_const,
        integral_indicator_const _ hEm, probReal_univ, hPE, smul_eq_mul, smul_eq_mul, one_mul, ht]
      field_simp; ring
    · have := rho_two_level (μ := P) (Y := fun ω => t + E.indicator (fun _ => 1 - t) ω) hw
        (E1 := univ) (E2 := E) (d1 := t) (d2 := 1 - t) ht0.le (by linarith) (fun ω hω => by simp [hω])
        (fun ω _ hω => by simp [hω]) (fun ω hω => absurd (mem_univ ω) hω) (subset_univ E)
      rw [this, probReal_univ, hw.one, hPE, h.con_gamma γ ⟨h.gamma_nonneg, le_rfl⟩,
        h.aff_gamma ⟨hbγ.le, hb1.le⟩, ht]
      field_simp; ring

/-- the optimal value at the price `P` is `wb(b)` -/
lemma opt_value (h : Hyp w wb β γ) (ha : EqAtomless.Atomless P) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) {Y : Ω → ℝ} (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1)
    (hEY : ∫ ω, Y ω ∂P ≤ b)
    (hopt : ∀ Z : Ω → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
      ∫ ω, Z ω ∂P ≤ b → rho P w Z ≤ rho P w Y) : rho P w Y = wb b := by
  apply le_antisymm (EqRduGammaA.mean_bound h.weight h.env hb0 hb1 hYm hY0 hY1 hEY)
  obtain ⟨Z, hZm, hZ0, hZ1, hEZ, hρZ⟩ := attain h ha hb0 hb1
  rw [← hρZ]; exact hopt Z hZm hZ0 hZ1 hEZ.le

lemma surv_eq_one_of_neg {Y : Ω → ℝ} (hY0 : ∀ ω, 0 ≤ Y ω) {s : ℝ} (hs : s < 0) :
    surv P Y s = 1 := by
  have : {ω | s < Y ω} = univ := by ext ω; simp [hs.trans_le (hY0 ω)]
  show P.real {ω | s < Y ω} = 1
  rw [this, probReal_univ]

lemma surv_compl {Y : Ω → ℝ} (hYm : Measurable Y) (s : ℝ) :
    P.real {ω | Y ω ≤ s} = 1 - surv P Y s := by
  have hc : {ω | s < Y ω} = {ω | Y ω ≤ s}ᶜ := by ext ω; simp
  show _ = 1 - P.real {ω | s < Y ω}
  rw [hc, measureReal_compl (measurableSet_le hYm measurable_const), probReal_univ]; ring

/-- **Necessity** in (b): if an equilibrium exists at the price `P`, then `w` is linear on
`[0, b_j/(1-t_γ)]` for every `j ≠ i1` (hence on `[0, p*_γ]`). -/
theorem crit_nec {n : ℕ} (h : Hyp w wb β γ) (ha : EqAtomless.Atomless P)
    (xi : Fin n → Ω → ℝ) (hxm : ∀ i, Measurable (xi i)) (hx0 : ∀ i ω, 0 ≤ xi i ω)
    (hxs : ∀ ω, ∑ i, xi i ω = 1) (i1 : Fin n) (hb1 : γ < ∫ ω, xi i1 ω ∂P)
    (hlt1 : 0 < P.real {ω | xi i1 ω < 1})
    (Y : Fin n → Ω → ℝ) (hYm : ∀ i, Measurable (Y i)) (hY0 : ∀ i ω, 0 ≤ Y i ω)
    (hY1 : ∀ i ω, Y i ω ≤ 1) (hYs : ∀ᵐ ω ∂P, ∑ i, Y i ω = 1)
    (hbud : ∀ i, ∫ ω, Y i ω ∂P ≤ ∫ ω, xi i ω ∂P)
    (hopt : ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
      ∫ ω, Z ω ∂P ≤ ∫ ω, xi i ω ∂P → rho P w Z ≤ rho P w (Y i)) :
    ∀ j, j ≠ i1 → ∃ κ : ℝ, 0 < κ ∧
      ∀ s ∈ Icc (0:ℝ) ((∫ ω, xi j ω ∂P) / (1 - ((∫ ω, xi i1 ω ∂P) - γ) / (1 - γ))),
        w s = κ * s := by
  classical
  have hw := h.weight
  have hγ0 := h.gamma_nonneg
  have hγ1 := h.gamma_lt
  set b : Fin n → ℝ := fun i => ∫ ω, xi i ω ∂P with hbdef
  have hxle : ∀ i ω, xi i ω ≤ 1 := fun i ω => by
    rw [← hxs ω]; exact Finset.single_le_sum (fun j _ => hx0 j ω) (Finset.mem_univ i)
  have hxi : ∀ i, Integrable (xi i) P := fun i => integrable_of_bounded (hxm i) (hx0 i) (hxle i)
  have hYi : ∀ i, Integrable (Y i) P := fun i => integrable_of_bounded (hYm i) (hY0 i) (hY1 i)
  have hbsum : ∑ i, b i = 1 := by
    simp only [hbdef]; rw [← integral_finset_sum _ (fun i _ => hxi i)]; simp [hxs]
  have hYsum : ∑ i, ∫ ω, Y i ω ∂P = 1 := by
    rw [← integral_finset_sum _ (fun i _ => hYi i), integral_congr_ae hYs]; simp
  have hEY : ∀ i, ∫ ω, Y i ω ∂P = b i := by
    have hz : ∑ i, (b i - ∫ ω, Y i ω ∂P) = 0 := by
      rw [Finset.sum_sub_distrib, hbsum, hYsum, sub_self]
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hbud i))).1 hz i
      (Finset.mem_univ i)
    linarith
  have hb0 : ∀ i, 0 ≤ b i := fun i => integral_nonneg (hx0 i)
  have hbi1_lt : b i1 < 1 := by
    have hpos : 0 < ∫ ω, (1 - xi i1 ω) ∂P := by
      rw [integral_pos_iff_support_of_nonneg (fun ω => sub_nonneg.2 (hxle i1 ω))
        ((integrable_const 1).sub (hxi i1))]
      have : 0 < P {ω | xi i1 ω < 1} := by
        rw [measureReal_def] at hlt1; exact (ENNReal.toReal_pos_iff.1 hlt1).1
      exact this.trans_le (measure_mono fun ω (hω : xi i1 ω < 1) =>
        show (1 - xi i1 ω) ≠ 0 by linarith)
    rw [integral_sub (integrable_const 1) (hxi i1), integral_const, probReal_univ,
      smul_eq_mul, mul_one] at hpos
    show ∫ ω, xi i1 ω ∂P < 1; linarith
  have hbj_le : ∀ j, j ≠ i1 → b j ≤ 1 - b i1 := by
    intro j hj
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({j, i1} : Finset (Fin n)))
      (f := b) (fun i _ _ => hb0 i)
    rw [Finset.sum_pair hj, hbsum] at this; linarith
  set t := (b i1 - γ) / (1 - γ) with htdef
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
  have htb : t + (1 - t) * γ = b i1 := by rw [htdef]; field_simp; ring
  -- agent `i1`
  have hbi1_pos : 0 < b i1 := hγ0.trans_lt hb1
  obtain ⟨k1, hk1⟩ := supporting h.env.1 hbi1_pos hbi1_lt
  have hρ1 := opt_value h ha hbi1_pos hbi1_lt (hYm i1) (hY0 i1) (hY1 i1) (hbud i1) (hopt i1)
  have good1 := contact_ae hw h.env hk1 (hYm i1) (hY0 i1) (hY1 i1) (hEY i1) hρ1
  set S1 := surv P (Y i1) with hS1
  have hS1int : ∫ s in (0:ℝ)..1, S1 s = b i1 := by
    rw [← integral_eq_surv (hYm i1) (hY0 i1) zero_le_one (hY1 i1), hEY i1]
  have F2 : ∀ s, s < t → S1 s = 1 := by
    intro s1 hs1
    by_contra hne
    rcases lt_or_ge s1 0 with hneg | hs10
    · exact hne (surv_eq_one_of_neg (hY0 i1) hneg)
    have hlt : S1 s1 < 1 := lt_of_le_of_ne (surv_le_one s1) hne
    have hbound : ∀ᵐ s ∂(volume.restrict (Ioc s1 1)), S1 s ≤ γ := by
      have hsub : ∀ᵐ s ∂(volume.restrict (Ioc s1 1)), s ∈ Ioc s1 1 := ae_restrict_mem measurableSet_Ioc
      have hg := ae_restrict_of_ae_restrict_of_subset
        (show Ioc s1 1 ⊆ Ioc (0:ℝ) 1 from fun s hs => ⟨hs10.trans_lt hs.1, hs.2⟩) good1
      filter_upwards [hsub, hg] with s hs hgs
      rcases h.T_of_contact (surv_mem s) hgs.1 with h' | h'
      · exact h'
      · exfalso
        have : S1 s ≤ S1 s1 := surv_antitone (Y i1) hs.1.le
        rw [show S1 s = 1 from h'] at this; linarith
    have hint : ∀ u v : ℝ, IntervalIntegrable S1 volume u v :=
      fun u v => (surv_antitone (Y i1)).intervalIntegrable
    have hs1le1 : s1 ≤ 1 := (hs1.trans ht1).le
    have e1 : ∫ s in (0:ℝ)..s1, S1 s ≤ s1 := by
      have := intervalIntegral.integral_mono_on hs10 (hint 0 s1) intervalIntegrable_const
        (fun s _ => surv_le_one (μ := P) (Y := Y i1) s)
      simpa using this
    have e2 : ∫ s in s1..1, S1 s ≤ (1 - s1) * γ := by
      rw [intervalIntegral.integral_of_le hs1le1]
      calc ∫ s in Ioc s1 1, S1 s ≤ ∫ s in Ioc s1 1, γ :=
            setIntegral_mono_ae_restrict ((hint s1 1).1) (integrableOn_const (by simp)) hbound
        _ = (1 - s1) * γ := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hs1le1, smul_eq_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 s1) (hint s1 1)] at hS1int
    have : s1 * (1 - γ) < t * (1 - γ) := mul_lt_mul_of_pos_right hs1 (by linarith)
    nlinarith
  have F3 : ∀ᵐ ω ∂P, t ≤ Y i1 ω := by
    have hnull : P {ω | Y i1 ω < t} = 0 := by
      have hsub : {ω | Y i1 ω < t} ⊆ ⋃ m : ℕ, {ω | Y i1 ω ≤ t - 1/((m:ℝ)+1)} := by
        intro ω hω
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (show Y i1 ω < t from hω))
        exact mem_iUnion.2 ⟨m, show Y i1 ω ≤ _ by linarith⟩
      refine measure_mono_null hsub (measure_iUnion_null fun m => ?_)
      have hm : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
      have : P.real {ω | Y i1 ω ≤ t - 1/((m:ℝ)+1)} = 1 - S1 (t - 1/((m:ℝ)+1)) :=
        surv_compl (P := P) (hYm i1) (t - 1/((m:ℝ)+1))
      rw [F2 _ (by linarith), sub_self] at this
      exact (measureReal_eq_zero_iff (μ := P)).1 this
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
    exact not_lt.1 hω
  -- `1` lies in the contact interval of agent `i1`
  set a1 := wb (b i1) - k1 * b i1
  have hl1 : ∀ x ∈ Icc (0:ℝ) 1, wb x ≤ a1 + k1 * x := fun x hx => by
    have := hk1 x hx; simp only [a1]; linarith
  have F4 : wb 1 = a1 + k1 * 1 := by
    obtain ⟨s, hs, hgs⟩ := exists_good good1 le_rfl ht0 ht1.le
    have hS := F2 s hs.2
    have := hgs.2; rw [hS] at this; simp only [a1]; linarith
  have F5 : ∀ s, s < 1 → β ≤ S1 s := by
    intro s hs
    obtain ⟨s', hs', hgs⟩ := exists_good good1 (le_max_right s 0) (max_lt hs zero_lt_one) le_rfl
    have hanti : S1 s' ≤ S1 s := surv_antitone (Y i1) ((le_max_left s 0).trans hs'.1.le)
    refine le_trans ?_ hanti
    rcases h.T_of_contact (surv_mem s') hgs.1 with h' | h'
    · apply h.beta_min (S1 s') (surv_mem s')
      refine ⟨a1, k1, fun x hx => contact_convex h.env.1 hl1 (surv_nonneg s') le_rfl hx.1 hx.2
        (by have := hgs.2; simp only [a1]; linarith) F4⟩
    · rw [show S1 s' = 1 from h']; exact h.beta_le_one
  have F7 : P.real {ω | Y i1 ω < 1} ≤ 1 - β := by
    let A : ℕ → Set Ω := fun m => {ω | Y i1 ω ≤ 1 - 1/((m:ℝ)+2)}
    have hAm : Monotone A := by
      intro m m' hmm ω (hω : Y i1 ω ≤ 1 - 1/((m:ℝ)+2))
      show Y i1 ω ≤ 1 - 1/((m':ℝ)+2)
      have : 1/((m':ℝ)+2) ≤ 1/((m:ℝ)+2) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmm 2)
      linarith
    have hU : {ω | Y i1 ω < 1} = ⋃ m, A m := by
      ext ω
      simp only [mem_setOf_eq, mem_iUnion, A]
      constructor
      · intro hω
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
        refine ⟨m, ?_⟩
        have : 1/((m:ℝ)+2) ≤ 1/((m:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · rintro ⟨m, hm⟩
        have : (0:ℝ) < 1/((m:ℝ)+2) := by positivity
        linarith
    have hb : ∀ m, P (A m) ≤ ENNReal.ofReal (1 - β) := by
      intro m
      rw [← ofReal_measureReal]
      apply ENNReal.ofReal_le_ofReal
      have : P.real {ω | Y i1 ω ≤ 1 - 1/((m:ℝ)+2)} = 1 - S1 (1 - 1/((m:ℝ)+2)) :=
        surv_compl (P := P) (hYm i1) (1 - 1/((m:ℝ)+2))
      have hp : (0:ℝ) < 1/((m:ℝ)+2) := by positivity
      have := F5 (1 - 1/((m:ℝ)+2)) (by linarith)
      simp only [A]; linarith
    have : P {ω | Y i1 ω < 1} ≤ ENNReal.ofReal (1 - β) := by
      rw [hU, hAm.measure_iUnion]; exact iSup_le hb
    exact ENNReal.toReal_le_of_le_ofReal (by linarith [h.beta_le_one]) this
  -- agents `j ≠ i1`
  intro j hj
  have hYj_le : ∀ᵐ ω ∂P, Y j ω ≤ 1 - Y i1 ω := by
    filter_upwards [hYs] with ω hs1
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({j, i1} : Finset (Fin n))) (f := fun i => Y i ω) (fun i _ _ => hY0 i ω)
    rw [Finset.sum_pair hj, hs1] at hpair; linarith
  rcases (hb0 j).lt_or_eq with hbj | hbj
  swap
  · refine ⟨1, one_pos, fun s hs => ?_⟩
    have : s = 0 := by
      have h2 := hs.2
      rw [show (∫ ω, xi j ω ∂P) = b j from rfl, ← hbj, zero_div] at h2
      exact le_antisymm h2 hs.1
    rw [this, hw.zero, mul_zero]
  have hbj1 : b j < 1 := (hbj_le j hj).trans_lt (by linarith)
  obtain ⟨kj, hkj⟩ := supporting h.env.1 hbj hbj1
  have hρj := opt_value h ha hbj hbj1 (hYm j) (hY0 j) (hY1 j) (hbud j) (hopt j)
  have goodj := contact_ae hw h.env hkj (hYm j) (hY0 j) (hY1 j) (hEY j) hρj
  set Sj := surv P (Y j) with hSj
  have G1 : ∀ s, 0 ≤ s → Sj s ≤ 1 - β := by
    intro s hs
    calc Sj s ≤ P.real {ω | Y i1 ω < 1} := by
          rw [hSj]
          show P.real {ω | s < Y j ω} ≤ _
          rw [measureReal_def, measureReal_def]
          refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
          filter_upwards [hYj_le] with ω hω (hω' : s < Y j ω)
          show Y i1 ω < 1; linarith
      _ ≤ 1 - β := F7
  have G2 : ∀ s, 1 - t ≤ s → Sj s = 0 := by
    intro s hs
    show P.real {ω | s < Y j ω} = 0
    refine (measureReal_eq_zero_iff (μ := P)).2 (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hYj_le, F3] with ω h1 h2 (h3 : s < Y j ω)
    linarith
  set aj := wb (b j) - kj * b j
  have hlj : ∀ x ∈ Icc (0:ℝ) 1, wb x ≤ aj + kj * x := fun x hx => by
    have := hkj x hx; simp only [aj]; linarith
  have G3 : wb 0 = aj + kj * 0 := by
    obtain ⟨s, hs, hgs⟩ := exists_good goodj (by linarith) (by linarith : 1 - t < 1) le_rfl
    have hS := G2 s hs.1.le
    have := hgs.2; rw [hS] at this; simp only [aj]; linarith
  have haj : aj = 0 := by rw [h.wb_zero] at G3; linarith
  set c := b j / (1 - t) with hc
  have hc0 : 0 < c := div_pos hbj (by linarith)
  have G4 : ∃ s ∈ Ioo 0 (1 - t), c ≤ Sj s ∧ w (Sj s) = wb (Sj s) ∧
      wb (Sj s) = wb (b j) + kj * (Sj s - b j) := by
    by_contra hcon
    push_neg at hcon
    have hae : ∀ᵐ s ∂(volume.restrict (Ioo (0:ℝ) (1 - t))), Sj s < c := by
      have hsub : ∀ᵐ s ∂(volume.restrict (Ioo (0:ℝ) (1-t))), s ∈ Ioo 0 (1-t) :=
        ae_restrict_mem measurableSet_Ioo
      have hg := ae_restrict_of_ae_restrict_of_subset
        (show Ioo (0:ℝ) (1-t) ⊆ Ioc 0 1 from fun s hs => ⟨hs.1, by linarith [hs.2]⟩) goodj
      filter_upwards [hsub, hg] with s hs hgs
      by_contra hge
      push_neg at hge
      exact absurd hgs.2 (hcon s hs hge hgs.1)
    have hint : ∀ u v : ℝ, IntervalIntegrable Sj volume u v :=
      fun u v => (surv_antitone (Y j)).intervalIntegrable
    have hSjint : ∫ s in (0:ℝ)..1, Sj s = b j := by
      rw [← integral_eq_surv (hYm j) (hY0 j) zero_le_one (hY1 j), hEY j]
    have e2 : ∫ s in (1-t)..1, Sj s = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0:ℝ))
          (fun s hs => G2 s hs.1.le)]
      simp
    have e1 : ∫ s in (0:ℝ)..(1-t), Sj s < b j := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      have hpos : 0 < ∫ s in Ioo (0:ℝ) (1-t), (c - Sj s) := by
        rw [integral_pos_iff_support_of_nonneg_ae
          (hae.mono fun s hs => sub_nonneg.2 hs.le) ((integrableOn_const (by simp)).sub
            ((hint 0 (1-t)).1.mono_set Ioo_subset_Ioc_self))]
        have hsupp : Function.support (fun s => c - Sj s) =ᵐ[volume.restrict (Ioo (0:ℝ) (1-t))] univ :=
          ae_eq_univ.2 (measure_eq_zero_iff_ae_notMem.2 (hae.mono fun s hs => by
            simp only [mem_compl_iff, Function.mem_support, not_not]
            exact (sub_pos.2 hs).ne'))
        rw [measure_congr hsupp, Measure.restrict_apply MeasurableSet.univ, univ_inter,
          Real.volume_Ioo]
        simp; linarith
      rw [integral_sub (integrableOn_const (by simp))
        ((hint 0 (1-t)).1.mono_set Ioo_subset_Ioc_self), setIntegral_const,
        Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul] at hpos
      have : (1 - t - 0) * c = b j := by rw [hc]; field_simp; ring
      linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1-t)) (hint (1-t) 1), e2]
      at hSjint
    linarith
  obtain ⟨s, hs, hcs, hcon1, hcon2⟩ := G4
  set x := Sj s
  have hxγ : x ≤ γ := by
    rcases h.T_of_contact (surv_mem s) hcon1 with h' | h'
    · exact h'
    · have := G1 s hs.1.le; rw [show Sj s = 1 from h'] at this; linarith [h.beta_pos]
  have hlin : ∀ p ∈ Icc (0:ℝ) x, w p = kj * p := by
    intro p hp
    have hcx := contact_convex h.env.1 hlj le_rfl (surv_le_one s) hp.1 hp.2 G3
      (by simp only [aj]; linarith)
    rw [h.con_gamma p ⟨hp.1, hp.2.trans hxγ⟩, hcx, haj, zero_add]
  have hx0 : 0 < x := hc0.trans_le hcs
  have hkj : 0 < kj := by
    have h1 := hlin x ⟨hx0.le, le_rfl⟩
    have h2 := env_ge_id hw h.env (surv_mem (μ := P) (Y := Y j) s)
    rw [← h.con_gamma x ⟨hx0.le, hxγ⟩, h1] at h2
    nlinarith
  exact ⟨kj, hkj, fun p hp => hlin p ⟨hp.1, hp.2.trans hcs⟩⟩

#print axioms crit_nec

/-- **Sufficiency** in (b): the document's allocation is an equilibrium at the price `P` when `w` is
linear on `[0, b_j/(1-t_γ)]` for every `j ≠ i1`. -/
theorem crit_suff {n : ℕ} (h : Hyp w wb β γ) (ha : EqAtomless.Atomless P)
    (xi : Fin (n+1) → Ω → ℝ) (hxi : IsAlloc (fun _ => (1:ℝ)) xi) (i1 : Fin (n+1))
    (hb1 : γ < ∫ ω, xi i1 ω ∂P) (hb1lt : ∫ ω, xi i1 ω ∂P < 1)
    (hlin : ∀ j, j ≠ i1 → ∃ κ : ℝ, 0 < κ ∧
      ∀ s ∈ Icc (0:ℝ) ((∫ ω, xi j ω ∂P) / (1 - ((∫ ω, xi i1 ω ∂P) - γ) / (1 - γ))),
        w s = κ * s) :
    ∃ Y : Fin (n+1) → Ω → ℝ, EqRduCor.IsEquilibriumAtReference P w 1 xi Y := by
  classical
  have hw := h.weight
  have hγ0 := h.gamma_nonneg
  have hγ1 := h.gamma_lt
  set b : Fin (n+1) → ℝ := fun i => ∫ ω, xi i ω ∂P with hbdef
  have hxi_int : ∀ i, Integrable (xi i) P := fun i => integrable_of_bounded (hxi.1 i) (hxi.2.1 i)
    (EqRduCor.alloc_bound hxi i)
  have hb0 : ∀ i, 0 ≤ b i := fun i => integral_nonneg (hxi.2.1 i)
  have hbsum : ∑ i, b i = 1 := by
    simp only [hbdef]; rw [← integral_finset_sum _ (fun i _ => hxi_int i)]; simp [hxi.2.2]
  have hbj_le : ∀ j, j ≠ i1 → b j ≤ 1 - b i1 := by
    intro j hj
    have := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({j, i1} : Finset (Fin (n+1)))) (f := b) (fun i _ _ => hb0 i)
    rw [Finset.sum_pair hj, hbsum] at this; linarith
  set t := (b i1 - γ) / (1 - γ) with htdef
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
  have htb : t + (1 - t) * γ = b i1 := by rw [htdef]; field_simp; ring
  set p : Fin (n+1) → ℝ := fun i => if i = i1 then 0 else b i / (1 - t) with hpdef
  have hp0 : ∀ i, 0 ≤ p i := fun i => by
    simp only [hpdef]; split_ifs
    · exact le_rfl
    · exact div_nonneg (hb0 i) (by linarith)
  have hpsum : ∑ i, p i = 1 - γ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1)]
    simp only [hpdef, if_pos rfl, zero_add]
    rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi)),
      ← Finset.sum_div]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1)] at hbsum
    rw [show ∑ i ∈ Finset.univ.erase i1, b i = 1 - b i1 by linarith, div_eq_iff (by linarith)]
    rw [htdef]; field_simp; ring
  obtain ⟨E, -, hEm, hPE⟩ := EqAtomless.divide P ha MeasurableSet.univ hγ0 (by simp; exact hγ1.le)
  have hPEc : P.real Eᶜ = 1 - γ := by rw [measureReal_compl hEm, probReal_univ, hPE]
  obtain ⟨C, hCm, hCd, hCu, hCp⟩ := EqAtomless.partition P ha hEm.compl p hp0 (by rw [hpsum, hPEc])
  have hCE : ∀ i, C i ⊆ Eᶜ := fun i => hCu ▸ subset_iUnion C i
  set D := E ∪ C i1 with hD
  have hDm : MeasurableSet D := hEm.union (hCm i1)
  have hPD : P.real D = γ := by
    rw [measureReal_union (disjoint_left.2 fun ω hE hC => hCE i1 hC hE) (hCm i1), hPE, hCp i1]
    simp [hpdef]
  set Y : Fin (n+1) → Ω → ℝ := fun i => if i = i1 then (fun ω => t + D.indicator (fun _ => 1 - t) ω)
    else (C i).indicator (fun _ => 1 - t) with hYdef
  have hYi1 : Y i1 = fun ω => t + D.indicator (fun _ => 1 - t) ω := by simp [hYdef]
  have hYj : ∀ j, j ≠ i1 → Y j = (C j).indicator (fun _ => 1 - t) := fun j hj => by
    simp [hYdef, hj]
  have hYm : ∀ i, Measurable (Y i) := fun i => by
    by_cases hi : i = i1
    · rw [hi, hYi1]; exact measurable_const.add (measurable_const.indicator hDm)
    · rw [hYj i hi]; exact measurable_const.indicator (hCm i)
  have hY0 : ∀ i ω, 0 ≤ Y i ω := fun i ω => by
    by_cases hi : i = i1
    · rw [hi, hYi1]; by_cases hω : ω ∈ D <;> simp [hω] <;> linarith
    · rw [hYj i hi]; by_cases hω : ω ∈ C i <;> simp [hω] <;> linarith
  have hY1 : ∀ i ω, Y i ω ≤ 1 := fun i ω => by
    by_cases hi : i = i1
    · rw [hi, hYi1]; by_cases hω : ω ∈ D <;> simp [hω] <;> linarith
    · rw [hYj i hi]; by_cases hω : ω ∈ C i <;> simp [hω] <;> linarith
  have hsum : ∀ ω, ∑ i, Y i ω = 1 := by
    intro ω
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
      Finset.sum_congr rfl (fun j hj => by rw [hYj j (Finset.ne_of_mem_erase hj)]), hYi1]
    by_cases hωD : ω ∈ D
    · have hz : ∀ j ∈ Finset.univ.erase i1, (C j).indicator (fun _ => 1 - t) ω = 0 := by
        intro j hj
        have hj' := Finset.ne_of_mem_erase hj
        have : ω ∉ C j := by
          rcases hωD with hE | hC
          · exact fun hc => hCE j hc hE
          · exact fun hc => disjoint_left.1 (hCd hj') hc hC
        simp [this]
      simp only [Finset.sum_eq_zero hz, indicator_of_mem hωD]; ring
    · have hωE : ω ∈ Eᶜ := fun hE => hωD (Or.inl hE)
      rw [← hCu] at hωE
      obtain ⟨j, hj⟩ := mem_iUnion.1 hωE
      have hji : j ≠ i1 := fun he => hωD (Or.inr (he ▸ hj))
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)]
      · simp [indicator_of_mem hj, indicator_of_notMem hωD]
      · intro k hk hkj
        have : ω ∉ C k := fun hc => disjoint_left.1 (hCd hkj) hc hj
        simp [this]
  have hEYi1 : ∫ ω, Y i1 ω ∂P = b i1 := by
    rw [hYi1, integral_add (integrable_const t) ((integrable_const _).indicator hDm), integral_const,
      integral_indicator_const _ hDm, probReal_univ, hPD, smul_eq_mul, smul_eq_mul, one_mul, ← htb]
    ring
  have hEYj : ∀ j, j ≠ i1 → ∫ ω, Y j ω ∂P = b j := by
    intro j hj
    rw [hYj j hj, integral_indicator_const _ (hCm j), hCp j, smul_eq_mul]
    simp only [hpdef, if_neg hj]
    field_simp
  refine ⟨Y, ⟨hYm, hY0, hsum⟩, fun i => ⟨?_, fun Z hZm hZ0 hZ1 hZb => ?_⟩⟩
  · by_cases hi : i = i1
    · rw [hi, hEYi1]
    · rw [hEYj i hi]
  · by_cases hi : i = i1
    · rw [hi] at hZb ⊢
      have hbi1_pos : 0 < b i1 := hγ0.trans_lt hb1
      have hρ := EqRduGammaA.mean_bound hw h.env hbi1_pos hb1lt hZm hZ0 hZ1 hZb
      have hρY : rho P w (Y i1) = wb (b i1) := by
        rw [hYi1]
        have := rho_two_level (μ := P) (Y := fun ω => t + D.indicator (fun _ => 1 - t) ω) hw
          (E1 := univ) (E2 := D) (d1 := t) (d2 := 1 - t) ht0.le (by linarith)
          (fun ω hω => by simp [hω]) (fun ω _ hω => by simp [hω])
          (fun ω hω => absurd (mem_univ ω) hω) (subset_univ D)
        rw [this, probReal_univ, hw.one, hPD, h.con_gamma γ ⟨hγ0, le_rfl⟩,
          h.aff_gamma ⟨hb1.le, hb1lt.le⟩, htdef]
        field_simp; ring
      rw [hρY]; exact hρ
    · obtain ⟨κ, hκ, hκlin⟩ := hlin i hi
      have hpi : p i = b i / (1 - t) := by simp [hpdef, hi]
      have hpi1 : p i ≤ 1 := by
        have := Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ i) (f := p)
        rw [hpsum] at this; linarith
      have hlin' : ∀ s ∈ Icc (0:ℝ) (p i), w s = κ * s := fun s hs => hκlin s (by rw [← hpi]; exact hs)
      have hρY : rho P w (Y i) = (1 - t) * w (p i) := by
        rw [hYj i hi, rho_ind hw (C i) (by linarith : (0:ℝ) ≤ 1 - t), hCp i]
      rcases (hb0 i).lt_or_eq with hbi | hbi
      · have hbi1 : b i < 1 := (hbj_le i hi).trans_lt (by linarith)
        have hρ := EqRduGammaA.mean_bound hw h.env hbi hbi1 hZm hZ0 hZ1 hZb
        have hpβ := pstar_le_beta h hpi1 hlin'
        have hbp : b i ≤ p i := by
          rw [hpi, le_div_iff₀ (by linarith)]; nlinarith [hb0 i]
        have hbγ : b i ≤ γ := hbp.trans (hpβ.trans h.beta_le_gamma)
        rw [hρY, hlin' (p i) ⟨hp0 i, le_rfl⟩, ← h.con_gamma (b i) ⟨hbi.le, hbγ⟩,
          hlin' (b i) ⟨hbi.le, hbp⟩] at *
        rw [hpi] at hρY ⊢
        calc rho P w Z ≤ κ * b i := hρ
          _ = (1 - t) * (κ * (b i / (1 - t))) := by field_simp
      · have hZb' : ∫ ω, Z ω ∂P ≤ 0 := by rw [show (0:ℝ) = b i from hbi]; exact hZb
        have hz : Z =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hZ0
          (integrable_of_bounded hZm hZ0 hZ1)).1 (le_antisymm hZb' (integral_nonneg hZ0))
        rw [rho_congr_ae hz, show (0 : Ω → ℝ) = fun _ => (0:ℝ) from rfl, rho_const hw le_rfl, hρY]
        have : 0 ≤ w (p i) := by
          have := hw.mono (by simp : (0:ℝ) ∈ Icc 0 1) ⟨hp0 i, hpi1⟩ (hp0 i)
          rwa [hw.zero] at this
        nlinarith

#print axioms crit_suff

/-- (b), existence criterion at the price `P` as an equivalence -/
theorem crit_iff {n : ℕ} (h : Hyp w wb β γ) (ha : EqAtomless.Atomless P)
    (xi : Fin (n+1) → Ω → ℝ) (hxi : IsAlloc (fun _ => (1:ℝ)) xi) (i1 : Fin (n+1))
    (hb1 : γ < ∫ ω, xi i1 ω ∂P) (hlt1 : 0 < P.real {ω | xi i1 ω < 1}) :
    (∃ Y : Fin (n+1) → Ω → ℝ, EqRduCor.IsEquilibriumAtReference P w 1 xi Y) ↔
    ∀ j, j ≠ i1 → ∃ κ : ℝ, 0 < κ ∧
      ∀ s ∈ Icc (0:ℝ) ((∫ ω, xi j ω ∂P) / (1 - ((∫ ω, xi i1 ω ∂P) - γ) / (1 - γ))),
        w s = κ * s := by
  have hxs : ∀ ω, ∑ i, xi i ω = 1 := hxi.2.2
  have hxle : ∀ ω, xi i1 ω ≤ 1 := EqRduCor.alloc_bound hxi i1
  constructor
  · rintro ⟨Y, ⟨hYm, hY0, hYs⟩, hY⟩
    have hY1 : ∀ i ω, Y i ω ≤ 1 := fun i ω => EqRduCor.alloc_bound ⟨hYm, hY0, hYs⟩ i ω
    exact crit_nec h ha xi hxi.1 hxi.2.1 hxs i1 hb1 hlt1 Y hYm hY0 hY1
      (Eventually.of_forall hYs) (fun i => (hY i).1) (fun i => (hY i).2)
  · intro hlin
    have hb1lt : ∫ ω, xi i1 ω ∂P < 1 := by
      have hi := integrable_of_bounded (μ := P) (hxi.1 i1) (hxi.2.1 i1) hxle
      have hpos : 0 < ∫ ω, (1 - xi i1 ω) ∂P := by
        rw [integral_pos_iff_support_of_nonneg (fun ω => sub_nonneg.2 (hxle ω))
          ((integrable_const 1).sub hi)]
        have : 0 < P {ω | xi i1 ω < 1} := by
          rw [measureReal_def] at hlt1; exact (ENNReal.toReal_pos_iff.1 hlt1).1
        exact this.trans_le (measure_mono fun ω (hω : xi i1 ω < 1) =>
          show (1 - xi i1 ω) ≠ 0 by linarith)
      rw [integral_sub (integrable_const 1) hi, integral_const, probReal_univ,
        smul_eq_mul, mul_one] at hpos
      linarith
    exact crit_suff h ha xi hxi i1 hb1 hb1lt hlin

/-- necessity for an equilibrium at an ARBITRARY price in the pointwise model: first `Q = P`
(EqRduGammaBC.part_b_price), then `crit_nec` -/
theorem crit_nec_any_price {n : ℕ} (h : Hyp w wb β γ) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (ha : EqAtomless.Atomless P)
    (xi : Fin n → Ω → ℝ) (hxm : ∀ i, Measurable (xi i)) (hx0 : ∀ i ω, 0 ≤ xi i ω)
    (hxs : ∀ ω, ∑ i, xi i ω = 1) (i1 : Fin n) (hb1 : γ < ∫ ω, xi i1 ω ∂P)
    (hlt1 : 0 < P.real {ω | xi i1 ω < 1})
    (Y : Fin n → Ω → ℝ) (hYm : ∀ i, Measurable (Y i)) (hY0 : ∀ i ω, 0 ≤ Y i ω)
    (hY1 : ∀ i ω, Y i ω ≤ 1) (hYs : ∀ᵐ ω ∂P, ∑ i, Y i ω = 1)
    (hbud : ∀ i, ∫ ω, Y i ω ∂Q ≤ ∫ ω, xi i ω ∂Q)
    (hopt : ∀ i (Z : Ω → ℝ), Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
      ∫ ω, Z ω ∂Q ≤ ∫ ω, xi i ω ∂Q → rho P w Z ≤ rho P w (Y i)) :
    Q = P ∧ ∀ j, j ≠ i1 → ∃ κ : ℝ, 0 < κ ∧
      ∀ s ∈ Icc (0:ℝ) ((∫ ω, xi j ω ∂P) / (1 - ((∫ ω, xi i1 ω ∂P) - γ) / (1 - γ))),
        w s = κ * s := by
  have hQP := (EqRduGammaBC.part_b_price P Q ha h.weight h.env h.beta_pos h.beta_le_one h.con_beta
    h.gamma_nonneg h.gamma_lt h.W3 xi hxm hx0 hxs i1 hb1 hlt1 Y hYm hY0 hY1 hYs hbud hopt).2
  subst hQP
  exact ⟨rfl, crit_nec h ha xi hxm hx0 hxs i1 hb1 hlt1 Y hYm hY0 hY1 hYs hbud hopt⟩

#print axioms crit_iff
#print axioms crit_nec_any_price

end EqRduGammaCrit
