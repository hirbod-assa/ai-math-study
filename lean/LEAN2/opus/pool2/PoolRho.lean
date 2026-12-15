/-
# rm:pool:thm — basic facts on `rho` and two real-analysis tools

* `g_bounds`        : an S-distortion function takes values in `[0,1]` on the cube.
* `shift_le`        : for antitone `[0,1]`-valued `φ, ψ` with `φ t ≤ ψ (t - δ)`,
                      `∫_[0,1) φ ≤ ∫_[0,1) ψ + δ` (the computation of Lemma rmP:pool:lip(b)).
* `rho_le_add`      : Lemma rmP:pool:lip: `X ≤ Y + δ` a.s. under every `P_j` gives
                      `ρ(X) ≤ ρ(Y) + δ` (with `δ = 0`: monotonicity, Lemma rmP:pool:lip(a)).
* `chord_of_local`  : a continuous function on `[0,1]` that satisfies the symmetric
                      inequality `2F(λ) ≤ F(λ+u)+F(λ-u)` for small `u` at every interior point
                      lies below its chord (used for Lemma rmP:pool:pair).
* `finset_gap`, `gap_above`, `gap_below` : finite sets of reals are uniformly separated.
-/
import PoolProb

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section

namespace RMPoolSuff

open RMPoolReal RMPoolProb

variable {s : ℕ}

lemma inCube_zero : InCube (0 : Fin s → ℝ) := fun _ => ⟨le_refl _, zero_le_one⟩

lemma inCube_one : InCube (fun _ : Fin s => (1:ℝ)) := fun _ => ⟨zero_le_one, le_refl _⟩

lemma g_bounds {g : (Fin s → ℝ) → ℝ} (hg : SDist g) {x : Fin s → ℝ} (hx : InCube x) :
    0 ≤ g x ∧ g x ≤ 1 := by
  obtain ⟨hm, h0, h1⟩ := hg
  constructor
  · rw [← h0]; exact hm 0 x inCube_zero hx (fun j => (hx j).1)
  · rw [← h1]; exact hm x _ hx inCube_one (fun j => (hx j).2)

lemma setIntegral_Ico_eq_interval (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Ico a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, integral_Ico_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]

lemma antitone_integrableOn {φ : ℝ → ℝ} (hφ : Antitone φ) :
    IntegrableOn φ (Ico (0:ℝ) 1) :=
  ((hφ.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ico_subset_Icc_self

/-- The shift computation of Lemma rmP:pool:lip(b). -/
lemma shift_le {φ ψ : ℝ → ℝ} (hφ : Antitone φ) (hψ : Antitone ψ)
    (hφ1 : ∀ t, φ t ≤ 1) (hψ0 : ∀ t, 0 ≤ ψ t) (hψ1 : ∀ t, ψ t ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t, φ t ≤ ψ (t - δ)) :
    ∫ t in Ico (0:ℝ) 1, φ t ≤ (∫ t in Ico (0:ℝ) 1, ψ t) + δ := by
  rw [setIntegral_Ico_eq_interval φ zero_le_one, setIntegral_Ico_eq_interval ψ zero_le_one]
  have hψI : ∀ a b : ℝ, IntervalIntegrable ψ volume a b := fun a b => hψ.intervalIntegrable
  have hφI : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b => hφ.intervalIntegrable
  have hψnn : 0 ≤ ∫ t in (0:ℝ)..1, ψ t :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => hψ0 t)
  rcases le_or_gt 1 δ with h1 | h1
  · have hle : ∫ t in (0:ℝ)..1, φ t ≤ ∫ t in (0:ℝ)..1, (1:ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one (hφI 0 1) intervalIntegrable_const
        (fun t _ => hφ1 t)
    have : ∫ t in (0:ℝ)..1, (1:ℝ) = 1 := by simp
    linarith
  · have step1 : ∫ t in (0:ℝ)..1, φ t ≤ ∫ t in (0:ℝ)..1, ψ (t - δ) :=
      intervalIntegral.integral_mono_on zero_le_one (hφI 0 1)
        (by simpa using ((hψI (-δ) (1 - δ)).comp_sub_right δ)) (fun t _ => h t)
    have step2 : ∫ t in (0:ℝ)..1, ψ (t - δ) = ∫ t in (0 - δ)..(1 - δ), ψ t :=
      intervalIntegral.integral_comp_sub_right ψ δ
    have split : ∫ t in (0 - δ)..(1 - δ), ψ t =
        (∫ t in (0 - δ)..0, ψ t) + ∫ t in (0:ℝ)..(1 - δ), ψ t :=
      (intervalIntegral.integral_add_adjacent_intervals (hψI _ _) (hψI _ _)).symm
    have b1 : ∫ t in (0 - δ)..0, ψ t ≤ δ := by
      have hle := intervalIntegral.integral_mono_on (by linarith : (0:ℝ) - δ ≤ 0) (hψI _ _)
        (intervalIntegrable_const (c := (1:ℝ))) (fun t _ => hψ1 t)
      have : ∫ t in (0 - δ)..(0:ℝ), (1:ℝ) = δ := by simp
      linarith
    have b2 : ∫ t in (0:ℝ)..(1 - δ), ψ t ≤ ∫ t in (0:ℝ)..1, ψ t := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hψI 0 (1 - δ)) (hψI (1 - δ) 1)
      have : 0 ≤ ∫ t in (1 - δ)..1, ψ t :=
        intervalIntegral.integral_nonneg (by linarith) (fun t _ => hψ0 t)
      linarith
    linarith

/-! ### `rho` -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hypothesis used throughout the sufficiency part: every scenario law is a probability. -/
def CondProb (μ : Measure Ω) (S : Fin s → Set Ω) : Prop :=
  ∀ j, IsProbabilityMeasure (cond μ (S j))

lemma surv_inCube {μ : Measure Ω} {S : Fin s → Set Ω} (hP : CondProb μ S) (X : Ω → ℝ) (t : ℝ) :
    InCube (surv μ S X t) := by
  intro j
  have := hP j
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

lemma surv_anti {μ : Measure Ω} {S : Fin s → Set Ω} (hP : CondProb μ S) (X : Ω → ℝ) {t t' : ℝ}
    (h : t ≤ t') : surv μ S X t' ≤ surv μ S X t := by
  intro j
  have := hP j
  exact measureReal_mono (fun ω (hω : t' < X ω) => (show t < X ω from lt_of_le_of_lt h hω))

lemma gsurv_anti {μ : Measure Ω} {S : Fin s → Set Ω} (hP : CondProb μ S) {g : (Fin s → ℝ) → ℝ}
    (hg : SDist g) (X : Ω → ℝ) : Antitone (fun t => g (surv μ S X t)) :=
  fun _ _ h => hg.1 _ _ (surv_inCube hP X _) (surv_inCube hP X _) (surv_anti hP X h)

/-- Lemma rmP:pool:lip: if `X ≤ Y + δ` almost surely under every `P_j`, then
`ρ(X) ≤ ρ(Y) + δ`. -/
theorem rho_le_add {μ : Measure Ω} {S : Fin s → Set Ω} (hP : CondProb μ S)
    {g : (Fin s → ℝ) → ℝ} (hg : SDist g) {X Y : Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j, ∀ᵐ ω ∂(cond μ (S j)), X ω ≤ Y ω + δ) :
    rho μ S g X ≤ rho μ S g Y + δ := by
  unfold rho
  refine shift_le (gsurv_anti hP hg X) (gsurv_anti hP hg Y)
    (fun t => (g_bounds hg (surv_inCube hP X t)).2)
    (fun t => (g_bounds hg (surv_inCube hP Y t)).1)
    (fun t => (g_bounds hg (surv_inCube hP Y t)).2) hδ (fun t => ?_)
  apply hg.1 _ _ (surv_inCube hP X t) (surv_inCube hP Y _)
  intro j
  have := hP j
  show (cond μ (S j)).real {ω | t < X ω} ≤ (cond μ (S j)).real {ω | t - δ < Y ω}
  have hae : {ω | t < X ω} ≤ᵐ[cond μ (S j)] {ω | t - δ < Y ω} := by
    filter_upwards [h j] with ω hω
    exact fun (h1 : t < X ω) => (show t - δ < Y ω by linarith)
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)

theorem rho_mono {μ : Measure Ω} {S : Fin s → Set Ω} (hP : CondProb μ S)
    {g : (Fin s → ℝ) → ℝ} (hg : SDist g) {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    rho μ S g X ≤ rho μ S g Y := by
  have := rho_le_add hP hg (X := X) (Y := Y) le_rfl
    (fun j => Eventually.of_forall (fun ω => by simpa using h ω))
  simpa using this

lemma rho_nonneg {μ : Measure Ω} {S : Fin s → Set Ω} (hP : CondProb μ S)
    {g : (Fin s → ℝ) → ℝ} (hg : SDist g) (X : Ω → ℝ) : 0 ≤ rho μ S g X :=
  setIntegral_nonneg measurableSet_Ico (fun t _ => (g_bounds hg (surv_inCube hP X t)).1)

/-- `rho` only depends on the survival vectors. -/
lemma rho_congr {μ : Measure Ω} {S : Fin s → Set Ω} (g : (Fin s → ℝ) → ℝ) {X Y : Ω → ℝ}
    (h : ∀ t, surv μ S X t = surv μ S Y t) : rho μ S g X = rho μ S g Y := by
  unfold rho; simp_rw [h]

/-! ### Chord inequality from a local symmetric inequality -/

theorem chord_of_local (F : ℝ → ℝ) (hc : ContinuousOn F (Icc 0 1))
    (hloc : ∀ l ∈ Ioo (0:ℝ) 1, ∃ r > 0, ∀ u, 0 < u → u < r → 2 * F l ≤ F (l + u) + F (l - u)) :
    ∀ l ∈ Icc (0:ℝ) 1, F l ≤ l * F 1 + (1 - l) * F 0 := by
  set ψ : ℝ → ℝ := fun l => F l - (l * F 1 + (1 - l) * F 0) with hψ
  have hψc : ContinuousOn ψ (Icc 0 1) := hc.sub (by fun_prop)
  by_contra hcon
  push Not at hcon
  obtain ⟨l1, hl1, hlt⟩ := hcon
  have hpos : 0 < ψ l1 := by simp only [hψ]; linarith
  obtain ⟨c0, hc0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hψc
  have hmax' : ∀ x ∈ Icc (0:ℝ) 1, ψ x ≤ ψ c0 := fun x hx => isMaxOn_iff.1 hmax x hx
  set Mx := ψ c0 with hMx
  set K := Icc (0:ℝ) 1 ∩ ψ ⁻¹' {Mx} with hK
  have hKc : IsClosed K := hψc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hKne : K.Nonempty := ⟨c0, hc0, rfl⟩
  have hKcpt : IsCompact K := isCompact_Icc.of_isClosed_subset hKc inter_subset_left
  set c := sInf K with hc
  have hcK : c ∈ K := hKcpt.sInf_mem hKne
  have hbdd : BddBelow K := ⟨0, fun x hx => hx.1.1⟩
  have hMpos : 0 < Mx := lt_of_lt_of_le hpos (hmax' l1 hl1)
  have hψ0 : ψ 0 = 0 := by simp [hψ]
  have hψ1 : ψ 1 = 0 := by simp [hψ]
  have hcψ : ψ c = Mx := hcK.2
  have hc01 : c ∈ Icc (0:ℝ) 1 := hcK.1
  have hcpos : 0 < c := by
    rcases eq_or_lt_of_le hc01.1 with h | h
    · rw [← h] at hcψ; rw [hψ0] at hcψ; linarith
    · exact h
  have hclt : c < 1 := by
    rcases eq_or_lt_of_le hc01.2 with h | h
    · rw [h] at hcψ; rw [hψ1] at hcψ; linarith
    · exact h
  obtain ⟨r, hr, hloc'⟩ := hloc c ⟨hcpos, hclt⟩
  set u := min (r / 2) (min (c / 2) ((1 - c) / 2)) with hu
  have hu0 : 0 < u := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hur : u < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have huc : u ≤ c / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hu1 : u ≤ (1 - c) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have h2 := hloc' u hu0 hur
  have hp : ψ (c + u) ≤ Mx := hmax' _ ⟨by linarith, by linarith⟩
  have hm : ψ (c - u) < Mx := by
    have hle : ψ (c - u) ≤ Mx := hmax' _ ⟨by linarith, by linarith⟩
    rcases eq_or_lt_of_le hle with h | h
    · have hmem : c - u ∈ K := ⟨⟨by linarith, by linarith⟩, h⟩
      have := csInf_le hbdd hmem
      linarith
    · exact h
  have e1 : ψ (c + u) + ψ (c - u) - 2 * ψ c = F (c + u) + F (c - u) - 2 * F c := by
    simp only [hψ]; ring
  linarith

/-! ### Gaps in finite sets of reals -/

lemma finset_gap (A : Finset ℝ) : ∃ ε > 0, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ε ≤ |a - b| := by
  classical
  set D := ((A ×ˢ A).filter (fun q => q.1 ≠ q.2)).image (fun q => |q.1 - q.2|) with hD
  by_cases hne : D.Nonempty
  · refine ⟨D.min' hne, ?_, ?_⟩
    · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 (D.min'_mem hne)
      rw [← hqe]
      rw [Finset.mem_filter] at hq
      exact abs_pos.2 (sub_ne_zero.2 hq.2)
    · intro a ha b hb hab
      exact D.min'_le _ (Finset.mem_image.2 ⟨(a, b), by simp [ha, hb, hab], rfl⟩)
  · refine ⟨1, one_pos, fun a ha b hb hab => ?_⟩
    exact absurd ⟨_, Finset.mem_image.2 ⟨(a, b), by simp [ha, hb, hab], rfl⟩⟩ hne

lemma gap_above (A : Finset ℝ) (m : ℝ) : ∃ ε > 0, ∀ a ∈ A, a < m + ε → a ≤ m := by
  classical
  obtain ⟨ε, hε, hgap⟩ := finset_gap (insert m A)
  refine ⟨ε, hε, fun a ha hlt => ?_⟩
  by_contra hcon
  push Not at hcon
  have := hgap a (Finset.mem_insert_of_mem ha) m (Finset.mem_insert_self _ _) (ne_of_gt hcon)
  rw [abs_of_pos (by linarith)] at this
  linarith

lemma gap_below (A : Finset ℝ) (M : ℝ) : ∃ ε > 0, ∀ a ∈ A, M - ε < a → M ≤ a := by
  classical
  obtain ⟨ε, hε, hgap⟩ := finset_gap (insert M A)
  refine ⟨ε, hε, fun a ha hlt => ?_⟩
  by_contra hcon
  push Not at hcon
  have := hgap a (Finset.mem_insert_of_mem ha) M (Finset.mem_insert_self _ _) (ne_of_lt hcon)
  rw [abs_of_neg (by linarith)] at this
  linarith

end RMPoolSuff
