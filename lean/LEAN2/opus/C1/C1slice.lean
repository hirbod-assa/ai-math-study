/-
eq:ups:C1, side remark "by Proposition eq:ups:slice the same holds for every n ≥ 2" (opus/C1,
follow-up), and "after scaling this is the H-RDU case X ≤ x0" for (iii).

Abstract UPS: `gUPS n φ X = {(φ(Y_1),…,φ(Y_n)) : Y allocation of X}` for a common utility functional
φ (all agents of the example are identical). EqBase's `UPS n μ w X` is `gUPS n (ρ_w) X` and the
capped RDU set `upsU μ w` of (i)/(ii) is `gUPS 2 (V ↦ ρ_w(min(V,1))) 2` (both by `rfl`).

* `slice` (Proposition eq:ups:slice for these agents): if φ depends only on the a.e. class, φ(0) = 0
  and φ(V) = 0 forces V = 0 a.e. (for 0 ≤ V ≤ X), then for n = m + 2
     {v ∈ UPS_n : v_3 = … = v_n = 0} = ext2 '' UPS_2          (ext2 v = (v_1, v_2, 0, …, 0)).
* `rho_eq_zero_ae`: for a weighting function with w > 0 on (0,1], ρ_w(V) = 0 forces V = 0 a.e.
  (0 ≤ V ≤ M). This is what "U_j(Y) = 0 forces Y = 0" needs; it holds for w_C, w2, w3
  (`wC_pos`, `w2_pos`, `w3_pos`), and min(V,1) = 0 iff V = 0 for V ≥ 0.
* `slice_dent`: a dent of UPS_2 (two points in, a convex combination out) gives a dent of UPS_n.
* (i), (ii), (iii) for every n = m + 2 ≥ 2: `C1_i_n`, `C1_ii_n`, `C1_iii_n` (and ¬Convex).
* H-RDU: `wC_hrdu`, `w3_hrdu` (w = w̄ on [0,1/n] for every n ≥ 2), and for (iii) with
  u(y) = min(y,2) (x0 = 2 ≥ X, concave, increasing, linear on [0,2], scale a = u(x0)/x0 = 1) the RDU
  set equals the distortion set (`rdu_eq_dist`), so `C1_iii_hrdu_n`: the dent holds in the H-RDU
  instance for every n ≥ 2.
The slice transfers non-convexity of the literal UPS only (as the proposition says), not of K;
convexity of K_n for n ≥ 3 is not claimed and not proved.
-/
import C1ab
import C1iiiK

open MeasureTheory Set EqBase ProbabilityTheory

namespace EqUpsC1

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- UPS for `n` identical agents with utility functional `φ` -/
def gUPS (n : ℕ) (φ : (Ω → ℝ) → ℝ) (X : Ω → ℝ) : Set (Fin n → ℝ) :=
  {u | ∃ Y, IsAlloc X Y ∧ ∀ i, u i = φ (Y i)}

omit [IsProbabilityMeasure μ] in
lemma UPS_eq_gUPS (n : ℕ) (w : ℝ → ℝ) (X : Ω → ℝ) : UPS (n := n) μ w X = gUPS n (rho μ w) X := rfl

omit [IsProbabilityMeasure μ] in
lemma upsU_eq_gUPS (w : ℝ → ℝ) :
    upsU μ w = gUPS 2 (fun V => rho μ w (fun ω => min (V ω) 1)) (fun _ => 2) := rfl

/-- `(v_1, v_2) ↦ (v_1, v_2, 0, …, 0)` -/
def ext2 (m : ℕ) (v : Fin 2 → ℝ) : Fin (m + 2) → ℝ :=
  fun i => if h : i.val < 2 then v ⟨i.val, h⟩ else 0

lemma ext2_comb (m : ℕ) (a b : Fin 2 → ℝ) (θ : ℝ) :
    θ • ext2 m a + (1 - θ) • ext2 m b = ext2 m (θ • a + (1 - θ) • b) := by
  funext i; simp only [ext2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : i.val < 2
  · rw [dif_pos h, dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h, dif_neg h]; ring

lemma ext2_inj (m : ℕ) : Function.Injective (ext2 m) := by
  intro a b h
  funext j
  have := congrFun h ⟨j.val, by omega⟩
  simpa [ext2, j.isLt] using this

omit [IsProbabilityMeasure μ] in
/-- Proposition eq:ups:slice for identical agents -/
theorem slice {m : ℕ} (φ : (Ω → ℝ) → ℝ) (X : Ω → ℝ)
    (hφae : ∀ V V' : Ω → ℝ, V =ᵐ[μ] V' → φ V = φ V') (hφ0 : φ (fun _ => 0) = 0)
    (hφz : ∀ V : Ω → ℝ, Measurable V → (∀ ω, 0 ≤ V ω) → (∀ ω, V ω ≤ X ω) → φ V = 0 →
      V =ᵐ[μ] 0) :
    {u ∈ gUPS (m + 2) φ X | ∀ i : Fin (m + 2), 2 ≤ i.val → u i = 0} = ext2 m '' gUPS 2 φ X := by
  ext u; constructor
  · rintro ⟨⟨Y, ⟨hm, hn, hs⟩, hu⟩, hz⟩
    -- the added agents get 0 a.s.
    have hle : ∀ i ω, Y i ω ≤ X ω := fun i ω => by
      rw [← hs ω]
      exact Finset.single_le_sum (f := fun j => Y j ω) (fun j _ => hn j ω) (Finset.mem_univ i)
    have hY0 : ∀ i : Fin m, Y i.succ.succ =ᵐ[μ] 0 := fun i =>
      hφz _ (hm _) (hn _) (hle _) (by rw [← hu]; exact hz _ (by simp))
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin m, Y i.succ.succ ω = 0 := ae_all_iff.mpr hY0
    let Y2 : Fin 2 → Ω → ℝ := ![Y 0, fun ω => ∑ i : Fin (m + 1), Y i.succ ω]
    have hA : IsAlloc X Y2 := by
      refine ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩
      · fin_cases i
        · exact hm 0
        · show Measurable (fun ω => ∑ i : Fin (m + 1), Y i.succ ω)
          exact Finset.measurable_sum _ (fun i _ => hm _)
      · fin_cases i
        · exact hn 0 ω
        · show 0 ≤ ∑ i : Fin (m + 1), Y i.succ ω
          exact Finset.sum_nonneg (fun i _ => hn _ ω)
      · rw [← hs ω, Fin.sum_univ_succ (f := fun i => Y i ω)]
        simp [Y2, Fin.sum_univ_two]
    have hae : (fun ω => ∑ i : Fin (m + 1), Y i.succ ω) =ᵐ[μ] Y 1 := by
      filter_upwards [hall] with ω hω
      rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun i _ => hω i)]
      simp
    refine ⟨![u 0, u 1], ⟨Y2, hA, fun i => ?_⟩, ?_⟩
    · fin_cases i
      · exact hu 0
      · show u 1 = φ (fun ω => ∑ i : Fin (m + 1), Y i.succ ω)
        rw [hφae _ _ hae]; exact hu 1
    · funext i
      unfold ext2
      by_cases h : i.val < 2
      · rw [dif_pos h]
        rcases i with ⟨k, hk⟩
        simp only at h
        interval_cases k <;> simp
      · rw [dif_neg h]; exact (hz i (by omega)).symm
  · rintro ⟨v, ⟨Y2, ⟨hm, hn, hs⟩, hv⟩, rfl⟩
    let Y : Fin (m + 2) → Ω → ℝ := fun i => if h : i.val < 2 then Y2 ⟨i.val, h⟩ else fun _ => 0
    refine ⟨⟨Y, ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩, fun i => ?_⟩, fun i hi => ?_⟩
    · by_cases h : i.val < 2
      · simp only [Y, dif_pos h]; exact hm _
      · simp only [Y, dif_neg h]; exact measurable_const
    · by_cases h : i.val < 2
      · simp only [Y, dif_pos h]; exact hn _ ω
      · simp only [Y, dif_neg h]; exact le_refl _
    · rw [← hs ω, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero]
      · simp [Y, Fin.sum_univ_two]
      · intro i _
        have : ¬ (i.succ.succ : Fin (m + 2)).val < 2 := by simp
        simp only [Y, dif_neg this]
    · unfold ext2
      by_cases h : i.val < 2
      · simp only [Y, dif_pos h]; exact hv _
      · simp only [Y, dif_neg h]; exact hφ0.symm
    · unfold ext2; rw [dif_neg (by omega)]

omit [IsProbabilityMeasure μ] in
/-- a dent of `UPS_2` is a dent of `UPS_n`, `n = m + 2` -/
theorem slice_dent {m : ℕ} (φ : (Ω → ℝ) → ℝ) (X : Ω → ℝ)
    (hφae : ∀ V V' : Ω → ℝ, V =ᵐ[μ] V' → φ V = φ V') (hφ0 : φ (fun _ => 0) = 0)
    (hφz : ∀ V : Ω → ℝ, Measurable V → (∀ ω, 0 ≤ V ω) → (∀ ω, V ω ≤ X ω) → φ V = 0 →
      V =ᵐ[μ] 0)
    {a b : Fin 2 → ℝ} {θ : ℝ} (ha : a ∈ gUPS 2 φ X) (hb : b ∈ gUPS 2 φ X)
    (hab : θ • a + (1 - θ) • b ∉ gUPS 2 φ X) :
    ext2 m a ∈ gUPS (m + 2) φ X ∧ ext2 m b ∈ gUPS (m + 2) φ X ∧
      θ • ext2 m a + (1 - θ) • ext2 m b ∉ gUPS (m + 2) φ X := by
  have hS := slice (m := m) (μ := μ) φ X hφae hφ0 hφz
  have mem : ∀ c ∈ gUPS 2 φ X, ext2 m c ∈ gUPS (m + 2) φ X := fun c hc => by
    have : ext2 m c ∈ ext2 m '' gUPS 2 φ X := ⟨c, hc, rfl⟩
    rw [← hS] at this; exact this.1
  refine ⟨mem a ha, mem b hb, fun h => hab ?_⟩
  rw [ext2_comb] at h
  have h' : ext2 m (θ • a + (1 - θ) • b) ∈
      {u ∈ gUPS (m + 2) φ X | ∀ i : Fin (m + 2), 2 ≤ i.val → u i = 0} :=
    ⟨h, fun i hi => by unfold ext2; rw [dif_neg (by omega)]⟩
  rw [hS] at h'
  obtain ⟨c, hc, hce⟩ := h'
  rwa [← ext2_inj m hce]

/-- `ρ_w(V) = 0` forces `V = 0` a.e. when `w > 0` on `(0,1]` -/
theorem rho_eq_zero_ae {w : ℝ → ℝ} (hw : IsWeight w) (hpos : ∀ s ∈ Ioc (0:ℝ) 1, 0 < w s)
    {V : Ω → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (h0 : ∀ ω, 0 ≤ V ω) (hM : ∀ ω, V ω ≤ M)
    (hz : rho μ w V = 0) : V =ᵐ[μ] 0 := by
  have key : ∀ t : ℝ, 0 < t → μ {ω | t < V ω} = 0 := by
    intro t ht
    by_contra hne
    have hs : 0 < surv μ V t := by
      unfold surv Measure.real
      exact ENNReal.toReal_pos hne (measure_ne_top _ _)
    have htM : t < M := by
      by_contra h; push_neg at h
      have := surv_eq_zero_of_ge (μ := μ) hM h; linarith
    have hint := fun a b => (wsurv_antitone (μ := μ) hw V).intervalIntegrable
      (μ := volume) (a := a) (b := b)
    rw [rho_eq_interval hw.zero hM0 hM,
      ← intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t M)] at hz
    have hnn : 0 ≤ ∫ r in t..M, w (surv μ V r) :=
      intervalIntegral.integral_nonneg htM.le (fun r _ => by
        have := hw.mono ⟨le_refl (0:ℝ), zero_le_one⟩ (surv_mem (μ := μ) (Y := V) r) (surv_nonneg (μ := μ) (Y := V) r)
        rw [hw.zero] at this; exact this)
    have hlow : ∫ r in (0:ℝ)..t, w (surv μ V t) ≤ ∫ r in (0:ℝ)..t, w (surv μ V r) :=
      intervalIntegral.integral_mono_on ht.le intervalIntegrable_const (hint 0 t)
        (fun r hr => wsurv_antitone hw V hr.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlow
    have hwp : 0 < w (surv μ V t) := hpos _ ⟨hs, surv_le_one t⟩
    have : 0 < t * w (surv μ V t) := mul_pos ht hwp
    linarith
  have hU : {ω | 0 < V ω} = ⋃ k : ℕ, {ω | 1 / ((k:ℝ) + 1) < V ω} := by
    ext ω; simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro h; exact exists_nat_one_div_lt h
    · rintro ⟨k, hk⟩; exact lt_trans (by positivity) hk
  have hnull : μ {ω | 0 < V ω} = 0 := by
    rw [hU]; exact measure_iUnion_null (fun k => key _ (by positivity))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ω hω
  simp only [mem_setOf_eq, not_lt] at hω
  exact le_antisymm hω (h0 ω)

/-! The two utility functionals of the example. -/

lemma dist_props {w : ℝ → ℝ} (hw : IsWeight w) (hpos : ∀ s ∈ Ioc (0:ℝ) 1, 0 < w s) {X : Ω → ℝ}
    {M : ℝ} (hM0 : 0 ≤ M) (hXM : ∀ ω, X ω ≤ M) :
    (∀ V V' : Ω → ℝ, V =ᵐ[μ] V' → rho μ w V = rho μ w V') ∧ rho μ w (fun _ => 0) = 0 ∧
    (∀ V : Ω → ℝ, Measurable V → (∀ ω, 0 ≤ V ω) → (∀ ω, V ω ≤ X ω) → rho μ w V = 0 →
      V =ᵐ[μ] 0) :=
  ⟨fun V V' h => rho_congr_ae h, rho_const hw le_rfl,
    fun V _ h0 hX hz => rho_eq_zero_ae hw hpos hM0 h0 (fun ω => le_trans (hX ω) (hXM ω)) hz⟩

lemma cap_props {w : ℝ → ℝ} (hw : IsWeight w) (hpos : ∀ s ∈ Ioc (0:ℝ) 1, 0 < w s) (X : Ω → ℝ) :
    (∀ V V' : Ω → ℝ, V =ᵐ[μ] V' →
      rho μ w (fun ω => min (V ω) 1) = rho μ w (fun ω => min (V' ω) 1)) ∧
    rho μ w (fun ω => min ((fun _ => (0:ℝ)) ω) 1) = 0 ∧
    (∀ V : Ω → ℝ, Measurable V → (∀ ω, 0 ≤ V ω) → (∀ ω, V ω ≤ X ω) →
      rho μ w (fun ω => min (V ω) 1) = 0 → V =ᵐ[μ] 0) := by
  refine ⟨fun V V' h => rho_congr_ae (by filter_upwards [h] with ω hω; rw [hω]), ?_, ?_⟩
  · have := rho_const (μ := μ) hw (le_refl (0:ℝ))
    simpa using this
  · intro V _ h0 _ hz
    have := rho_eq_zero_ae (μ := μ) hw hpos zero_le_one (fun ω => le_min (h0 ω) zero_le_one)
      (fun ω => min_le_right _ _) hz
    filter_upwards [this] with ω hω
    simp only [Pi.zero_apply] at hω ⊢
    rcases le_total (V ω) 1 with h | h
    · rwa [min_eq_left h] at hω
    · rw [min_eq_right h] at hω; norm_num at hω

end

/-! Positivity of the weighting functions on (0,1]. -/

lemma wC_pos : ∀ s ∈ Ioc (0:ℝ) 1, 0 < wC s := by
  rintro s ⟨h0, h1⟩
  unfold wC; split_ifs with h
  · nlinarith
  · nlinarith [sq_nonneg (s - 1/2)]

lemma w2_pos : ∀ s ∈ Ioc (0:ℝ) 1, 0 < w2 s := by
  rintro s ⟨h0, h1⟩
  unfold w2; split_ifs <;> linarith

lemma w3_pos : ∀ s ∈ Ioc (0:ℝ) 1, 0 < w3 s := by
  rintro s ⟨h0, h1⟩
  rcases w3_cover s h0.le h1 with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ |
    ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
  · linarith [w3_p0 c1 c2]
  · linarith [w3_p1 c1 c2]
  · linarith [w3_p2 c1 c2]
  · linarith [w3_p3 c1 c2]
  · linarith [w3_p4 c1 c2]
  · linarith [w3_p5 c1 c2]
  · linarith [w3_p6 c1 c2]
  · linarith [w3_p7 c1 c2]
  · linarith [w3_p8 c1 c2]
  · linarith [w3_p9 c1 c2]

/-! H-RDU: `w = w̄` on `[0, 1/n]` for every `n ≥ 2` (γ = 1/2). -/

theorem wC_hrdu (n : ℕ) (hn : 2 ≤ n) : ∀ s ∈ Icc (0:ℝ) (1 / n), wC s = wbC s := by
  intro s ⟨h0, h1⟩
  have : (1:ℝ) / n ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; exact_mod_cast (by omega : 1 * 2 ≤ 1 * n)
  exact wC_gamma.1.2 s ⟨h0, le_trans h1 this⟩

theorem w3_hrdu (n : ℕ) (hn : 2 ≤ n) : ∀ s ∈ Icc (0:ℝ) (1 / n), w3 s = wb3 s := by
  intro s ⟨h0, h1⟩
  have : (1:ℝ) / n ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; exact_mod_cast (by omega : 1 * 2 ≤ 1 * n)
  exact w3_gamma.1.2 s ⟨h0, le_trans h1 this⟩

/-! (i), (ii), (iii) for every number of agents `n = m + 2`. -/

lemma not_convex_of_dent {n : ℕ} {s : Set (Fin n → ℝ)} {x y : Fin n → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hx : x ∈ s) (hy : y ∈ s) (h : θ • x + (1 - θ) • y ∉ s) :
    ¬ Convex ℝ s := fun hc => h (hc hx hy hθ0 (by linarith) (by ring))

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- the capped RDU agents (u = min(·,1)) of (i)/(ii), `n` of them, `X ≡ 2` -/
abbrev upsUn (μ : Measure Ω) (n : ℕ) (w : ℝ → ℝ) : Set (Fin n → ℝ) :=
  gUPS n (fun V => rho μ w (fun ω => min (V ω) 1)) (fun _ => 2)

/-- (i) for `n = m + 2` agents -/
theorem C1_i_n (m : ℕ) {E : Set Ω} (hE : MeasurableSet E) (hPE : μ.real E = 1/5) :
    ext2 m ![36/125, 93/125] ∈ upsUn μ (m + 2) wC ∧ ext2 m ![1, 0] ∈ upsUn μ (m + 2) wC ∧
    (1/2 : ℝ) • ext2 m ![36/125, 93/125] + (1 - 1/2 : ℝ) • ext2 m ![1, 0] ∉ upsUn μ (m + 2) wC ∧
    ¬ Convex ℝ (upsUn μ (m + 2) wC) := by
  obtain ⟨h1, h2, h3⟩ := cap_props (μ := μ) wC_weight wC_pos (fun _ => (2:ℝ))
  have hmid : (1/2 : ℝ) • (![36/125, 93/125] : Fin 2 → ℝ) + (1 - 1/2 : ℝ) • ![1, 0] ∉
      upsU μ wC := by
    have e : (1 - 1/2 : ℝ) = 1/2 := by norm_num
    rw [e]; exact C1_i_mid
  have d := slice_dent (m := m) (μ := μ) _ _ h1 h2 h3 (C1_i hE hPE).1 C1_i_one hmid
  exact ⟨d.1, d.2.1, d.2.2, not_convex_of_dent (by norm_num) (by norm_num) d.1 d.2.1 d.2.2⟩

/-- (ii) for `n = m + 2` agents -/
theorem C1_ii_n (m : ℕ) :
    ext2 m ![1, 0] ∈ upsUn μ (m + 2) w2 ∧ ext2 m ![0, 1] ∈ upsUn μ (m + 2) w2 ∧
    (1/2 : ℝ) • ext2 m ![1, 0] + (1 - 1/2 : ℝ) • ext2 m ![0, 1] ∉ upsUn μ (m + 2) w2 ∧
    ¬ Convex ℝ (upsUn μ (m + 2) w2) := by
  obtain ⟨h1, h2, h3⟩ := cap_props (μ := μ) w2_weight w2_pos (fun _ => (2:ℝ))
  have hmid : (1/2 : ℝ) • (![1, 0] : Fin 2 → ℝ) + (1 - 1/2 : ℝ) • ![0, 1] ∉ upsU μ w2 := by
    have e : (1/2 : ℝ) • (![1, 0] : Fin 2 → ℝ) + (1 - 1/2 : ℝ) • ![0, 1] = ![1/2, 1/2] := by
      funext i; fin_cases i <;> simp <;> norm_num
    rw [e]; exact C1_ii.2.2
  have d := slice_dent (m := m) (μ := μ) _ _ h1 h2 h3 C1_ii.1 C1_ii.2.1 hmid
  exact ⟨d.1, d.2.1, d.2.2, not_convex_of_dent (by norm_num) (by norm_num) d.1 d.2.1 d.2.2⟩

/-- (iii) for `n = m + 2` distortion agents -/
theorem C1_iii_n (m : ℕ) {X : Ω → ℝ} (hX : Measurable X) (hX12 : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP2 : μ.real {ω | X ω = 2} = 4/5) {E : Set Ω} (hE : MeasurableSet E)
    (hE1 : E ⊆ {ω | X ω = 1}) (hPE : μ.real E = 1/10) :
    ext2 m P1 ∈ UPS (n := m + 2) μ w3 X ∧ ext2 m P2 ∈ UPS (n := m + 2) μ w3 X ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 → θ • ext2 m P1 + (1 - θ) • ext2 m P2 ∉ UPS (n := m + 2) μ w3 X) ∧
    ¬ Convex ℝ (UPS (n := m + 2) μ w3 X) := by
  have hX2 : ∀ ω, X ω ≤ 2 := fun ω => by rcases hX12 ω with h | h <;> linarith
  obtain ⟨h1, h2, h3⟩ := dist_props (μ := μ) w3_weight w3_pos (by norm_num) hX2
  have d := fun θ (h0 : 0 < θ) (h1' : θ < 1) => slice_dent (m := m) (μ := μ) _ X h1 h2 h3
    (P1_mem hX hX12 hP2 hE hE1 hPE) (P2_mem hX hX12 hP2) (seg_not_mem hX hX12 hP2 h0 h1')
  have d0 := d (1/2) (by norm_num) (by norm_num)
  exact ⟨d0.1, d0.2.1, fun θ h0 h1' => (d θ h0 h1').2.2,
    not_convex_of_dent (by norm_num) (by norm_num) d0.1 d0.2.1 d0.2.2⟩

/-- for allocations of `X ≤ 2`, RDU agents with `u = min(·,2)` are distortion agents -/
theorem rdu_eq_dist {n : ℕ} (w : ℝ → ℝ) {X : Ω → ℝ} (hX2 : ∀ ω, X ω ≤ 2) :
    gUPS n (fun V => rho μ w (fun ω => min (V ω) 2)) X = UPS (n := n) μ w X := by
  have key : ∀ Y : Fin n → Ω → ℝ, IsAlloc X Y → ∀ i,
      (fun ω => min (Y i ω) 2) = Y i := fun Y ⟨_, hn, hs⟩ i => funext fun ω => by
    apply min_eq_left
    have : Y i ω ≤ X ω := by
      rw [← hs ω]
      exact Finset.single_le_sum (f := fun j => Y j ω) (fun j _ => hn j ω) (Finset.mem_univ i)
    linarith [hX2 ω]
  ext u; constructor
  · rintro ⟨Y, hY, hu⟩; exact ⟨Y, hY, fun i => by rw [hu i]; simp only [key Y hY i]⟩
  · rintro ⟨Y, hY, hu⟩; exact ⟨Y, hY, fun i => by rw [hu i]; simp only [key Y hY i]⟩

/-- `u(y) = min(y,2)` is a utility of H-RDU type with `x0 = 2`: concave, increasing, linear on
`[0,2]`, `u(0) = 0 < u(2)` -/
theorem u2_hrdu : ConcaveOn ℝ (Ici 0) (fun y : ℝ => min y 2) ∧ Monotone (fun y : ℝ => min y 2) ∧
    (∀ y ∈ Icc (0:ℝ) 2, min y 2 = y) ∧ min (0:ℝ) 2 = 0 ∧ (0:ℝ) < min 2 2 := by
  refine ⟨?_, fun a b h => min_le_min_right 2 h, fun y hy => min_eq_left hy.2, by norm_num,
    by norm_num⟩
  exact (concaveOn_id (convex_Ici (0:ℝ))).inf (concaveOn_const (2:ℝ) (convex_Ici 0))

/-- (iii) as an H-RDU instance: `n = m + 2` RDU agents with `u = min(·,2)` (x0 = 2 ≥ X) and the
cavex `w3` with `w3 = w̄3` on `[0,1/n]`; the literal UPS is not convex -/
theorem C1_iii_hrdu_n (m : ℕ) {X : Ω → ℝ} (hX : Measurable X) (hX12 : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP2 : μ.real {ω | X ω = 2} = 4/5) {E : Set Ω} (hE : MeasurableSet E)
    (hE1 : E ⊆ {ω | X ω = 1}) (hPE : μ.real E = 1/10) :
    (∀ s ∈ Icc (0:ℝ) (1 / ((m + 2 : ℕ) : ℝ)), w3 s = wb3 s) ∧
    ¬ Convex ℝ (gUPS (m + 2) (fun V => rho μ w3 (fun ω => min (V ω) 2)) X) := by
  have hX2 : ∀ ω, X ω ≤ 2 := fun ω => by rcases hX12 ω with h | h <;> linarith
  refine ⟨w3_hrdu (m + 2) (by omega), ?_⟩
  rw [rdu_eq_dist w3 hX2]
  exact (C1_iii_n m hX hX12 hP2 hE hE1 hPE).2.2.2

end

end EqUpsC1

#print axioms EqUpsC1.slice
#print axioms EqUpsC1.slice_dent
#print axioms EqUpsC1.rho_eq_zero_ae
#print axioms EqUpsC1.C1_i_n
#print axioms EqUpsC1.C1_ii_n
#print axioms EqUpsC1.C1_iii_n
#print axioms EqUpsC1.C1_iii_hrdu_n
