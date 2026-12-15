
namespace LPB1

/-! ## CREDIT Part B, Theorem 2.11 (pB:smooth): smoothing a weighting -/

/-- `u` is bi-Lipschitz on `I` with constants `0 < m ≤ M` (H8-note assumption (B)). -/
def BiLip (a b m M : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < m ∧ m ≤ M ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, y < x →
    m * (x - y) ≤ u x - u y ∧ u x - u y ≤ M * (x - y)

lemma BiLip.le_of_le {a b m M : ℝ} {u : ℝ → ℝ} (hB : BiLip a b m M u) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hyx : y ≤ x) :
    m * (x - y) ≤ u x - u y ∧ u x - u y ≤ M * (x - y) := by
  rcases eq_or_lt_of_le hyx with h | h
  · subst h; simp
  · exact hB.2.2 x hx y hy h

lemma BiLip.mono {a b m M : ℝ} {u : ℝ → ℝ} (hB : BiLip a b m M u) :
    MonotoneOn u (Set.Icc a b) := by
  intro y hy x hx hyx
  have := (hB.le_of_le hx hy hyx).1
  nlinarith [hB.1]

/-- `V` only depends on the values of `h` at the levels of `X`. -/
lemma V_congr_levels (u h h' : ℝ → ℝ) (X : Lottery)
    (hl : ∀ y ∈ X.supp, h (X.S y) = h' (X.S y) ∧ h (X.Sgt y) = h' (X.Sgt y)) :
    V u h X = V u h' X := by
  unfold V
  apply Finset.sum_congr rfl
  intro y hy
  rw [(hl y hy).1, (hl y hy).2]

namespace Lottery
variable (X : Lottery)

lemma mean_ge_bot : X.bot ≤ X.mean := by
  unfold mean
  calc X.bot = ∑ x ∈ X.supp, X.p x * X.bot := by rw [← Finset.sum_mul, X.total, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (X.bot_le hx) (X.p_nonneg hx))

lemma mean_le_top : X.mean ≤ X.top := by
  unfold mean
  calc ∑ x ∈ X.supp, X.p x * x ≤ ∑ x ∈ X.supp, X.p x * X.top :=
        Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (X.le_top hx) (X.p_nonneg hx))
    _ = X.top := by rw [← Finset.sum_mul, X.total, one_mul]

lemma mean_mem {a b : ℝ} (hX : X.InI a b) : X.mean ∈ Set.Icc a b :=
  ⟨le_trans (hX _ X.bot_mem).1 X.mean_ge_bot, le_trans X.mean_le_top (hX _ X.top_mem).2⟩

/-- The largest value whose level `P(X ≥ x)` exceeds `θ`. -/
lemma exists_xl (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ xl ∈ X.supp, θ < X.S xl ∧ (∀ x ∈ X.supp, θ < X.S x → x ≤ xl) ∧ X.Sgt xl ≤ θ := by
  classical
  set F := X.supp.filter (fun x => θ < X.S x)
  have hbotF : X.bot ∈ F := Finset.mem_filter.2 ⟨X.bot_mem, by
    rw [X.S_eq_one_of_le (fun x hx => X.bot_le hx)]; exact hθ1⟩
  have hFne : F.Nonempty := ⟨_, hbotF⟩
  set xl := F.max' hFne
  have hxlF : xl ∈ F := Finset.max'_mem F hFne
  have hmax : ∀ x ∈ X.supp, θ < X.S x → x ≤ xl := fun x hx h =>
    Finset.le_max' F x (Finset.mem_filter.2 ⟨hx, h⟩)
  refine ⟨xl, (Finset.mem_filter.1 hxlF).1, (Finset.mem_filter.1 hxlF).2, hmax, ?_⟩
  by_cases hne : (X.supp.filter (fun x => xl < x)).Nonempty
  · set z := (X.supp.filter (fun x => xl < x)).min' hne
    have hzm := Finset.min'_mem _ hne
    have hz : z ∈ X.supp := (Finset.mem_filter.1 hzm).1
    have hxlz : xl < z := (Finset.mem_filter.1 hzm).2
    rw [X.Sgt_eq_S_of_gap hxlz (fun w hw h => Finset.min'_le _ w (Finset.mem_filter.2 ⟨hw, h⟩))]
    by_contra hc
    push Not at hc
    exact absurd (hmax z hz hc) (not_le.2 hxlz)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : X.Sgt xl = 0 := by unfold Sgt; rw [hne, Finset.sum_empty]
    rw [this]; exact hθ0

end Lottery

/-- **Lifting estimate** (proofs of H8-note Lemmas lem:S1, lem:S3).  If `H` is affine with
slope `K ≥ 0` on `(θ, 1]` and `x_l` is the largest value with level `> θ`, then lifting the mass
below `x_l` up to `x_l` (`Y = max(X, x_l)`) raises `V_H` by at least `K m (E Y - E X)`. -/
lemma lift_bound (a b m M θ K : ℝ) (u H : ℝ → ℝ) (hB : BiLip a b m M u) (hK : 0 ≤ K)
    (hH : ∀ s ∈ Set.Ioc θ 1, ∀ s' ∈ Set.Ioc θ 1, H s - H s' = K * (s - s'))
    (X : Lottery) (hX : X.InI a b) (xl : ℝ) (hxl : xl ∈ X.supp) (hSxl : θ < X.S xl) :
    V u H X + K * m * ((X.map (fun x => max x xl)).mean - X.mean) ≤
      V u H (X.map (fun x => max x xl)) := by
  have hmono : MonotoneOn (fun x => max x xl) X.supp := fun x _ y _ h => max_le_max_right xl h
  rw [X.V_map u H _ hmono, X.map_mean]
  unfold V Lottery.mean
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  rcases le_or_gt xl x with h | h
  · rw [max_eq_left h]; ring_nf; exact le_rfl
  · rw [max_eq_right h.le]
    have hS1 : θ < X.Sgt x := lt_of_lt_of_le hSxl (X.S_le_Sgt_of_lt h)
    have hS2 : θ < X.S x := lt_of_lt_of_le hS1 (X.Sgt_le_S x)
    have hπ : H (X.S x) - H (X.Sgt x) = K * X.p x := by
      rw [hH _ ⟨hS2, X.S_le_one x⟩ _ ⟨hS1, X.Sgt_le_one x⟩, X.S_sub_Sgt hx]
    have hu := (hB.le_of_le (hX xl hxl) (hX x hx) h.le).1
    have hp := X.p_nonneg hx
    rw [hπ]
    have : K * m * (X.p x * (xl - x)) ≤ K * X.p x * (u xl - u x) := by
      have := mul_le_mul_of_nonneg_left hu (mul_nonneg hK hp)
      nlinarith
    nlinarith

/-- Levels of the lifted lottery `Y = max(X, x_l)`: `1` at `x_l`, and `≤ θ` above. -/
lemma lift_levels (θ : ℝ) (X : Lottery) (xl : ℝ) (hSgt : X.Sgt xl ≤ θ) (y : ℝ)
    (hy : y ∈ (X.map (fun x => max x xl)).supp) :
    ((X.map (fun x => max x xl)).S y = 1 ∨ (X.map (fun x => max x xl)).S y ≤ θ) ∧
      (X.map (fun x => max x xl)).Sgt y ≤ θ := by
  rw [Lottery.map_supp, Finset.mem_image] at hy
  obtain ⟨x, _, rfl⟩ := hy
  have hge : xl ≤ max x xl := le_max_right _ _
  have hup : ∀ x' : ℝ, xl < max x' xl → xl < x' := by
    intro x' h
    rcases lt_max_iff.1 h with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hge with h | h
    · left
      rw [← h, Lottery.map_S]
      rw [Finset.filter_true_of_mem (fun x' _ => le_max_right x' xl)]
      exact X.total
    · right
      rw [Lottery.map_S]
      refine le_trans ?_ hSgt
      exact X.sum_filter_mono (fun x' _ hx' => hup x' (lt_of_lt_of_le h hx'))
  · rw [Lottery.map_Sgt]
    refine le_trans ?_ hSgt
    exact X.sum_filter_mono (fun x' _ hx' => hup x' (lt_of_le_of_lt hge hx'))


lemma lift_mean_ge (X : Lottery) (xl : ℝ) : X.mean ≤ (X.map (fun x => max x xl)).mean := by
  rw [X.map_mean]
  unfold Lottery.mean
  exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (le_max_left _ _) (X.p_nonneg hx))

lemma lift_InI {a b : ℝ} (X : Lottery) (hX : X.InI a b) {xl : ℝ} (hxl : xl ∈ X.supp) :
    (X.map (fun x => max x xl)).InI a b :=
  X.map_InI _ (fun x hx => ⟨le_trans (hX x hx).1 (le_max_left _ _),
    max_le (hX x hx).2 (hX xl hxl).2⟩)

/-- **Lemma S1 (a ramp into 1)**, H8-note Lemma lem:S1: replacing `h` on `(θ, 1]` by the line
`1 - L(1-s)` with `L m ≥ M` keeps `k`-WRA. -/
lemma ramp_kWRA (a b m M : ℝ) (u h : ℝ → ℝ) (hB : BiLip a b m M u) (hw : IsWeighting h)
    (k : ℕ) (hk : kWRA k a b u h) (θ L : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hL0 : 0 ≤ L)
    (hL : M ≤ L * m) :
    kWRA k a b u (fun s => if s ≤ θ then h s else 1 - L * (1 - s)) := by
  intro X hX hcard
  set H : ℝ → ℝ := fun s => if s ≤ θ then h s else 1 - L * (1 - s) with hHdef
  obtain ⟨xl, hxl, hSxl, -, hSgt⟩ := X.exists_xl θ hθ0 hθ1
  set Y := X.map (fun x => max x xl) with hY
  have hHaff : ∀ s ∈ Set.Ioc θ 1, ∀ s' ∈ Set.Ioc θ 1, H s - H s' = L * (s - s') := by
    intro s hs s' hs'
    simp only [hHdef, if_neg (not_le.2 hs.1), if_neg (not_le.2 hs'.1)]
    ring
  have hlift := lift_bound a b m M θ L u H hB hL0 hHaff X hX xl hxl hSxl
  have hVY : V u H Y = V u h Y := by
    apply V_congr_levels
    intro y hy
    obtain ⟨h1, h2⟩ := lift_levels θ X xl hSgt y hy
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | h1
      · rw [h1]; simp only [hHdef, if_neg (not_le.2 hθ1)]; rw [hw.2.2.1]; ring
      · simp only [hHdef]; rw [if_pos h1]
    · simp only [hHdef]; rw [if_pos h2]
  have hYI : Y.InI a b := lift_InI X hX hxl
  have hgY : gap u h Y ≤ 0 := hk Y hYI (le_trans (X.map_card_le _) hcard)
  have hD : X.mean ≤ Y.mean := lift_mean_ge X xl
  have hMD := (hB.le_of_le (Y.mean_mem hYI) (X.mean_mem hX) hD).2
  unfold gap at hgY ⊢
  have hm := hB.1
  have : 0 ≤ (L * m - M) * (Y.mean - X.mean) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Layer bound used for Lemma S3: if `H ≤ λ·id` at the levels above the bottom, then
`V_H(Z) ≤ u(x_1) + λ M (E Z - x_1)`. -/
lemma V_le_of_low_levels (a b m M lam : ℝ) (u H : ℝ → ℝ) (hB : BiLip a b m M u)
    (H0 : H 0 = 0) (H1 : H 1 = 1) (hlam : 0 ≤ lam)
    (Z : Lottery) (hZ : Z.InI a b) (hlow : ∀ y ∈ Z.supp, Z.bot < y → H (Z.S y) ≤ lam * Z.S y) :
    V u H Z ≤ u Z.bot + lam * M * (Z.mean - Z.bot) := by
  rw [V_layer u H Z H0 H1]
  have hmean : Z.mean = Z.bot + ∑ x ∈ Z.supp.filter (fun x => Z.bot < x), Z.S x * (x - Z.prev x) := by
    have := Z.layer id id
    simp only [id] at this
    have e : ∑ x ∈ Z.supp, (Z.S x - Z.Sgt x) * x = Z.mean := by
      unfold Lottery.mean
      apply Finset.sum_congr rfl
      intro x hx; rw [Z.S_sub_Sgt hx]
    rw [← e, this]; ring
  rw [hmean, add_sub_cancel_left, Finset.mul_sum]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro x hx
  have hx' := Finset.mem_filter.1 hx
  have hpm := Z.prev_mem_of_bot_lt hx'.2
  have hle := Z.prev_le x
  have hinc := hB.le_of_le (hZ x hx'.1) (hZ _ hpm) hle
  have hS := Z.S_nonneg x
  have h1 : H (Z.S x) * (u x - u (Z.prev x)) ≤ lam * Z.S x * (u x - u (Z.prev x)) :=
    mul_le_mul_of_nonneg_right (hlow x hx'.1 hx'.2)
      (le_trans (mul_nonneg hB.1.le (sub_nonneg.2 hle)) hinc.1)
  have h2 : lam * Z.S x * (u x - u (Z.prev x)) ≤ lam * Z.S x * (M * (x - Z.prev x)) :=
    mul_le_mul_of_nonneg_left hinc.2 (mul_nonneg hlam hS)
  nlinarith

/-- The convex weighting `h_c(s) = max(λ s, 1 - (1-s)/λ)` of Lemma S3, `λ = m/M`. -/
noncomputable def hc (lam : ℝ) : ℝ → ℝ := fun s => max (lam * s) (1 - (1 - s) / lam)

lemma hc_eq_low {lam s : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hs : s ≤ 1 / (1 + lam)) :
    hc lam s = lam * s := by
  unfold hc
  apply max_eq_left
  have hs' : s * (1 + lam) ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at hs
  have key : (1 - lam * s) * lam ≤ 1 - s := by
    nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hs')]
  have := (le_div_iff₀ hl0).2 key
  linarith

lemma hc_eq_high {lam s : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hs : 1 / (1 + lam) ≤ s) :
    hc lam s = 1 - (1 - s) / lam := by
  unfold hc
  apply max_eq_right
  have hs' : 1 ≤ s * (1 + lam) := by rwa [div_le_iff₀ (by linarith)] at hs
  have key : 1 - s ≤ (1 - lam * s) * lam := by
    nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hs')]
  have := (div_le_iff₀ hl0).2 key
  linarith

/-- **Lemma S3**, H8-note Lemma lem:S3: `(u, h_c)` is WRA for `λ = m/M`. -/
lemma hc_WRA (a b m M : ℝ) (u : ℝ → ℝ) (hB : BiLip a b m M u) : WRA a b u (hc (m / M)) := by
  intro X hX
  have hm := hB.1
  have hM : 0 < M := lt_of_lt_of_le hB.1 hB.2.1
  set lam := m / M with hlam
  have hl0 : 0 < lam := div_pos hm hM
  have hl1 : lam ≤ 1 := (div_le_one hM).2 hB.2.1
  set θ := 1 / (1 + lam) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  obtain ⟨xl, hxl, hSxl, -, hSgt⟩ := X.exists_xl θ hθ0 hθ1
  set Y := X.map (fun x => max x xl) with hY
  have hHaff : ∀ s ∈ Set.Ioc θ 1, ∀ s' ∈ Set.Ioc θ 1,
      hc lam s - hc lam s' = (1 / lam) * (s - s') := by
    intro s hs s' hs'
    rw [hc_eq_high hl0 hl1 hs.1.le, hc_eq_high hl0 hl1 hs'.1.le]
    field_simp; ring
  have hlift := lift_bound a b m M θ (1 / lam) u (hc lam) hB (by positivity) hHaff X hX xl hxl hSxl
  have hYI : Y.InI a b := lift_InI X hX hxl
  have hc0 : hc lam 0 = 0 := by rw [hc_eq_low hl0 hl1 hθ0]; ring
  have hc1 : hc lam 1 = 1 := by rw [hc_eq_high hl0 hl1 hθ1.le]; ring
  have hlow : ∀ y ∈ Y.supp, Y.bot < y → hc lam (Y.S y) ≤ lam * Y.S y := by
    intro y hy hby
    have h1 : Y.S y ≤ Y.Sgt Y.bot := Y.S_le_Sgt_of_lt hby
    have h2 := (lift_levels θ X xl hSgt Y.bot Y.bot_mem).2
    rw [hc_eq_low hl0 hl1 (le_trans h1 h2)]
  have hVY := V_le_of_low_levels a b m M lam u (hc lam) hB hc0 hc1 hl0.le Y hYI hlow
  have hlamM : lam * M = m := by rw [hlam]; field_simp
  have h1m : 1 / lam * m = M := by rw [hlam]; field_simp
  rw [hlamM] at hVY
  rw [h1m] at hlift
  have hD : X.mean ≤ Y.mean := lift_mean_ge X xl
  have hbotY : Y.bot ≤ Y.mean := Y.mean_ge_bot
  have hu1 := (hB.le_of_le (Y.mean_mem hYI) (hYI _ Y.bot_mem) hbotY).1
  have hu2 := (hB.le_of_le (Y.mean_mem hYI) (X.mean_mem hX) hD).2
  unfold gap
  linarith


/-! ### Averaging (replaces the ramps of H8-note Lemma lem:S2) -/

/-- Moving average `A(s) = (1/η) ∫_{s-η}^{s} f`. -/
noncomputable def avg (f : ℝ → ℝ) (η : ℝ) : ℝ → ℝ := fun s => (1 / η) * ∫ r in (s - η)..s, f r

lemma avg_continuous (f : ℝ → ℝ) (hf : Monotone f) (η : ℝ) : Continuous (avg f η) := by
  have hint : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hf.intervalIntegrable
  have e : ∀ s, ∫ r in (s - η)..s, f r = (∫ r in (0:ℝ)..s, f r) - ∫ r in (0:ℝ)..(s - η), f r :=
    fun s => (intervalIntegral.integral_interval_sub_left (hint 0 s) (hint 0 (s - η))).symm
  unfold avg
  simp_rw [e]
  exact continuous_const.mul ((intervalIntegral.continuous_primitive hint 0).sub
    ((intervalIntegral.continuous_primitive hint 0).comp (continuous_id.sub continuous_const)))

lemma avg_le (f : ℝ → ℝ) (hf : Monotone f) {η : ℝ} (hη : 0 < η) (s : ℝ) : avg f η s ≤ f s := by
  unfold avg
  have h1 : ∫ r in (s - η)..s, f r ≤ ∫ r in (s - η)..s, f s :=
    intervalIntegral.integral_mono_on (by linarith) hf.intervalIntegrable
      intervalIntegrable_const (fun r hr => hf hr.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, show s - (s - η) = η by ring] at h1
  calc 1 / η * ∫ r in (s - η)..s, f r ≤ 1 / η * (η * f s) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = f s := by field_simp

lemma le_avg (f : ℝ → ℝ) (hf : Monotone f) {η : ℝ} (hη : 0 < η) (s : ℝ) :
    f (s - η) ≤ avg f η s := by
  unfold avg
  have h1 : ∫ r in (s - η)..s, f (s - η) ≤ ∫ r in (s - η)..s, f r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      hf.intervalIntegrable (fun r hr => hf hr.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, show s - (s - η) = η by ring] at h1
  calc f (s - η) = 1 / η * (η * f (s - η)) := by field_simp
    _ ≤ 1 / η * ∫ r in (s - η)..s, f r := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma avg_mono (f : ℝ → ℝ) (hf : Monotone f) {η : ℝ} (hη : 0 < η) : Monotone (avg f η) := by
  intro s s' hss
  unfold avg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := intervalIntegral.integral_comp_add_right f (s' - s) (a := s - η) (b := s)
  rw [show s - η + (s' - s) = s' - η by ring, show s + (s' - s) = s' by ring] at e
  rw [← e]
  apply intervalIntegral.integral_mono_on (by linarith) hf.intervalIntegrable
  · exact (hf.comp (monotone_id.add_const (s' - s))).intervalIntegrable
  · intro r _; exact hf (by linarith)

/-- Extension of a weighting to `ℝ`: `0` below `0`, `1` above `1`. -/
noncomputable def ext01 (h : ℝ → ℝ) : ℝ → ℝ := fun r => if r < 0 then 0 else if r ≤ 1 then h r else 1

lemma ext01_mono {h : ℝ → ℝ} (hw : IsWeighting h) : Monotone (ext01 h) := by
  intro r r' hrr
  unfold ext01
  have hmaps := hw.2.2.2
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  all_goals first
    | exact le_rfl
    | linarith
    | exact (hmaps ⟨by linarith, by assumption⟩).1
    | exact (hmaps ⟨by linarith, by assumption⟩).2
    | exact hw.1 ⟨by linarith, by assumption⟩ ⟨by linarith, by assumption⟩ hrr
    | norm_num

lemma ext01_eq {h : ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) : ext01 h r = h r := by
  unfold ext01; rw [if_neg (not_lt.2 hr.1), if_pos hr.2]

/-! ### Moving mass `η` from the bottom value to the top value -/

/-- `X` with mass `η` moved from `x_1` to `x_n` (levels `S_i ↦ S_i + η`, `i ≥ 2`). -/
noncomputable def shiftMass (X : Lottery) (η : ℝ) (hη : 0 ≤ η) (hη' : η < X.p X.bot) : Lottery where
  supp := X.supp
  p := fun x => X.p x - (if x = X.bot then η else 0) + (if x = X.top then η else 0)
  pos := by
    intro x hx
    have hp := X.pos x hx
    split_ifs with h1 h2 h2
    · rw [h1]; linarith
    · rw [h1]; linarith
    · linarith
    · linarith
  total := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos X.bot_mem, if_pos X.top_mem, X.total]
    ring

lemma shiftMass_S (X : Lottery) (η : ℝ) (hη : 0 ≤ η) (hη' : η < X.p X.bot) {x : ℝ}
    (hx : X.bot < x) (hxs : x ∈ X.supp) : (shiftMass X η hη hη').S x = X.S x + η := by
  unfold Lottery.S
  show ∑ y ∈ X.supp.filter (fun y => x ≤ y),
      (X.p y - (if y = X.bot then η else 0) + (if y = X.top then η else 0)) = _
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  rw [if_neg (fun h => absurd (Finset.mem_filter.1 h).2 (not_le.2 hx)),
    if_pos (Finset.mem_filter.2 ⟨X.top_mem, X.le_top hxs⟩)]
  ring

lemma shiftMass_mean (X : Lottery) (η : ℝ) (hη : 0 ≤ η) (hη' : η < X.p X.bot) :
    (shiftMass X η hη hη').mean = X.mean + η * (X.top - X.bot) := by
  unfold Lottery.mean
  show ∑ y ∈ X.supp,
      (X.p y - (if y = X.bot then η else 0) + (if y = X.top then η else 0)) * y = _
  simp only [add_mul, sub_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos X.bot_mem, if_pos X.top_mem]
  ring

lemma V_affine (u h₁ h₂ : ℝ → ℝ) (X : Lottery) (δ : ℝ) :
    V u (fun s => (1 - δ) * h₁ s + δ * h₂ s) X = (1 - δ) * V u h₁ X + δ * V u h₂ X := by
  have := gap_affine u h₁ h₂ X δ
  unfold gap at this
  linarith

/-! ### The smoothing theorem -/

/-- **Theorem 2.11 (smoothing), general form.**  `u` bi-Lipschitz on `I`; `h` a weighting that is
constant on `[τ, 1)` for some `τ ∈ [0,1)`.  If `(u,h)` is `k`-WRA and not WRA, there is a
continuous, strictly increasing weighting `h'` such that `(u,h')` is `k`-WRA and not WRA.
(Right-continuity and finiteness of the discontinuities of `h` are not needed.) -/
theorem smoothing_general (a b m M : ℝ) (u : ℝ → ℝ) (hB : BiLip a b m M u)
    (h : ℝ → ℝ) (hw : IsWeighting h) (τ : ℝ) (hτ : τ ∈ Set.Ico (0:ℝ) 1)
    (hconst : ∀ s ∈ Set.Ico τ 1, h s = h τ) (k : ℕ) (hk : kWRA k a b u h)
    (hnot : ¬ WRA a b u h) :
    ∃ h' : ℝ → ℝ, ContinuousOn h' (Set.Icc 0 1) ∧ StrictMonoOn h' (Set.Icc 0 1) ∧
      IsWeighting h' ∧ kWRA k a b u h' ∧ ¬ WRA a b u h' := by
  classical
  -- the violating lottery
  unfold WRA at hnot
  push Not at hnot
  obtain ⟨X₀, hX₀, hgap₀⟩ := hnot
  set Δ := gap u h X₀ with hΔ
  set D := X₀.top - X₀.bot with hD
  have hD0 : 0 ≤ D := by have := X₀.bot_le X₀.top_mem; linarith
  set S₂ := X₀.Sgt X₀.bot with hS₂
  have hpb : X₀.p X₀.bot = 1 - S₂ := by
    have := X₀.S_sub_Sgt X₀.bot_mem
    rw [X₀.S_eq_one_of_le (fun x hx => X₀.bot_le hx)] at this
    linarith
  have hpb0 : 0 < X₀.p X₀.bot := X₀.pos _ X₀.bot_mem
  -- constants
  have hm := hB.1
  have hM : 0 < M := lt_of_lt_of_le hB.1 hB.2.1
  set lam := m / M with hlam
  have hl0 : 0 < lam := div_pos hm hM
  set c₀ := h τ with hc₀
  have hc₀mem : c₀ ∈ Set.Icc (0:ℝ) 1 := hw.2.2.2 ⟨hτ.1, hτ.2.le⟩
  set γ := 1 - c₀ with hγ
  have hγ0 : 0 ≤ γ := by linarith [hc₀mem.2]
  set η₁ := if γ = 0 then (1 - τ) / 2 else min (lam * γ) ((1 - τ) / 2) with hη₁
  have hτ1 : 0 < 1 - τ := by linarith [hτ.2]
  have hη₁pos : 0 < η₁ := by
    simp only [hη₁]; split_ifs with hg
    · linarith
    · exact lt_min (mul_pos hl0 (lt_of_le_of_ne hγ0 (Ne.symm hg))) (by linarith)
  have hη₁le : η₁ ≤ (1 - τ) / 2 := by
    simp only [hη₁]; split_ifs
    · exact le_rfl
    · exact min_le_right _ _
  set θ := 1 - η₁ with hθ
  have hθτ : τ < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hθ0 : 0 ≤ θ := by linarith [hτ.1]
  set L := γ / η₁ with hL
  have hL0 : 0 ≤ L := div_nonneg hγ0 hη₁pos.le
  have hLη : L * η₁ = γ := by rw [hL]; field_simp
  have hhθ : h θ = c₀ := hconst θ ⟨hθτ.le, hθ1⟩
  -- parameters η, δ
  set ε := Δ / (4 * M * (D + 1)) with hε
  have hε0 : 0 < ε := div_pos hgap₀ (by positivity)
  set η := min (θ - τ) (min ((1 - S₂) / 2) ε) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (lt_min (by linarith) hε0)
  have hηθ : η ≤ θ - τ := min_le_left _ _
  have hηS : η ≤ (1 - S₂) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hηε : η ≤ ε := le_trans (min_le_right _ _) (min_le_right _ _)
  set δ := min (1 / 2) ε with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) hε0
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδε : δ ≤ ε := min_le_right _ _
  -- the weightings
  set R : ℝ → ℝ := fun s => 1 - L * (1 - s) with hR
  set A : ℝ → ℝ := avg (ext01 h) η with hA
  set hη : ℝ → ℝ := fun s => A (min s θ) + (R (max s θ) - c₀) with hηfun
  set ht : ℝ → ℝ := fun s => if s ≤ θ then h s else 1 - L * (1 - s) with hht
  set h' : ℝ → ℝ := fun s => (1 - δ) * hη s + δ * hc lam s with hh'
  have hEmono := ext01_mono hw
  have hRθ : R θ = c₀ := by simp only [hR, hθ]; rw [show 1 - (1 - η₁) = η₁ by ring, hLη, hγ]; ring
  have hR1 : R 1 = 1 := by simp only [hR]; ring
  have hRmono : Monotone R := fun x y hxy => by simp only [hR]; nlinarith
  have hAθ : A θ = c₀ := by
    apply le_antisymm
    · calc A θ ≤ ext01 h θ := avg_le _ hEmono hη0 θ
        _ = c₀ := by rw [ext01_eq ⟨hθ0, hθ1.le⟩, hhθ]
    · calc c₀ = ext01 h (θ - η) := by
            rw [ext01_eq ⟨by linarith [hτ.1], by linarith⟩, hconst _ ⟨by linarith, by linarith⟩]
        _ ≤ A θ := le_avg _ hEmono hη0 θ
  have hηlow : ∀ s, s ≤ θ → hη s = A s := by
    intro s hs; simp only [hηfun]; rw [min_eq_left hs, max_eq_right hs, hRθ]; ring
  have hηhigh : ∀ s, θ ≤ s → hη s = R s := by
    intro s hs; simp only [hηfun]; rw [min_eq_right hs, max_eq_left hs, hAθ]; ring
  have hηcont : Continuous hη := by
    have hAc : Continuous A := avg_continuous _ hEmono η
    have hRc : Continuous R := by simp only [hR]; fun_prop
    exact (hAc.comp (continuous_id.min continuous_const)).add
      ((hRc.comp (continuous_id.max continuous_const)).sub continuous_const)
  have hηmono : Monotone hη := by
    intro x y hxy
    simp only [hηfun]
    have h1 := avg_mono _ hEmono hη0 (min_le_min_right θ hxy)
    have h2 := hRmono (max_le_max_right θ hxy)
    linarith
  have hη0' : hη 0 = 0 := by
    rw [hηlow 0 hθ0]
    apply le_antisymm
    · calc A 0 ≤ ext01 h 0 := avg_le _ hEmono hη0 0
        _ = 0 := by rw [ext01_eq ⟨le_rfl, zero_le_one⟩, hw.2.1]
    · calc (0:ℝ) = ext01 h (0 - η) := by simp only [ext01]; rw [if_pos (by linarith)]
        _ ≤ A 0 := le_avg _ hEmono hη0 0
  have hη1' : hη 1 = 1 := by rw [hηhigh 1 hθ1.le, hR1]
  -- h_η ≤ h̃ on [0,1]
  have hηle : ∀ s ∈ Set.Icc (0:ℝ) 1, hη s ≤ ht s := by
    intro s hs
    by_cases hsθ : s ≤ θ
    · rw [hηlow s hsθ]; simp only [hht]; rw [if_pos hsθ]
      calc A s ≤ ext01 h s := avg_le _ hEmono hη0 s
        _ = h s := ext01_eq hs
    · push Not at hsθ
      rw [hηhigh s hsθ.le]; simp only [hht]; rw [if_neg (not_le.2 hsθ)]
  -- shift property
  have hshift : ∀ s ∈ Set.Icc (0:ℝ) (1 - η), h s ≤ hη (s + η) := by
    intro s hs
    by_cases hsη : s + η ≤ θ
    · rw [hηlow _ hsη]
      calc h s = ext01 h (s + η - η) := by rw [add_sub_cancel_right, ext01_eq ⟨hs.1, by linarith [hs.2]⟩]
        _ ≤ A (s + η) := le_avg _ hEmono hη0 _
    · push Not at hsη
      rw [hηhigh _ hsη.le]
      have : h s ≤ c₀ := by
        by_cases hsθ : s ≤ θ
        · rw [← hhθ]; exact hw.1 ⟨hs.1, by linarith [hs.2]⟩ ⟨hθ0, hθ1.le⟩ hsθ
        · push Not at hsθ
          rw [hconst s ⟨by linarith, by linarith [hs.2]⟩]
      linarith [hRmono hsη.le, hRθ]
  -- k-WRA of h̃
  have hktilde : kWRA k a b u ht := by
    by_cases hg : γ = 0
    · have hL0' : L = 0 := by rw [hL, hg, zero_div]
      have hc1 : c₀ = 1 := by linarith
      intro X hX hcard
      have := hk X hX hcard
      have hV : V u ht X = V u h X := by
        apply V_congr_levels
        have key : ∀ s ∈ Set.Icc (0:ℝ) 1, ht s = h s := by
          intro s hs
          simp only [hht]
          split_ifs with h1
          · rfl
          · push Not at h1
            rw [hL0']
            rcases eq_or_lt_of_le hs.2 with h2 | h2
            · rw [h2, hw.2.2.1]; ring
            · rw [hconst s ⟨by linarith, h2⟩, hc1]; ring
        intro y _
        exact ⟨key _ (X.S_mem y), key _ (X.Sgt_mem y)⟩
      unfold gap at this ⊢
      rw [hV]; exact this
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hg)
      have hη₁' : η₁ ≤ lam * γ := by simp only [hη₁, if_neg hg]; exact min_le_left _ _
      apply ramp_kWRA a b m M u h hB hw k hk θ L hθ0 hθ1 hL0
      rw [hL, div_mul_eq_mul_div, le_div_iff₀ hη₁pos]
      calc M * η₁ ≤ M * (lam * γ) := mul_le_mul_of_nonneg_left hη₁' hM.le
        _ = γ * m := by rw [hlam]; field_simp
  -- basic facts on h_c
  have hl1 : lam ≤ 1 := (div_le_one hM).2 hB.2.1
  have hcmono : StrictMono (hc lam) := by
    intro x y hxy
    unfold hc
    apply max_lt
    · exact lt_max_of_lt_left (by nlinarith)
    · apply lt_max_of_lt_right
      have : (1 - y) / lam < (1 - x) / lam := div_lt_div_of_pos_right (by linarith) hl0
      linarith
  have hccont : Continuous (hc lam) := by unfold hc; fun_prop
  have hc0 : hc lam 0 = 0 := by
    rw [hc_eq_low hl0 hl1 (by positivity)]; ring
  have hc1 : hc lam 1 = 1 := by
    rw [hc_eq_high hl0 hl1 (by rw [div_le_one (by linarith)]; linarith)]; ring
  have hcnn : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ hc lam s := fun s hs =>
    le_trans (mul_nonneg hl0.le hs.1) (le_max_left _ _)
  -- h'
  have hh'0 : h' 0 = 0 := by simp only [hh']; rw [hη0', hc0]; ring
  have hh'1 : h' 1 = 1 := by simp only [hh']; rw [hη1', hc1]; ring
  have hh'strict : StrictMono h' := by
    intro x y hxy
    simp only [hh']
    have h1 := mul_le_mul_of_nonneg_left (hηmono hxy.le) (by linarith : (0:ℝ) ≤ 1 - δ)
    have h2 := mul_lt_mul_of_pos_left (hcmono hxy) hδ0
    linarith
  have hh'w : IsWeighting h' := by
    refine ⟨hh'strict.monotone.monotoneOn _, hh'0, hh'1, ?_⟩
    intro s hs
    exact ⟨hh'0 ▸ hh'strict.monotone hs.1, hh'1 ▸ hh'strict.monotone hs.2⟩
  refine ⟨h', ?_, hh'strict.strictMonoOn _, hh'w, ?_, ?_⟩
  · exact ((continuous_const.mul hηcont).add (continuous_const.mul hccont)).continuousOn
  · -- k-WRA of h'
    intro X hX hcard
    have hht0 : ht 0 = 0 := by simp only [hht]; rw [if_pos hθ0, hw.2.1]
    have hht1 : ht 1 = 1 := by simp only [hht]; rw [if_neg (not_le.2 hθ1)]; ring
    have h1 : gap u hη X ≤ 0 := by
      have hV := V_mono_h a b u hη ht X hX hB.mono hη0' hη1' hht0 hht1 hηle
      have := hktilde X hX hcard
      unfold gap at this ⊢; linarith
    have h2 : gap u (hc lam) X ≤ 0 := hc_WRA a b m M u hB X hX
    have := gap_affine u hη (hc lam) X δ
    rw [show (fun s => (1 - δ) * hη s + δ * hc lam s) = h' from rfl] at this
    rw [this]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) h1)
      (mul_nonpos_of_nonneg_of_nonpos hδ0.le h2)
  · -- not WRA
    intro hW
    have hηp : η < X₀.p X₀.bot := by rw [hpb]; linarith [X₀.Sgt_le_one X₀.bot]
    set Xη := shiftMass X₀ η hη0.le hηp with hXη
    have hXηI : Xη.InI a b := hX₀
    have hg := hW Xη hXηI
    -- V_{hη}(Xη) ≥ V_h(X₀)
    have hbot : Xη.bot = X₀.bot := rfl
    have hV1 : V u h X₀ ≤ V u hη Xη := by
      rw [V_layer u h X₀ hw.2.1 hw.2.2.1, V_layer u hη Xη hη0' hη1']
      show u X₀.bot + _ ≤ u X₀.bot + ∑ x ∈ X₀.supp.filter (fun x => X₀.bot < x),
        hη (Xη.S x) * (u x - u (X₀.prev x))
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro x hx
      have hx' := Finset.mem_filter.1 hx
      rw [shiftMass_S X₀ η hη0.le hηp hx'.2 hx'.1]
      have hpm := X₀.prev_mem_of_bot_lt hx'.2
      have hinc : 0 ≤ u x - u (X₀.prev x) :=
        sub_nonneg.2 (hB.mono (hX₀ _ hpm) (hX₀ _ hx'.1) (X₀.prev_le x))
      have hSx : X₀.S x ≤ S₂ := X₀.S_le_Sgt_of_lt hx'.2
      apply mul_le_mul_of_nonneg_right _ hinc
      exact hshift _ ⟨X₀.S_nonneg x, by linarith⟩
    have hV2 : u X₀.bot ≤ V u (hc lam) Xη := by
      rw [V_layer u (hc lam) Xη hc0 hc1]
      apply le_add_of_nonneg_right
      apply Finset.sum_nonneg
      intro x hx
      have hx' := Finset.mem_filter.1 hx
      have hpm := Xη.prev_mem_of_bot_lt hx'.2
      exact mul_nonneg (hcnn _ (Xη.S_mem x))
        (sub_nonneg.2 (hB.mono (hXηI _ hpm) (hXηI _ hx'.1) (Xη.prev_le x)))
    have hV3 : V u h X₀ ≤ u X₀.top := by
      rw [V_layer u h X₀ hw.2.1 hw.2.2.1]
      have := X₀.sum_increments u
      have hle : ∑ x ∈ X₀.supp.filter (fun x => X₀.bot < x), h (X₀.S x) * (u x - u (X₀.prev x)) ≤
          ∑ x ∈ X₀.supp.filter (fun x => X₀.bot < x), (u x - u (X₀.prev x)) := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' := Finset.mem_filter.1 hx
        have hpm := X₀.prev_mem_of_bot_lt hx'.2
        have hinc : 0 ≤ u x - u (X₀.prev x) :=
          sub_nonneg.2 (hB.mono (hX₀ _ hpm) (hX₀ _ hx'.1) (X₀.prev_le x))
        have := (hw.2.2.2 (X₀.S_mem x)).2
        exact mul_le_of_le_one_left hinc this
      linarith
    have hmeanη : Xη.mean = X₀.mean + η * D := shiftMass_mean X₀ η hη0.le hηp
    have hu1 := (hB.le_of_le (Xη.mean_mem hXηI) (X₀.mean_mem hX₀)
      (by rw [hmeanη]; linarith [mul_nonneg hη0.le hD0])).2
    have hu2 := (hB.le_of_le (hX₀ _ X₀.top_mem) (hX₀ _ X₀.bot_mem) (X₀.bot_le X₀.top_mem)).2
    have hVh' := V_affine u hη (hc lam) Xη δ
    rw [show (fun s => (1 - δ) * hη s + δ * hc lam s) = h' from rfl] at hVh'
    unfold gap at hg hΔ
    rw [hVh', hmeanη] at hg
    rw [hmeanη] at hu1
    -- final estimate
    have hMD : M * D * (δ + η) ≤ M * D * (2 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM.le hD0)
    have hεD : M * D * (2 * ε) < Δ := by
      rw [hε]
      have : M * D * (2 * (Δ / (4 * M * (D + 1)))) = Δ * (D / (2 * (D + 1))) := by
        field_simp; ring
      rw [this]
      have : D / (2 * (D + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      exact mul_lt_of_lt_one_right hgap₀ this
    have k1 : (1 - δ) * V u h X₀ ≤ (1 - δ) * V u hη Xη :=
      mul_le_mul_of_nonneg_left hV1 (by linarith)
    have k2 : δ * u X₀.bot ≤ δ * V u (hc lam) Xη := mul_le_mul_of_nonneg_left hV2 hδ0.le
    have k3 : δ * (V u h X₀ - u X₀.bot) ≤ δ * (M * D) :=
      mul_le_mul_of_nonneg_left (by rw [hD]; linarith) hδ0.le
    linarith

end LPB1

namespace LPB1

/-- **Theorem 2.11 (smoothing)** (CREDIT Part B, pB:smooth; H8-note Thm thm:S), with the CREDIT
hypotheses: `u` bi-Lipschitz on `I`; `h` a weighting, right-continuous, with finitely many
discontinuities, and constant on `[τ, 1)` for some `τ < 1`.  If `(u,h)` is `k`-WRA and not WRA,
there is a continuous strictly increasing weighting `h'` with `(u,h')` `k`-WRA and not WRA.
(Right-continuity and the finiteness of the discontinuity set are not used by the proof.) -/
theorem smoothing (a b : ℝ) (u : ℝ → ℝ) (hB : ∃ m M, BiLip a b m M u)
    (h : ℝ → ℝ) (hw : IsWeighting h)
    (_hrc : ∀ s ∈ Set.Ico (0:ℝ) 1, ContinuousWithinAt h (Set.Ici s) s)
    (_hfin : {s ∈ Set.Icc (0:ℝ) 1 | ¬ ContinuousWithinAt h (Set.Icc 0 1) s}.Finite)
    (τ : ℝ) (hτ : τ < 1) (hconst : ∀ s ∈ Set.Ico τ 1, ∀ s' ∈ Set.Ico τ 1, h s = h s')
    (k : ℕ) (hk : kWRA k a b u h) (hnot : ¬ WRA a b u h) :
    ∃ h' : ℝ → ℝ, ContinuousOn h' (Set.Icc 0 1) ∧ StrictMonoOn h' (Set.Icc 0 1) ∧
      IsWeighting h' ∧ kWRA k a b u h' ∧ ¬ WRA a b u h' := by
  obtain ⟨m, M, hB⟩ := hB
  have hτ' : max τ 0 ∈ Set.Ico (0:ℝ) 1 := ⟨le_max_right _ _, max_lt hτ zero_lt_one⟩
  refine smoothing_general a b m M u hB h hw (max τ 0) hτ' ?_ k hk hnot
  intro s hs
  exact hconst s ⟨le_trans (le_max_left _ _) hs.1, hs.2⟩ (max τ 0)
    ⟨le_max_left _ _, hτ'.2⟩

end LPB1
