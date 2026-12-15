namespace LPB1

/-- `χ_s(p) = p/(p + s(1-p))`. -/
noncomputable def chi (s p : ℝ) : ℝ := p / (p + s * (1 - p))

namespace PLdata
variable {u : ℝ → ℝ} {n : ℕ} {c σ : ℕ → ℝ}

/-- Slope bounds on a range of pieces `k, ..., l-1`. -/
lemma slope_range (P : PLdata u n c σ) (k : ℕ) (lo hi : ℝ) :
    ∀ l, k ≤ l → l ≤ n → (∀ j, k ≤ j → j < l → lo ≤ σ j ∧ σ j ≤ hi) →
      ∀ s t, c k ≤ s → s ≤ t → t ≤ c l →
        lo * (t - s) ≤ u t - u s ∧ u t - u s ≤ hi * (t - s) := by
  intro l hkl
  induction l, hkl using Nat.le_induction with
  | base =>
    intro _ _ s t hs hst ht
    have : s = t := le_antisymm hst (le_trans ht hs)
    subst this; simp
  | succ l hkl ih =>
    intro hl hb s t hs hst ht
    have hlo := hb l hkl (by omega)
    have cl : c l ≤ c (l+1) := (P.inc l (by omega)).le
    by_cases h1 : t ≤ c l
    · exact ih (by omega) (fun j a b => hb j a (by omega)) s t hs hst h1
    · push Not at h1
      by_cases h2 : c l ≤ s
      · have e1 := P.aff l (by omega) t ⟨h1.le, ht⟩
        have e2 := P.aff l (by omega) s ⟨h2, le_trans hst ht⟩
        rw [e1, e2]
        constructor <;> nlinarith [sub_nonneg.2 hst]
      · push Not at h2
        have A := ih (by omega) (fun j a b => hb j a (by omega)) s (c l) hs h2.le le_rfl
        have e1 := P.aff l (by omega) t ⟨h1.le, ht⟩
        have e2 : u t - u (c l) = σ l * (t - c l) := by rw [e1]; ring
        constructor <;> nlinarith [hlo.1, hlo.2, A.1, A.2]

end PLdata

lemma key_alg {a b' p D s lo hi : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 < D) (hlo : 0 < lo)
    (ha : lo * (p * D) ≤ a) (hb : b' ≤ hi * ((1 - p) * D)) (hs : hi ≤ s * lo) (hs0 : 0 < s) :
    p * b' ≤ s * (1 - p) * a := by
  have h1p : 0 < 1 - p := by linarith
  calc p * b' ≤ p * (hi * ((1 - p) * D)) := mul_le_mul_of_nonneg_left hb hp0.le
  _ ≤ p * ((s * lo) * ((1 - p) * D)) := by
      apply mul_le_mul_of_nonneg_left _ hp0.le
      exact mul_le_mul_of_nonneg_right hs (by positivity)
  _ = s * (1 - p) * (lo * (p * D)) := by ring
  _ ≤ s * (1 - p) * a := mul_le_mul_of_nonneg_left ha (by positivity)

lemma chi_le_Rr {u : ℝ → ℝ} {y x p s : ℝ} (hux : u y < u x) (hs : 0 < s) (p0 : 0 < p) (p1 : p < 1)
    (key : p * (u x - u (y + p * (x - y))) ≤ s * (1 - p) * (u (y + p * (x - y)) - u y)) :
    chi s p ≤ Rr u y x p := by
  have hd : 0 < p + s * (1 - p) := by nlinarith
  unfold chi Rr
  rw [div_le_div_iff₀ hd (sub_pos.2 hux)]
  nlinarith

/-- Exact value at a window around a kink. -/
lemma Rr_window {u : ℝ → ℝ} {c1 σa σb ε p : ℝ} (hε : 0 < ε) (p0 : 0 < p) (p1 : p < 1)
    (ha : u (c1 - ε * p) = u c1 - σa * (ε * p)) (hb : u (c1 + ε * (1 - p)) = u c1 + σb * (ε * (1 - p)))
    (hσa : 0 < σa) (hσb : 0 < σb) :
    Rr u (c1 - ε * p) (c1 + ε * (1 - p)) p = chi (σb / σa) p := by
  unfold Rr chi
  have e : c1 - ε * p + p * (c1 + ε * (1 - p) - (c1 - ε * p)) = c1 := by ring
  rw [e, ha, hb]
  have h1p : 0 < 1 - p := by linarith
  have hq : 0 < p + σb / σa * (1 - p) := by have := div_pos hσb hσa; nlinarith
  have e1 : u c1 - (u c1 - σa * (ε * p)) = σa * (ε * p) := by ring
  have e2 : u c1 + σb * (ε * (1 - p)) - (u c1 - σa * (ε * p)) = ε * (σa * p + σb * (1 - p)) := by ring
  have hd : 0 < ε * (σa * p + σb * (1 - p)) := by
    have : 0 < σa * p + σb * (1 - p) := by nlinarith [mul_pos hσa p0, mul_pos hσb h1p]
    positivity
  rw [e1, e2, div_eq_div_iff hd.ne' hq.ne']
  field_simp

lemma chi_convex {s : ℝ} (hs : 1 ≤ s) : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (chi s) := by
  have hpos : ∀ p ∈ Set.Icc (0:ℝ) 1, 0 < s - (s - 1) * p := fun p hp => by nlinarith [hp.1, hp.2]
  have e : ∀ p ∈ Set.Icc (0:ℝ) 1, p + s * (1 - p) = s - (s - 1) * p := fun p _ => by ring
  refine ⟨convex_Icc 0 1, fun p hp q hq a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  set r := a * p + (1 - a) * q with hr
  have hrm : r ∈ Set.Icc (0:ℝ) 1 := (convex_Icc (0:ℝ) 1) hp hq ha hb (by ring)
  have dp := hpos p hp
  have dq := hpos q hq
  have dr := hpos r hrm
  have dr' : s - (s - 1) * r = a * (s - (s - 1) * p) + (1 - a) * (s - (s - 1) * q) := by rw [hr]; ring
  unfold chi
  rw [e p hp, e q hq, e r hrm, dr']
  have hDr : 0 < a * (s - (s - 1) * p) + (1 - a) * (s - (s - 1) * q) := by rw [← dr']; exact dr
  rw [mul_div_assoc', mul_div_assoc' (1 - a), div_add_div _ _ dp.ne' dq.ne',
    div_le_div_iff₀ hDr (mul_pos dp dq)]
  have h0 : 0 ≤ a * (1 - a) * s * ((s - 1) * (p - q) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha hb) (by linarith)) (mul_nonneg (by linarith) (sq_nonneg _))
  rw [hr]
  nlinarith [h0]

namespace PLdata
variable {u : ℝ → ℝ} {n : ℕ} {c σ : ℕ → ℝ}

lemma strictMonoOn (P : PLdata u n c σ) : StrictMonoOn u (Set.Icc (c 0) (c n)) := by
  have main : ∀ l, l ≤ n → ∀ s t, c 0 ≤ s → s < t → t ≤ c l → u s < u t := by
    intro l
    induction l with
    | zero => intro _ s t hs hst ht; exact absurd (lt_of_le_of_lt hs hst) (not_lt.2 ht)
    | succ l ih =>
      intro hl s t hs hst ht
      have cl : c l ≤ c (l+1) := (P.inc l (by omega)).le
      have hσ := P.slope_pos l (by omega)
      by_cases h1 : t ≤ c l
      · exact ih (by omega) s t hs hst h1
      · push Not at h1
        by_cases h2 : c l ≤ s
        · have e1 := P.aff l (by omega) t ⟨h1.le, ht⟩
          have e2 := P.aff l (by omega) s ⟨h2, le_trans hst.le ht⟩
          rw [e1, e2]; nlinarith
        · push Not at h2
          have A := ih (by omega) s (c l) hs h2 le_rfl
          have e1 := P.aff l (by omega) t ⟨h1.le, ht⟩
          have : 0 ≤ σ l * (t - c l) := mul_nonneg hσ.le (by linarith)
          nlinarith
  intro s hs t ht hst
  exact main n le_rfl s t hs.1 hst ht.2

/-- A window around the interior knot `c j` realises `χ_{σ_j/σ_{j-1}}`. -/
lemma window (P : PLdata u n c σ) {j : ℕ} (hj0 : 0 < j) (hjn : j < n) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    ∃ y ∈ Set.Icc (c 0) (c n), ∃ x ∈ Set.Icc (c 0) (c n), y < x ∧
      Rr u y x p = chi (σ j / σ (j-1)) p := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have l1 := P.inc i (by omega)
  have l2 := P.inc (i+1) hjn
  set ε := min (c (i+1) - c i) (c (i+1+1) - c (i+1)) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ c (i+1) - c i := min_le_left _ _
  have hε2 : ε ≤ c (i+1+1) - c (i+1) := min_le_right _ _
  have hp' : ε * p ≤ ε := mul_le_of_le_one_right hε0.le p1.le
  have hq' : ε * (1 - p) ≤ ε := mul_le_of_le_one_right hε0.le (by linarith)
  have m0 := P.mono_c 0 i (Nat.zero_le _) (by omega)
  have m2 := P.mono_c (i+1+1) n (by omega) le_rfl
  have ya : c (i+1) - ε * p ∈ Set.Icc (c i) (c (i+1)) := ⟨by nlinarith, by nlinarith [mul_pos hε0 p0]⟩
  have xb : c (i+1) + ε * (1 - p) ∈ Set.Icc (c (i+1)) (c (i+1+1)) :=
    ⟨by nlinarith [mul_pos hε0 (sub_pos.2 p1)], by nlinarith⟩
  have ea := P.aff i (by omega) _ ya
  have ea' := P.aff i (by omega) (c (i+1)) ⟨l1.le, le_rfl⟩
  have eb := P.aff (i+1) hjn _ xb
  refine ⟨c (i+1) - ε * p, ⟨le_trans m0 ya.1, le_trans ya.2 (P.mono_c (i+1) n (by omega) le_rfl)⟩,
    c (i+1) + ε * (1 - p), ⟨le_trans (P.mono_c 0 (i+1) (Nat.zero_le _) (by omega)) xb.1,
      le_trans xb.2 m2⟩, by nlinarith [mul_pos hε0 p0, mul_pos hε0 (sub_pos.2 p1)], ?_⟩
  refine Rr_window hε0 p0 p1 ?_ ?_ (P.slope_pos i (by omega)) (P.slope_pos (i+1) hjn)
  · rw [ea]; nlinarith
  · rw [eb]; ring

end PLdata

lemma phi_eq_chi {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} {s p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlow : ∀ y ∈ I, ∀ x ∈ I, y < x → chi s p ≤ Rr u y x p)
    (hex : ∃ y ∈ I, ∃ x ∈ I, y < x ∧ Rr u y x p = chi s p) (hu : StrictMonoOn u I) :
    phi I u p = chi s p := by
  apply le_antisymm
  · obtain ⟨y, hy, x, hx, hyx, e⟩ := hex
    rw [← e]; exact phi_le_Rr hI.1 hu hy hx hyx hp0 hp1
  · exact le_phi hI hp0 hp1 hlow

lemma phi_convex_of_chi {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} {s : ℝ} (hs : 1 ≤ s)
    (h : ∀ p, 0 < p → p < 1 → phi I u p = chi s p) : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (phi I u) := by
  refine (chi_convex hs).congr (fun p hp => ?_)
  symm
  rcases eq_or_lt_of_le hp.1 with e | p0
  · rw [← e]; simp [chi]
  rcases eq_or_lt_of_le hp.2 with e | p1
  · rw [e]; simp [chi]
  · exact h p p0 p1

lemma chi_one (p : ℝ) : chi 1 p = p := by unfold chi; simp

section pieces
variable {u : ℝ → ℝ} {c σ : ℕ → ℝ}

/-- Common closing step: from slope bounds to `χ_s(p) ≤ R`. -/
lemma chi_le_of_bounds {I : Set ℝ} (hu : StrictMonoOn u I) {y x p s lo hi : ℝ} (hy : y ∈ I) (hx : x ∈ I)
    (hyx : y < x) (p0 : 0 < p) (p1 : p < 1) (hlo : 0 < lo) (hs0 : 0 < s) (hs : hi ≤ s * lo)
    (ha : lo * (y + p * (x - y) - y) ≤ u (y + p * (x - y)) - u y)
    (hb : u x - u (y + p * (x - y)) ≤ hi * (x - (y + p * (x - y)))) : chi s p ≤ Rr u y x p := by
  have hD : 0 < x - y := sub_pos.2 hyx
  refine chi_le_Rr (hu hy hx hyx) hs0 p0 p1 ?_
  have e1 : y + p * (x - y) - y = p * (x - y) := by ring
  have e2 : x - (y + p * (x - y)) = (1 - p) * (x - y) := by ring
  rw [e1] at ha; rw [e2] at hb
  exact key_alg p0 p1 hD hlo ha hb hs hs0

end pieces

/-- Mean point lies between. -/
lemma mid_bounds {y x p : ℝ} (hyx : y < x) (p0 : 0 < p) (p1 : p < 1) :
    y ≤ y + p * (x - y) ∧ y + p * (x - y) ≤ x := ⟨by nlinarith, by nlinarith⟩


/-- **rdu:wpieces (a)** -/
theorem wpieces_a {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 2 c σ) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    (σ 1 ≤ σ 0 → phi (Set.Icc (c 0) (c 2)) u p = p) ∧
    (σ 0 < σ 1 → phi (Set.Icc (c 0) (c 2)) u p = chi (σ 1 / σ 0) p) := by
  have hI : IsInterval (Set.Icc (c 0) (c 2)) :=
    IsInterval.Icc (lt_of_lt_of_le (P.inc 0 (by omega)) (P.mono_c 1 2 (by omega) le_rfl))
  have hu := P.strictMonoOn
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · suffices hh : phi (Set.Icc (c 0) (c 2)) u p = chi 1 p by rwa [chi_one] at hh
    refine phi_eq_chi hI p0 p1 (fun y hy x hx hyx => ?_) ?_ hu
    · obtain ⟨hmy, hmx⟩ := mid_bounds hyx p0 p1
      set m := y + p * (x - y) with hm
      rcases le_total m (c 1) with h | h
      · have A := P.slope_range 0 (σ 0) (σ 0) 1 (by omega) (by omega) (fun j a b => by
          interval_cases j; exact ⟨le_rfl, le_rfl⟩) y m hy.1 hmy h
        have B := P.slope_range 0 0 (σ 0) 2 (by omega) (by omega) (fun j a b => by
          interval_cases j <;> constructor <;> linarith) m x (le_trans hy.1 hmy) hmx hx.2
        exact chi_le_of_bounds hu hy hx hyx p0 p1 s0 one_pos (by linarith) A.1 B.2
      · have A := P.slope_range 0 (σ 1) (σ 0) 2 (by omega) (by omega) (fun j a b => by
          interval_cases j <;> constructor <;> linarith) y m hy.1 hmy (le_trans hmx hx.2)
        have B := P.slope_range 1 (σ 1) (σ 1) 2 (by omega) (by omega) (fun j a b => by
          interval_cases j; exact ⟨le_rfl, le_rfl⟩) m x h hmx hx.2
        exact chi_le_of_bounds hu hy hx hyx p0 p1 s1 one_pos (by linarith) A.1 B.2
    · refine ⟨c 0, ⟨le_rfl, P.mono_c 0 2 (by omega) le_rfl⟩, c 1, ⟨P.mono_c 0 1 (by omega) (by omega),
        P.mono_c 1 2 (by omega) le_rfl⟩, c01, ?_⟩
      rw [chi_one]
      unfold Rr
      have m1 : c 0 + p * (c 1 - c 0) ∈ Set.Icc (c 0) (c 1) := ⟨by nlinarith, by nlinarith⟩
      rw [P.aff 0 (by omega) _ m1, P.aff 0 (by omega) (c 1) ⟨c01.le, le_rfl⟩]
      have : 0 < σ 0 * (c 1 - c 0) := mul_pos s0 (by linarith)
      field_simp
      ring
  · refine phi_eq_chi hI p0 p1 (fun y hy x hx hyx => ?_) (by simpa using P.window (j := 1) (by omega) (by omega) p0 p1) hu
    obtain ⟨hmy, hmx⟩ := mid_bounds hyx p0 p1
    have hs : 0 < σ 1 / σ 0 := div_pos s1 s0
    have A := P.slope_range 0 (σ 0) (σ 1) 2 (by omega) (by omega) (fun j a b => by
      interval_cases j <;> constructor <;> linarith) y (y + p * (x - y)) hy.1 hmy (le_trans hmx hx.2)
    have B := P.slope_range 0 (σ 0) (σ 1) 2 (by omega) (by omega) (fun j a b => by
      interval_cases j <;> constructor <;> linarith) (y + p * (x - y)) x (le_trans hy.1 hmy) hmx hx.2
    exact chi_le_of_bounds hu hy hx hyx p0 p1 s0 hs (by rw [div_mul_cancel₀ _ s0.ne']) A.1 B.2

/-- **rdu:wpieces (b)** -/
theorem wpieces_b {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    (σ 0 < σ 1 → σ 2 < σ 1 → phi (Set.Icc (c 0) (c 3)) u p = chi (σ 1 / σ 0) p) ∧
    (σ 1 < σ 0 → σ 1 < σ 2 → phi (Set.Icc (c 0) (c 3)) u p = chi (σ 2 / σ 1) p) := by
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) :=
    IsInterval.Icc (lt_of_lt_of_le c01 (P.mono_c 1 3 (by omega) le_rfl))
  have hu := P.strictMonoOn
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  have s2 := P.slope_pos 2 (by omega)
  refine ⟨fun l0 l2 => ?_, fun n0 n2 => ?_⟩
  · refine phi_eq_chi hI p0 p1 (fun y hy x hx hyx => ?_) (by simpa using P.window (j := 1) (by omega) (by omega) p0 p1) hu
    obtain ⟨hmy, hmx⟩ := mid_bounds hyx p0 p1
    set m := y + p * (x - y) with hm
    have hs : 0 < σ 1 / σ 0 := div_pos s1 s0
    have hge : 1 ≤ σ 1 / σ 0 := by rw [le_div_iff₀ s0]; linarith
    have hB : u x - u m ≤ σ 1 * (x - m) := (P.slope_range 0 0 (σ 1) 3 (by omega) (by omega) (fun j a b => by
      interval_cases j <;> constructor <;> linarith) m x (le_trans hy.1 hmy) hmx hx.2).2
    rcases le_total m (c 2) with h | h
    · have A := P.slope_range 0 (σ 0) (σ 1) 2 (by omega) (by omega) (fun j a b => by
        interval_cases j <;> constructor <;> linarith) y m hy.1 hmy h
      exact chi_le_of_bounds hu hy hx hyx p0 p1 s0 hs (by rw [div_mul_cancel₀ _ s0.ne']) A.1 hB
    · have B := P.slope_range 2 (σ 2) (σ 2) 3 (by omega) (by omega) (fun j a b => by
        interval_cases j; exact ⟨le_rfl, le_rfl⟩) m x h hmx hx.2
      have A := P.slope_range 0 (min (σ 0) (σ 2)) (σ 1) 3 (by omega) (by omega) (fun j a b => by
        interval_cases j
        · exact ⟨min_le_left _ _, by linarith⟩
        · exact ⟨le_trans (min_le_left _ _) l0.le, le_rfl⟩
        · exact ⟨min_le_right _ _, by linarith⟩) y m hy.1 hmy (le_trans hmx hx.2)
      have hmin : 0 < min (σ 0) (σ 2) := lt_min s0 s2
      refine chi_le_of_bounds (hi := σ 2) hu hy hx hyx p0 p1 hmin hs ?_ A.1 B.2
      rcases min_cases (σ 0) (σ 2) with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e, div_mul_cancel₀ _ s0.ne']; linarith
      · rw [e]; nlinarith
  · refine phi_eq_chi hI p0 p1 (fun y hy x hx hyx => ?_) (by simpa using P.window (j := 2) (by omega) (by omega) p0 p1) hu
    obtain ⟨hmy, hmx⟩ := mid_bounds hyx p0 p1
    set m := y + p * (x - y) with hm
    have hs : 0 < σ 2 / σ 1 := div_pos s2 s1
    have hge : 1 ≤ σ 2 / σ 1 := by rw [le_div_iff₀ s1]; linarith
    rcases le_total m (c 1) with h | h
    · have A := P.slope_range 0 (σ 0) (σ 0) 1 (by omega) (by omega) (fun j a b => by
        interval_cases j; exact ⟨le_rfl, le_rfl⟩) y m hy.1 hmy h
      have B := P.slope_range 0 0 (max (σ 0) (σ 2)) 3 (by omega) (by omega) (fun j a b => by
        interval_cases j
        · exact ⟨s0.le, le_max_left _ _⟩
        · exact ⟨s1.le, le_trans n0.le (le_max_left _ _)⟩
        · exact ⟨s2.le, le_max_right _ _⟩) m x (le_trans hy.1 hmy) hmx hx.2
      refine chi_le_of_bounds hu hy hx hyx p0 p1 s0 hs ?_ A.1 B.2
      rcases max_cases (σ 0) (σ 2) with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e]; nlinarith
      · rw [e, div_mul_eq_mul_div, le_div_iff₀ s1]; nlinarith
    · have B := P.slope_range 1 (σ 1) (σ 2) 3 (by omega) (by omega) (fun j a b => by
        interval_cases j <;> constructor <;> linarith) m x h hmx hx.2
      have A := P.slope_range 0 (σ 1) (max (σ 0) (σ 2)) 3 (by omega) (by omega) (fun j a b => by
        interval_cases j
        · exact ⟨n0.le, le_max_left _ _⟩
        · exact ⟨le_rfl, le_trans n0.le (le_max_left _ _)⟩
        · exact ⟨n2.le, le_max_right _ _⟩) y m hy.1 hmy (le_trans hmx hx.2)
      exact chi_le_of_bounds hu hy hx hyx p0 p1 s1 hs (by rw [div_mul_cancel₀ _ s1.ne']) A.1 B.2

/-- In all the cases of rdu:wpieces `φ_u` is convex on `[0,1]`. -/
theorem wpieces_convex_a {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 2 c σ) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (phi (Set.Icc (c 0) (c 2)) u) := by
  have hI : IsInterval (Set.Icc (c 0) (c 2)) :=
    IsInterval.Icc (lt_of_lt_of_le (P.inc 0 (by omega)) (P.mono_c 1 2 (by omega) le_rfl))
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  rcases le_or_gt (σ 1) (σ 0) with h | h
  · exact phi_convex_of_chi hI (s := 1) le_rfl (fun p p0 p1 => by
      rw [chi_one]; exact (wpieces_a P p0 p1).1 h)
  · exact phi_convex_of_chi hI (s := σ 1 / σ 0) (by rw [le_div_iff₀ s0]; linarith) (fun p p0 p1 =>
      (wpieces_a P p0 p1).2 h)

theorem wpieces_convex_b {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (h : (σ 0 < σ 1 ∧ σ 2 < σ 1) ∨ (σ 1 < σ 0 ∧ σ 1 < σ 2)) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (phi (Set.Icc (c 0) (c 3)) u) := by
  have c01 := P.inc 0 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) :=
    IsInterval.Icc (lt_of_lt_of_le c01 (P.mono_c 1 3 (by omega) le_rfl))
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  have s2 := P.slope_pos 2 (by omega)
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact phi_convex_of_chi hI (s := σ 1 / σ 0) (by rw [le_div_iff₀ s0]; linarith) (fun p p0 p1 =>
      (wpieces_b P p0 p1).1 a b)
  · exact phi_convex_of_chi hI (s := σ 2 / σ 1) (by rw [le_div_iff₀ s1]; linarith) (fun p p0 p1 =>
      (wpieces_b P p0 p1).2 a b)

end LPB1
