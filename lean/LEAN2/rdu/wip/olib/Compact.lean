import Mathlib
import Three
import Quant

open Finset
namespace LPB1

/-! ## Single steps -/

/-- `k_{t,c}(s) = c 1[t ≤ s < 1] + 1[s = 1]`. -/
noncomputable def stepk (t c : ℝ) : ℝ → ℝ := fun s => if s < t then 0 else if s < 1 then c else 1

lemma stepk_isWeighting {t c : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsWeighting (stepk t c) := by
  have hm : Monotone (stepk t c) := by
    intro a b hab
    unfold stepk
    split_ifs <;> linarith
  refine ⟨hm.monotoneOn _, ?_, ?_, fun s _ => ?_⟩
  · unfold stepk; rw [if_pos ht0]
  · unfold stepk; rw [if_neg (by linarith), if_neg (lt_irrefl _)]
  · unfold stepk
    constructor <;> split_ifs <;> linarith

lemma S_lt_one_of_bot_lt (X : Lottery) {w : ℝ} (hw : X.bot < w) : X.S w < 1 := by
  have h1 : X.S w ≤ X.Sgt X.bot := X.S_le_Sgt_of_lt hw
  have h2 := X.S_sub_Sgt X.bot_mem
  rw [X.S_eq_one_of_le (fun x hx => X.bot_le hx)] at h2
  linarith [X.pos _ X.bot_mem]

/-- Single steps below `φ_u` are weakly risk averse. -/
lemma wstepk {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {t c : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hc0 : 0 ≤ c) (hc : c ≤ phi I u t) : WRAon I u (stepk t c) := by
  intro X hX
  set τ : ℕ → ℝ := fun j => if j = 0 then t else 1 with hτ
  set γ : ℕ → ℝ := fun j => if j = 0 then c else 1 - c with hγ
  have hV : V u (stepk t c) X = c * u (X.quant t) + (1 - c) * u (X.quant 1) := by
    have hVc : V u (fun s => ∑ j ∈ Finset.range 2, if τ j ≤ s then γ j else 0) X
        = ∑ j ∈ Finset.range 2, γ j * u (X.quant (τ j)) := by
      refine V_step u _ X 2 τ γ (fun j hj => ?_) (fun s => rfl)
      simp only [hτ]
      split_ifs
      · exact ⟨ht0, ht1.le⟩
      · exact ⟨one_pos, le_rfl⟩
    have heq : ∀ s ∈ Set.Icc (0:ℝ) 1,
        stepk t c s = ∑ j ∈ Finset.range 2, if τ j ≤ s then γ j else 0 := by
      intro s hs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hτ, hγ, if_true,
        one_ne_zero, if_false]
      unfold stepk
      by_cases a : s < t
      · rw [if_pos a, if_neg (not_le.2 a), if_neg (by linarith), add_zero]
      by_cases b : s < 1
      · rw [if_neg a, if_pos b, if_pos (not_lt.1 a), if_neg (not_le.2 b), add_zero]
      · rw [if_neg a, if_neg b, if_pos (not_lt.1 a), if_pos (not_lt.1 b)]; ring
    have : V u (stepk t c) X
        = V u (fun s => ∑ j ∈ Finset.range 2, if τ j ≤ s then γ j else 0) X := by
      unfold V
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [heq _ (X.S_mem x), heq _ (X.Sgt_mem x)]
    rw [this, hVc]
    simp [Finset.sum_range_succ, hτ, hγ]
  have hq1 : X.quant 1 = X.bot := by
    have h := X.quant_spec (le_refl (1:ℝ))
    refine le_antisymm (not_lt.1 (fun hlt => ?_)) (X.bot_le h.1)
    exact absurd h.2 (not_le.2 (S_lt_one_of_bot_lt X hlt))
  set w := X.quant t with hw
  have hwm := X.quant_spec ht1.le
  rw [← hw] at hwm
  have hbw : X.bot ≤ w := X.bot_le hwm.1
  have hbot : X.bot ∈ I := hX _ X.bot_mem
  have hwI : w ∈ I := hX _ hwm.1
  have hmean : X.bot + X.S w * (w - X.bot) ≤ X.mean := by
    have h1 : ∑ x ∈ X.supp, X.p x * (if w ≤ x then w - X.bot else 0)
        ≤ ∑ x ∈ X.supp, X.p x * (x - X.bot) := by
      refine Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left ?_ (X.p_nonneg hx))
      split_ifs with h
      · linarith
      · exact sub_nonneg.2 (X.bot_le hx)
    have h2 : ∑ x ∈ X.supp, X.p x * (if w ≤ x then w - X.bot else 0) = X.S w * (w - X.bot) := by
      unfold Lottery.S
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      split_ifs <;> ring
    have h3 : ∑ x ∈ X.supp, X.p x * (x - X.bot) = X.mean - X.bot := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, X.total, one_mul]
      rfl
    linarith
  have hmeanI : X.mean ∈ I := by
    refine hI.1.out hbot (hX _ X.top_mem) ⟨?_, ?_⟩
    · calc X.bot = ∑ x ∈ X.supp, X.p x * X.bot := by rw [← Finset.sum_mul, X.total, one_mul]
      _ ≤ X.mean := Finset.sum_le_sum (fun x hx =>
          mul_le_mul_of_nonneg_left (X.bot_le hx) (X.p_nonneg hx))
    · calc X.mean ≤ ∑ x ∈ X.supp, X.p x * X.top := Finset.sum_le_sum (fun x hx =>
            mul_le_mul_of_nonneg_left (X.le_top hx) (X.p_nonneg hx))
      _ = X.top := by rw [← Finset.sum_mul, X.total, one_mul]
  unfold gap
  rw [hV, hq1]
  rcases eq_or_lt_of_le hbw with e | hlt
  · rw [← e]
    have hbm : X.bot ≤ X.mean := by
      have : 0 ≤ X.S w * (w - X.bot) := by rw [← e, sub_self, mul_zero]
      linarith
    have := hu.monotoneOn hbot hmeanI hbm
    nlinarith
  · have hS1 : X.S w < 1 := S_lt_one_of_bot_lt X hlt
    have hSt : t ≤ X.S w := hwm.2
    have hW := phi_isWeighting hI hu
    have h1 : c ≤ phi I u (X.S w) :=
      le_trans hc (hW.1 ⟨ht0.le, ht1.le⟩ (X.S_mem w) hSt)
    have h2 := le_trans h1 (phi_le_Rr hI.1 hu hbot hwI hlt (lt_of_lt_of_le ht0 hSt) hS1)
    unfold Rr at h2
    rw [le_div_iff₀ (sub_pos.2 (hu hbot hwI hlt))] at h2
    have hm' : X.bot + X.S w * (w - X.bot) ∈ I :=
      mid_mem hI.1 hbot hwI hbw (X.S_nonneg w) hS1.le
    have := hu.monotoneOn hm' hmeanI hmean
    nlinarith

/-! ## Convex utilities on a compact interval -/

/-- The normalised utility `ū(τ) = (u(a+(b-a)τ) - u a)/(u b - u a)`. -/
noncomputable def nu (u : ℝ → ℝ) (a b τ : ℝ) : ℝ := (u (a + (b - a) * τ) - u a) / (u b - u a)

section
variable {u : ℝ → ℝ} {a b : ℝ}

lemma nu_arg_mem (hab : a < b) {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    a + (b - a) * τ ∈ Set.Icc a b :=
  ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩

lemma nu_zero : nu u a b 0 = 0 := by simp [nu]

lemma nu_one (hab : a < b) (hu : StrictMonoOn u (Set.Icc a b)) : nu u a b 1 = 1 := by
  have := hu ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  unfold nu
  rw [mul_one, add_sub_cancel, div_self (by linarith)]

lemma nu_strictMono (hab : a < b) (hu : StrictMonoOn u (Set.Icc a b)) :
    StrictMonoOn (nu u a b) (Set.Icc 0 1) := by
  intro s hs t ht hst
  have hd := hu ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have := hu (nu_arg_mem hab hs) (nu_arg_mem hab ht) (by nlinarith)
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

lemma nu_nonneg (hab : a < b) (hu : StrictMonoOn u (Set.Icc a b)) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : 0 ≤ nu u a b τ := by
  have := (nu_strictMono hab hu).monotoneOn ⟨le_rfl, zero_le_one⟩ hτ hτ.1
  rwa [nu_zero] at this

lemma nu_le_one (hab : a < b) (hu : StrictMonoOn u (Set.Icc a b)) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : nu u a b τ ≤ 1 := by
  have := (nu_strictMono hab hu).monotoneOn hτ ⟨zero_le_one, le_rfl⟩ hτ.2
  rwa [nu_one hab hu] at this

lemma nu_cont (hab : a < b) (hu : ContinuousOn u (Set.Icc a b)) :
    ContinuousOn (nu u a b) (Set.Icc 0 1) := by
  refine ContinuousOn.div_const (ContinuousOn.sub ?_ continuousOn_const) _
  exact hu.comp (by fun_prop : Continuous fun τ : ℝ => a + (b - a) * τ).continuousOn
    (fun τ hτ => nu_arg_mem hab hτ)

lemma nu_midCvx (hab : a < b) (hu : StrictMonoOn u (Set.Icc a b))
    (hc : ConvexOn ℝ (Set.Icc a b) u) {z t : ℝ} (h1 : z + t ∈ Set.Icc (0:ℝ) 1)
    (h2 : z - t ∈ Set.Icc (0:ℝ) 1) : 2 * nu u a b z ≤ nu u a b (z+t) + nu u a b (z-t) := by
  have hd := hu ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have := hc.2 (nu_arg_mem hab h1) (nu_arg_mem hab h2) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show (1/2:ℝ) * (a + (b - a) * (z + t)) + 1/2 * (a + (b - a) * (z - t))
    = a + (b - a) * z by ring] at this
  unfold nu
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

end

/-- Values in `{a, w, b}`: `V` and `E` through the two levels. -/
lemma V_three (u H : ℝ → ℝ) (X : Lottery) (a w b : ℝ) (haw : a ≤ w) (hwb : w ≤ b)
    (hX : ∀ v ∈ X.supp, v = a ∨ v = w ∨ v = b) (h0 : H 0 = 0) (h1 : H 1 = 1) :
    V u H X = u a + H (X.S w) * (u w - u a) + H (X.S b) * (u b - u w) ∧
      X.mean = a + X.S w * (w - a) + X.S b * (b - w) := by
  have dec : ∀ f : ℝ → ℝ, ∀ x ∈ X.supp,
      f x = f a + (if w ≤ x then f w - f a else 0) + (if b ≤ x then f b - f w else 0) := by
    intro f x hx
    have e1 : (if w ≤ x then f w - f a else 0) = f (min x w) - f a := by
      split_ifs with h
      · rw [min_eq_right h]
      · have : x = a := by
          rcases hX x hx with e | e | e
          · exact e
          · exact absurd (e ▸ le_rfl) h
          · exact absurd (by rw [e]; exact hwb) h
        rw [min_eq_left (not_le.1 h).le, this]; simp
    have e2 : (if b ≤ x then f b - f w else 0) = f x - f (min x w) := by
      split_ifs with h
      · have : x = b := by
          rcases hX x hx with e | e | e
          · have : b ≤ a := e ▸ h
            have : x = b := by rw [e]; linarith
            exact this
          · have : b ≤ w := e ▸ h
            rw [e]; linarith
          · exact e
        rw [this, min_eq_right hwb]
      · rcases hX x hx with e | e | e
        · rw [e, min_eq_left haw, sub_self]
        · rw [e, min_self, sub_self]
        · exact absurd (e ▸ le_rfl) h
    rw [e1, e2]; ring
  constructor
  · have : V u H X = ∑ x ∈ X.supp, ((H (X.S x) - H (X.Sgt x)) * u a
        + (if w ≤ x then (H (X.S x) - H (X.Sgt x)) * (u w - u a) else 0)
        + (if b ≤ x then (H (X.S x) - H (X.Sgt x)) * (u b - u w) else 0)) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      conv_lhs => rw [dec u x hx]
      split_ifs <;> ring
    rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      X.sum_rank, X.tail_ge, X.tail_ge, h0, h1]
    ring
  · have : X.mean = ∑ x ∈ X.supp, (X.p x * a + (if w ≤ x then X.p x * (w - a) else 0)
        + (if b ≤ x then X.p x * (b - w) else 0)) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      conv_lhs => rw [show X.p x * x = X.p x * id x from rfl, dec id x hx]
      simp only [id_eq]
      split_ifs <;> ring
    rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, X.total, one_mul]
    rfl

/-- **rdu:wcompact (a)**. -/
theorem wcompact_a (a b : ℝ) (hab : a < b) (u H : ℝ → ℝ) (hu : IsUtility a b u)
    (hc : ConvexOn ℝ (Set.Icc a b) u) (hw : IsWeighting H) :
    WRA a b u H ↔ ∀ s2 s3 z : ℝ, 0 ≤ s3 → s3 ≤ s2 → s2 ≤ 1 → z ∈ Set.Icc (0:ℝ) 1 →
      (1 - nu u a b z) * H s3 + nu u a b z * H s2 ≤ nu u a b (s3 + (s2 - s3) * z) := by
  have hd : 0 < u b - u a := sub_pos.2 (hu.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
  have key : ∀ (S2 S3 w : ℝ) (z : ℝ), w = a + (b - a) * z →
      (u a + H S2 * (u w - u a) + H S3 * (u b - u w) ≤ u (a + S2 * (w - a) + S3 * (b - w)) ↔
        (1 - nu u a b z) * H S3 + nu u a b z * H S2 ≤ nu u a b (S3 + (S2 - S3) * z)) := by
    intro S2 S3 w z e
    have e1 : a + S2 * (w - a) + S3 * (b - w) = a + (b - a) * (S3 + (S2 - S3) * z) := by
      rw [e]; ring
    have e2 : (1 - nu u a b z) * H S3 + nu u a b z * H S2
        = (H S2 * (u w - u a) + H S3 * (u b - u w)) / (u b - u a) := by
      unfold nu
      rw [← e]
      field_simp
      ring
    rw [e1, e2]
    unfold nu
    rw [div_le_div_iff_of_pos_right hd]
    constructor <;> intro h <;> linarith
  constructor
  · intro h s2 s3 z h3 h32 h2 hz
    set w := a + (b - a) * z with hwz
    have hwm : w ∈ Set.Icc a b := nu_arg_mem hab hz
    have hv : IsVec 3 (v3 a w b) (v3 (1 - s2) (s2 - s3) s3) :=
      v3_isVec hwm.1 hwm.2 (by linarith) (by linarith) h3 (by ring)
    have := h (ofVec 3 _ _ hv) (v3_in hv ⟨le_rfl, hab.le⟩ hwm ⟨hab.le, le_rfl⟩)
    unfold gap at this
    rw [v3_V hv u H (by ring), v3_mean hv, sub_nonpos] at this
    refine (key s2 s3 w z hwz).1 ?_
    rw [show a + s2 * (w - a) + s3 * (b - w) = (1 - s2) * a + (s2 - s3) * w + s3 * b by ring]
    rw [show s2 - s3 + s3 = s2 by ring, hw.2.1, hw.2.2.1] at this
    linarith
  · intro h
    rw [wthree_a_compact a b hab.le u H hu.1 hc hw]
    intro w hwm X hX
    set z := (w - a) / (b - a) with hz
    have hba : 0 < b - a := sub_pos.2 hab
    have hwz : w = a + (b - a) * z := by rw [hz]; field_simp; ring
    have hzm : z ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hwm.1) hba.le, (div_le_one hba).2 (by linarith [hwm.2])⟩
    obtain ⟨hV, hm⟩ := V_three u H X a w b hwm.1 hwm.2 hX hw.2.1 hw.2.2.1
    unfold gap
    rw [hV, hm, sub_nonpos]
    exact (key _ _ w z hwz).2 (h _ _ z (X.S_nonneg b) (X.S_antitone hwm.2) (X.S_le_one w) hzm)

/-- `G` contains the interior knots: off `G`, `ū` is affine near every point of `(0,1)`. -/
def KnotsIn (u : ℝ → ℝ) (a b : ℝ) (G : Finset ℝ) : Prop :=
  (∀ g ∈ G, g ∈ Set.Ioo (0:ℝ) 1) ∧
  ∀ t ∈ Set.Ioo (0:ℝ) 1, t ∉ G → ∃ δ > 0, ∃ σ, ∀ s, |s - t| < δ → nu u a b s = nu u a b t + σ * (s - t)

/-- **rdu:wcompact (b)**. -/
theorem wcompact_b (a b : ℝ) (hab : a < b) (u H : ℝ → ℝ) (hu : IsUtility a b u)
    (hc : ConvexOn ℝ (Set.Icc a b) u) (hw : IsWeighting H) (G : Finset ℝ) (hG : KnotsIn u a b G) :
    WRA a b u H ↔ (∀ s ∈ Set.Icc (0:ℝ) 1, H s ≤ nu u a b s) ∧
      (∀ g ∈ G, ∀ s2 s3 : ℝ, 0 ≤ s3 → s3 < g → g < s2 → s2 ≤ 1 →
        (1 - nu u a b ((g - s3)/(s2 - s3))) * H s3 + nu u a b ((g - s3)/(s2 - s3)) * H s2
          ≤ nu u a b g) := by
  rw [wcompact_a a b hab u H hu hc hw]
  constructor
  · intro h
    constructor
    · intro s hs
      have := h s s 0 hs.1 le_rfl hs.2 ⟨le_rfl, zero_le_one⟩
      simpa [nu_zero] using this
    · intro g hg s2 s3 h3 h3g hg2 h2
      have h23 : 0 < s2 - s3 := by linarith
      have hz : (g - s3)/(s2 - s3) ∈ Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg (by linarith) h23.le, (div_le_one h23).2 (by linarith)⟩
      have := h s2 s3 _ h3 (by linarith) h2 hz
      rwa [show s3 + (s2 - s3) * ((g - s3) / (s2 - s3)) = g by field_simp; ring] at this
  · rintro ⟨hE, hK⟩ s2 s3 z0 h3 h32 h2 hz0
    set Γ : ℝ → ℝ := fun z => (1 - nu u a b z) * H s3 + nu u a b z * H s2
      - nu u a b (s3 + (s2 - s3) * z) with hΓ
    have hmem : ∀ z ∈ Set.Icc (0:ℝ) 1, s3 + (s2 - s3) * z ∈ Set.Icc (0:ℝ) 1 := by
      intro z hz
      refine ⟨?_, ?_⟩
      · have := mul_nonneg (sub_nonneg.2 h32) hz.1; linarith
      · have := mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.2 h32); linarith
    have hΓc : ContinuousOn Γ (Set.Icc 0 1) := by
      have c1 := nu_cont hab hu.1
      refine (((continuousOn_const.sub c1).mul continuousOn_const).add
        (c1.mul continuousOn_const)).sub ?_
      exact c1.comp (by fun_prop : Continuous fun z : ℝ => s3 + (s2 - s3) * z).continuousOn
        (fun z hz => hmem z hz)
    set K : Set (Unit → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) with hKd
    have hKc : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hKm : ∀ y : Unit → ℝ, y ∈ K ↔ y () ∈ Set.Icc (0:ℝ) 1 := by
      intro y; exact ⟨fun h => h () trivial, fun h i _ => by cases i; exact h⟩
    obtain ⟨y, hy, hmax, hext⟩ := exists_extremal_max K hKc
      ⟨fun _ => z0, (hKm _).2 hz0⟩ (fun y => Γ (y ()))
      (hΓc.comp (continuous_apply ()).continuousOn (fun y hy => (hKm y).1 hy))
    set z := y () with hz
    have hzm : z ∈ Set.Icc (0:ℝ) 1 := (hKm y).1 hy
    have hle : Γ z0 ≤ Γ z := hmax (fun _ => z0) ((hKm _).2 hz0)
    suffices Γ z ≤ 0 by
      have := le_trans hle this
      simp only [hΓ] at this
      linarith
    have s2m : s2 ∈ Set.Icc (0:ℝ) 1 := ⟨le_trans h3 h32, h2⟩
    have s3m : s3 ∈ Set.Icc (0:ℝ) 1 := ⟨h3, le_trans h32 h2⟩
    have hHm : H s3 ≤ H s2 := hw.1 s3m s2m h32
    rcases eq_or_lt_of_le hzm.1 with e0 | z0'
    · simp only [hΓ, ← e0, nu_zero, mul_zero, add_zero]
      have := hE s3 s3m; linarith
    rcases eq_or_lt_of_le hzm.2 with e1 | z1'
    · simp only [hΓ, e1, nu_one hab hu.2, mul_one]
      have := hE s2 s2m
      rw [show s3 + (s2 - s3) = s2 by ring]; linarith
    set m := s3 + (s2 - s3) * z with hm
    by_cases hknot : s3 < s2 ∧ m ∈ G
    · obtain ⟨hlt, hmG⟩ := hknot
      have h23 : 0 < s2 - s3 := by linarith
      have a1 : s3 < m := by have := mul_pos h23 z0'; linarith
      have a2 : m < s2 := by have := mul_lt_mul_of_pos_left z1' h23; linarith
      have := hK m hmG s2 s3 h3 a1 a2 h2
      rw [show (m - s3)/(s2 - s3) = z by rw [hm]; field_simp; ring] at this
      simp only [hΓ, ← hm]; linarith
    · exfalso
      -- a small symmetric move of `z`
      obtain ⟨δ, hδ, haff⟩ : ∃ δ > 0, ∀ t, |t| < δ →
          nu u a b (m + (s2 - s3) * t) + nu u a b (m - (s2 - s3) * t) = 2 * nu u a b m := by
        rcases eq_or_lt_of_le h32 with e | hlt
        · refine ⟨1, one_pos, fun t _ => ?_⟩
          rw [e, sub_self, zero_mul, add_zero, sub_zero]; ring
        · have h23 : 0 < s2 - s3 := by linarith
          have hm01 : m ∈ Set.Ioo (0:ℝ) 1 := by
            have := mul_pos h23 z0'
            have := mul_lt_mul_of_pos_left z1' h23
            constructor <;> linarith [s2m.2]
          obtain ⟨δ, hδ, σ, g⟩ := hG.2 m hm01 (fun c => hknot ⟨hlt, c⟩)
          refine ⟨δ, hδ, fun t ht => ?_⟩
          have : |(s2 - s3) * t| < δ := by
            rw [abs_mul, abs_of_pos h23]
            refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg t) ?_) ht
            linarith [s2m.2]
          rw [g (m + (s2 - s3) * t) (by rwa [add_sub_cancel_left]),
            g (m - (s2 - s3) * t) (by rw [sub_sub_cancel_left, abs_neg]; exact this)]
          ring
      set t := min δ (min z (1 - z)) / 2 with ht
      have hpos : 0 < min δ (min z (1 - z)) := lt_min hδ (lt_min z0' (by linarith))
      have t0 : 0 < t := by positivity
      have tδ : t < δ := by have := min_le_left δ (min z (1 - z)); linarith [ht]
      have tz : t < z := by
        have := le_trans (min_le_right δ (min z (1 - z))) (min_le_left _ _); linarith [ht]
      have t1 : t < 1 - z := by
        have := le_trans (min_le_right δ (min z (1 - z))) (min_le_right _ _); linarith [ht]
      have zp : z + t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have zm : z - t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have e1 : y + (fun _ => t) = fun _ => z + t := by funext i; simp [hz]
      have e2 : y - (fun _ => t) = fun _ => z - t := by funext i; simp [hz]
      have h2d : 2 * Γ z ≤ Γ (z + t) + Γ (z - t) := by
        have c1 := nu_midCvx hab hu.2 hc zp zm
        have c2 := haff t (by rwa [abs_of_pos t0])
        have p1 : s3 + (s2 - s3) * (z + t) = m + (s2 - s3) * t := by rw [hm]; ring
        have p2 : s3 + (s2 - s3) * (z - t) = m - (s2 - s3) * t := by rw [hm]; ring
        have := mul_le_mul_of_nonneg_left c1 (sub_nonneg.2 hHm)
        simp only [hΓ, p1, p2, ← hm]
        nlinarith
      have hP : y + (fun _ : Unit => t) ∈ K := by rw [e1]; exact (hKm _).2 zp
      have hM : y - (fun _ : Unit => t) ∈ K := by rw [e2]; exact (hKm _).2 zm
      have hI2 : 2 * Γ (y ()) ≤ Γ ((y + fun _ : Unit => t) ()) + Γ ((y - fun _ : Unit => t) ()) := by
        rw [e1, e2]; exact h2d
      have := hext (fun _ => t) hP hM hI2
      exact absurd (congrFun this ()) t0.ne'

/-- The finite set whose minimum is `φ_u(p)`. -/
noncomputable def Mset (u : ℝ → ℝ) (a b : ℝ) (G : Finset ℝ) (p : ℝ) : Finset ℝ :=
  insert (nu u a b p)
    ((G.filter (fun g => g ≤ p)).image (fun g => nu u a b g / nu u a b (g/p)) ∪
     (G.filter (fun g => p ≤ g)).image (fun g =>
       (nu u a b g - nu u a b ((g - p)/(1 - p))) / (1 - nu u a b ((g - p)/(1 - p)))))

/-- **rdu:wcompact (c)**: `φ_u(p)` is the minimum of the finite set. -/
theorem wcompact_c (a b : ℝ) (hab : a < b) (u : ℝ → ℝ) (hu : IsUtility a b u)
    (hc : ConvexOn ℝ (Set.Icc a b) u) (G : Finset ℝ) (hG : KnotsIn u a b G) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) : IsLeast (↑(Mset u a b G p)) (phi (Set.Icc a b) u p) := by
  have hI : IsInterval (Set.Icc a b) := IsInterval.Icc hab
  have pm : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp0.le, hp1.le⟩
  set ū := nu u a b with hū
  have mono : MonotoneOn ū (Set.Icc 0 1) := (nu_strictMono hab hu.2).monotoneOn
  have n0 : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ ū t := fun t ht => nu_nonneg hab hu.2 ht
  have n1 : ∀ t ∈ Set.Icc (0:ℝ) 1, ū t ≤ 1 := fun t ht => nu_le_one hab hu.2 ht
  have u0 : ū 0 = 0 := nu_zero
  have u1 : ū 1 = 1 := nu_one hab hu.2
  have gm : ∀ g ∈ G, g ∈ Set.Icc (0:ℝ) 1 := fun g hg =>
    ⟨(hG.1 g hg).1.le, (hG.1 g hg).2.le⟩
  have rpos : ∀ g ∈ G, g ≤ p → 0 < ū (g/p) ∧ g/p ∈ Set.Icc (0:ℝ) 1 := by
    intro g hg hgp
    have h1 : g/p ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (gm g hg).1 hp0.le, (div_le_one hp0).2 hgp⟩
    have := nu_strictMono hab hu.2 ⟨le_rfl, zero_le_one⟩ h1 (div_pos (hG.1 g hg).1 hp0)
    rw [← hū, u0] at this
    exact ⟨this, h1⟩
  have zg : ∀ g ∈ G, p ≤ g → (g - p)/(1 - p) ∈ Set.Icc (0:ℝ) 1 ∧ ū ((g - p)/(1 - p)) < 1 ∧
      (g - p)/(1 - p) ≤ g := by
    intro g hg hpg
    have h1p : 0 < 1 - p := by linarith
    have g1 := (hG.1 g hg).2
    have h1 : (g - p)/(1 - p) < 1 := (div_lt_one h1p).2 (by linarith)
    have h2 : (g - p)/(1 - p) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith) h1p.le, h1.le⟩
    refine ⟨h2, ?_, ?_⟩
    · have := nu_strictMono hab hu.2 h2 ⟨zero_le_one, le_rfl⟩ h1
      rwa [← hū, u1] at this
    · rw [div_le_iff₀ h1p]
      nlinarith [mul_nonneg hp0.le (sub_nonneg.2 g1.le)]
  -- every element of the set is non-negative
  have Mnonneg : ∀ r ∈ Mset u a b G p, 0 ≤ r := by
    intro r hr
    rcases Finset.mem_insert.1 hr with e | hr
    · rw [e]; exact n0 p pm
    rcases Finset.mem_union.1 hr with hr | hr
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨hg, hgp⟩ := Finset.mem_filter.1 hg
      exact div_nonneg (n0 g (gm g hg)) (rpos g hg hgp).1.le
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨hg, hpg⟩ := Finset.mem_filter.1 hg
      obtain ⟨z1, z2, z3⟩ := zg g hg hpg
      exact div_nonneg (sub_nonneg.2 (mono z1 (gm g hg) z3)) (sub_nonneg.2 z2.le)
  -- `c ≤ φ(p)` iff `c` is a lower bound of the set
  have key : ∀ c, 0 ≤ c → c ≤ 1 → (c ≤ phi (Set.Icc a b) u p ↔ ∀ r ∈ Mset u a b G p, c ≤ r) := by
    intro c c0 c1
    have hk : IsWeighting (stepk p c) := stepk_isWeighting hp0 hp1 c0 c1
    have k_low : ∀ s, s < p → stepk p c s = 0 := fun s hs => if_pos hs
    have k_mid : ∀ s, p ≤ s → s < 1 → stepk p c s = c := fun s h1 h2 => by
      unfold stepk; rw [if_neg (not_lt.2 h1), if_pos h2]
    have k_one : stepk p c 1 = 1 := hk.2.2.1
    have s1 : c ≤ phi (Set.Icc a b) u p ↔ WRA a b u (stepk p c) := by
      constructor
      · intro h
        exact wstepk hI hu.2 hp0 hp1 c0 h
      · intro h
        have := (two_WRA_iff hI hu.2 hk).1 (fun X hX _ => h X hX) p pm
        rwa [k_mid p le_rfl hp1] at this
    rw [s1, wcompact_b a b hab u _ hu hc hk G hG, ← hū]
    constructor
    · rintro ⟨hE, hK⟩ r hr
      have cp : c ≤ ū p := by
        have := hE p pm
        rwa [k_mid p le_rfl hp1] at this
      rcases Finset.mem_insert.1 hr with e | hr
      · rw [e]; exact cp
      rcases Finset.mem_union.1 hr with hr | hr
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨hg, hgp⟩ := Finset.mem_filter.1 hg
        rw [le_div_iff₀ (rpos g hg hgp).1]
        rcases eq_or_lt_of_le hgp with e | hlt
        · rw [e, div_self hp0.ne', u1, mul_one]; exact cp
        · have := hK g hg p 0 le_rfl (hG.1 g hg).1 hlt hp1.le
          simp only [sub_zero] at this
          rw [k_low 0 hp0, k_mid p le_rfl hp1, mul_zero, zero_add] at this
          linarith
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨hg, hpg⟩ := Finset.mem_filter.1 hg
        obtain ⟨z1, z2, z3⟩ := zg g hg hpg
        rw [le_div_iff₀ (sub_pos.2 z2)]
        rcases eq_or_lt_of_le hpg with e | hlt
        · rw [← e, sub_self, zero_div]; simp only [u0, nu_zero, sub_zero, mul_one]; exact cp
        · have := hK g hg 1 p hp0.le hlt (hG.1 g hg).2 le_rfl
          rw [k_mid p le_rfl hp1, k_one, mul_one] at this
          linarith
    · intro h
      have cp : c ≤ ū p := h _ (Finset.mem_insert_self _ _)
      constructor
      · intro s hs
        by_cases a1 : s < p
        · rw [k_low s a1]; exact n0 s hs
        by_cases a2 : s < 1
        · rw [k_mid s (not_lt.1 a1) a2]
          exact le_trans cp (mono pm hs (not_lt.1 a1))
        · have : s = 1 := le_antisymm hs.2 (not_lt.1 a2)
          rw [this, k_one, u1]
      · intro g hg s2 s3 h3 h3g hg2 h2
        have h23 : 0 < s2 - s3 := by linarith
        set z := (g - s3)/(s2 - s3) with hz
        have zm : z ∈ Set.Icc (0:ℝ) 1 :=
          ⟨div_nonneg (by linarith) h23.le, (div_le_one h23).2 (by linarith)⟩
        have gm' := gm g hg
        have z_le_g : s2 = 1 → z ≤ g := by
          intro e
          rw [hz, div_le_iff₀ h23, e]
          nlinarith [mul_nonneg h3 (sub_nonneg.2 gm'.2)]
        by_cases a3 : s3 < p
        · rw [k_low s3 a3, mul_zero, zero_add]
          by_cases a4 : s2 < p
          · rw [k_low s2 a4, mul_zero]; exact n0 g gm'
          by_cases a5 : s2 < 1
          · rw [k_mid s2 (not_lt.1 a4) a5]
            by_cases a6 : g < p
            · have hr := h (ū g / ū (g/p)) (Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, a6.le⟩, rfl⟩)))
              obtain ⟨rp, rm⟩ := rpos g hg a6.le
              rw [le_div_iff₀ rp] at hr
              have hzg : z ≤ g/p := by
                rw [hz, div_le_div_iff₀ h23 hp0]
                have e1 : p * (g - s3) ≤ s2 * (g - s3) :=
                  mul_le_mul_of_nonneg_right (not_lt.1 a4) (by linarith)
                have e2 : 0 ≤ s3 * (s2 - g) := mul_nonneg h3 (by linarith)
                nlinarith
              have := mul_le_mul_of_nonneg_right (mono zm rm hzg) c0
              nlinarith
            · have := mul_le_of_le_one_left c0 (n1 z zm)
              exact le_trans this (le_trans cp (mono pm gm' (not_lt.1 a6)))
          · have e : s2 = 1 := le_antisymm h2 (not_lt.1 a5)
            rw [show stepk p c s2 = 1 by rw [e]; exact k_one, mul_one]
            exact mono zm gm' (z_le_g e)
        · have hps : p ≤ s3 := not_lt.1 a3
          have s31 : s3 < 1 := lt_of_lt_of_le h3g gm'.2
          have pg : p ≤ g := le_trans hps h3g.le
          rw [k_mid s3 hps s31]
          by_cases a5 : s2 < 1
          · rw [k_mid s2 (by linarith) a5]
            have : (1 - ū z) * c + ū z * c = c := by ring
            rw [this]
            exact le_trans cp (mono pm gm' pg)
          · have e : s2 = 1 := le_antisymm h2 (not_lt.1 a5)
            rw [show stepk p c s2 = 1 by rw [e]; exact k_one, mul_one]
            obtain ⟨z1, z2, z3⟩ := zg g hg pg
            have hr := h ((ū g - ū ((g - p)/(1 - p))) / (1 - ū ((g - p)/(1 - p))))
              (Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, pg⟩, rfl⟩)))
            rw [le_div_iff₀ (sub_pos.2 z2)] at hr
            have hzz : z ≤ (g - p)/(1 - p) := by
              have h1p : 0 < 1 - p := by linarith
              rw [hz, e, div_le_div_iff₀ (by linarith) h1p]
              nlinarith [mul_nonneg (sub_nonneg.2 hps) (sub_nonneg.2 gm'.2)]
            have := mul_le_mul_of_nonneg_right (mono zm z1 hzz) (sub_nonneg.2 c1)
            nlinarith
  have hne : (Mset u a b G p).Nonempty := Finset.insert_nonempty _ _
  set m := (Mset u a b G p).min' hne with hm
  have mM : m ∈ Mset u a b G p := Finset.min'_mem _ _
  have m0 : 0 ≤ m := Mnonneg m mM
  have m1 : m ≤ 1 :=
    le_trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) (n1 p pm)
  have φ0 := phi_nonneg hI hu.2 hp0.le hp1.le
  have φ1 := phi_le_one hI hu.2 hp0.le hp1.le
  have e : phi (Set.Icc a b) u p = m := by
    refine le_antisymm ?_ ((key m m0 m1).2 (fun r hr => Finset.min'_le _ _ hr))
    exact (key _ φ0 φ1).1 le_rfl m mM
  rw [e]
  exact ⟨mM, fun r hr => Finset.min'_le _ _ hr⟩

end LPB1
