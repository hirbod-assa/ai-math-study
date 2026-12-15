import Mathlib
import Phi

open Finset
namespace LPB1

/-! ## Step weightings with two jumps below `1` -/

noncomputable def step3 (a b α β : ℝ) : ℝ → ℝ :=
  fun p => if p < a then 0 else if p < b then α else if p < 1 then β else 1

section
variable {a b α β : ℝ}

lemma step3_isWeighting (ha : 0 < a) (hab : a < b) (hb : b < 1) (h0 : 0 ≤ α) (h1 : α ≤ β)
    (h2 : β ≤ 1) : IsWeighting (step3 a b α β) := by
  have hmono : Monotone (step3 a b α β) := by
    intro s t hst
    unfold step3
    split_ifs <;> linarith
  refine ⟨hmono.monotoneOn _, ?_, ?_, fun s _ => ?_⟩
  · unfold step3; rw [if_pos ha]
  · unfold step3
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
  · unfold step3
    constructor <;> split_ifs <;> linarith

lemma step3_rightCont (s : ℝ) : ContinuousWithinAt (step3 a b α β) (Set.Ici s) s := by
  have : ∀ᶠ t in nhdsWithin s (Set.Ici s), step3 a b α β t = step3 a b α β s := by
    have key : ∀ c : ℝ, ∀ᶠ t in nhdsWithin s (Set.Ici s), (t < c ↔ s < c) := by
      intro c
      by_cases h : s < c
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with t ht
        exact ⟨fun _ => h, fun _ => ht⟩
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ⟨fun h' => absurd (lt_of_le_of_lt (Set.mem_Ici.1 ht) h') h, fun h' => absurd h' h⟩
    filter_upwards [key a, key b, key 1] with t h1 h2 h3
    unfold step3
    simp only [h1, h2, h3]
  exact tendsto_nhds_of_eventually_eq this

lemma step3_le_phi {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (ea : phi I u a = α) (eb : phi I u b = β) :
    ∀ p ∈ Set.Icc (0:ℝ) 1, step3 a b α β p ≤ phi I u p := by
  intro p hp
  have W := phi_isWeighting hI hu
  unfold step3
  split_ifs with h1 h2 h3
  · exact phi_nonneg hI hu hp.1 hp.2
  · rw [← ea]; exact W.1 ⟨ha.le, by linarith⟩ hp (not_lt.1 h1)
  · rw [← eb]; exact W.1 ⟨by linarith, hb.le⟩ hp (not_lt.1 h2)
  · have : p = 1 := le_antisymm hp.2 (not_lt.1 h3)
    rw [this, phi_one]

end

/-! ## Three-piece convex utilities `max(t, s t - c, s' t - c')` -/

noncomputable def max3 (s₂ c₂ s₃ c₃ : ℝ) : ℝ → ℝ := fun t => max t (max (s₂ * t - c₂) (s₃ * t - c₃))

lemma max3_ge (s₂ c₂ s₃ c₃ t : ℝ) :
    t ≤ max3 s₂ c₂ s₃ c₃ t ∧ s₂ * t - c₂ ≤ max3 s₂ c₂ s₃ c₃ t ∧
      s₃ * t - c₃ ≤ max3 s₂ c₂ s₃ c₃ t :=
  ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

lemma max3_cases (s₂ c₂ s₃ c₃ t : ℝ) :
    max3 s₂ c₂ s₃ c₃ t = t ∨ max3 s₂ c₂ s₃ c₃ t = s₂ * t - c₂ ∨
      max3 s₂ c₂ s₃ c₃ t = s₃ * t - c₃ := by
  unfold max3
  rcases max_choice (s₂ * t - c₂) (s₃ * t - c₃) with h | h <;> rw [h]
  · rcases max_choice t (s₂ * t - c₂) with h' | h' <;> rw [h'] <;> tauto
  · rcases max_choice t (s₃ * t - c₃) with h' | h' <;> rw [h'] <;> tauto

lemma max3_strictMono {s₂ c₂ s₃ c₃ : ℝ} (h2 : 0 < s₂) (h3 : 0 < s₃) :
    StrictMono (max3 s₂ c₂ s₃ c₃) := by
  intro s t hst
  have G := max3_ge s₂ c₂ s₃ c₃ t
  rcases max3_cases s₂ c₂ s₃ c₃ s with h | h | h <;> rw [h]
  · linarith [G.1]
  · nlinarith [G.2.1]
  · nlinarith [G.2.2]

lemma max3_continuous (s₂ c₂ s₃ c₃ : ℝ) : Continuous (max3 s₂ c₂ s₃ c₃) := by
  unfold max3; fun_prop

lemma max3_convex (s₂ c₂ s₃ c₃ : ℝ) : ConvexOn ℝ Set.univ (max3 s₂ c₂ s₃ c₃) := by
  have aff : ∀ s c : ℝ, ConvexOn ℝ Set.univ (fun t : ℝ => s * t - c) := by
    intro s c
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    have : b = 1 - a := by linarith
    subst this
    simp only [smul_eq_mul]; ring
  exact (convexOn_id convex_univ).sup ((aff s₂ c₂).sup (aff s₃ c₃))

/-! ## The three-value lottery -/

noncomputable def v3 (x y z : ℝ) : ℕ → ℝ := fun i => if i = 0 then x else if i = 1 then y else z

lemma v3_isVec {x y z p q r : ℝ} (h1 : x ≤ y) (h2 : y ≤ z) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : p + q + r = 1) : IsVec 3 (v3 x y z) (v3 p q r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · have : i = 0 := by omega
      subst this; exact le_rfl
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> simp [v3] <;> linarith
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [v3] <;> linarith
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [v3] <;> assumption
  · simp [Finset.sum_range_succ, v3]; linarith

lemma v3_V {x y z p q r : ℝ} (H : IsVec 3 (v3 x y z) (v3 p q r)) (u h : ℝ → ℝ) (e : p + q + r = 1) :
    V u h (ofVec 3 (v3 x y z) (v3 p q r) H) =
      (h 1 - h (q + r)) * u x + (h (q + r) - h r) * u y + (h r - h 0) * u z := by
  rw [ofVec_V]
  have s0 : sig (v3 p q r) 3 0 = 1 := by
    unfold sig
    rw [← e]
    simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, v3]
  have s1 : sig (v3 p q r) 3 1 = q + r := by
    unfold sig
    simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, v3]
  have s2 : sig (v3 p q r) 3 2 = r := by
    unfold sig
    simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, v3]
  have s3 : sig (v3 p q r) 3 3 = 0 := by simp [sig]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, s0, s1, s2, s3]
  simp [v3]

lemma v3_mean {x y z p q r : ℝ} (H : IsVec 3 (v3 x y z) (v3 p q r)) :
    (ofVec 3 (v3 x y z) (v3 p q r) H).mean = p * x + q * y + r * z := by
  rw [ofVec_mean]
  simp [Finset.sum_range_succ, v3]

lemma v3_in {x y z p q r a b : ℝ} (H : IsVec 3 (v3 x y z) (v3 p q r)) (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) :
    (ofVec 3 (v3 x y z) (v3 p q r) H).InI a b := by
  refine ofVec_InI H (fun i hi => ?_)
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simpa [v3]

lemma v3_card {x y z p q r : ℝ} (H : IsVec 3 (v3 x y z) (v3 p q r)) :
    (ofVec 3 (v3 x y z) (v3 p q r) H).supp.card ≤ 3 :=
  le_trans (ofVec_card H) (le_trans Finset.card_image_le (by simp))

end LPB1
