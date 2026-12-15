/-
rdu:p9, part 3: the known example as a Choquet expected utility preference on the state space
`Ω = [0,1]` (the subtype `Om`, with the subtype Borel σ-algebra),
capacity `Wex E = Wc (E as a subset of ℝ)` with `Wc` the capacity of `rduP9.lean`, utility `U x = x`.
`Wex_doubleCautious`: the capacity is double-cautious (from `Wc_*` of `rduP9.lean`).
`ex_choquet`: for an act with values in `{0, m, 2}` the Choquet integral of `P9Choq` equals the layer-cake
sum `chq [0, m, 2]` of `rduP9.lean`; hence `V(X) = V(Y) = 1/5`, `V((X+Y)/2) = sqrt(8/25)/4 < 1/5`
(`ex_V_X`, `ex_V_Y`, `ex_V_mid`), and the preference is not convex (`ex_not_convex`).
The subtype Borel σ-algebra agrees with the Borel event predicate in `rduP9.lean` (`isEvent_image`).
The completed Lebesgue σ-algebra is handled in `P9Lebesgue.lean`.
-/
import Mathlib
import P9Super

open MeasureTheory

namespace P9

section Ex

abbrev Om := ↥(Set.Icc (0:ℝ) 1)

/-- the capacity of the example on events of `Ω = [0,1]`. -/
noncomputable def Wex (E : Set Om) : ℝ := Wc (Subtype.val '' E)

lemma isEvent_image {E : Set Om} (hE : MeasurableSet E) : IsEvent (Subtype.val '' E) :=
  ⟨MeasurableSet.subtype_image measurableSet_Icc hE, Subtype.coe_image_subset _ _⟩

lemma image_univ_Om : (Subtype.val '' (Set.univ : Set Om)) = Set.Icc 0 1 := Subtype.coe_image_univ _

theorem Wex_doubleCautious : DoubleCautious Wex where
  empty := by unfold Wex; rw [Set.image_empty]; exact Wc_empty
  univ := by unfold Wex; rw [image_univ_Om]; exact Wc_univ
  mono := fun E F hE hF hEF => Wc_mono (isEvent_image hE) (isEvent_image hF) (Set.image_mono hEF)
  eventCautious := by
    intro E hE hpos
    unfold Wex at hpos ⊢
    rw [Set.image_compl_eq_range_diff_image Subtype.val_injective, Subtype.range_coe]
    exact Wc_eventCautious (isEvent_image hE) hpos
  weightCautious := by
    intro E hE hne
    refine Wc_weightCautious (isEvent_image hE) (fun h => hne ?_)
    exact Set.image_injective.2 Subtype.val_injective (h.trans image_univ_Om.symm)

lemma image_level {f : ℝ → ℝ} {t : ℝ} {P : ℝ → Prop} (h : ∀ x, t < f x ↔ P (f x)) :
    Subtype.val '' {ω : Om | t < f ω.val} = {x | x ∈ Set.Icc (0:ℝ) 1 ∧ P (f x)} := by
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨y, hy⟩, h1, rfl⟩
    exact ⟨hy, (h y).1 h1⟩
  · rintro ⟨hx, h1⟩
    exact ⟨⟨x, hx⟩, (h x).2 h1, rfl⟩

/-- the Choquet integral of an act with values in `{0, m, 2}` is the layer-cake sum `chq` of `rduP9.lean`. -/
theorem ex_choquet {f : ℝ → ℝ} {m : ℝ} (hf : Measurable f) (hv : ∀ x, f x = 0 ∨ f x = m ∨ f x = 2)
    (hm0 : 0 < m) (hm2 : m < 2) : choquet Wex (fun ω : Om => f ω.val) = chq [0, m, 2] f := by
  have hW := Wex_doubleCautious
  have hlo : ∀ x, 0 ≤ f x := fun x => by rcases hv x with h | h | h <;> rw [h] <;> linarith
  have hhi : ∀ x, f x ≤ 2 := fun x => by rcases hv x with h | h | h <;> rw [h] <;> linarith
  have hm : Measurable (fun ω : Om => f ω.val) := hf.comp measurable_subtype_coe
  have hact : IsAct (fun ω : Om => f ω.val) :=
    ⟨hm, ⟨0, by rintro _ ⟨ω, rfl⟩; exact hlo _⟩, ⟨2, by rintro _ ⟨ω, rfl⟩; exact hhi _⟩⟩
  have ii := lev_ii hW hm
  rw [choquet_eq_bounds hW hact (c := 0) (C := 2) (fun ω => hlo _) (fun ω => hhi _),
    ← intervalIntegral.integral_add_adjacent_intervals (ii 0 m) (ii m 2)]
  have e1 : ∫ t in (0:ℝ)..m, Wex {ω : Om | t < f ω.val} =
      (m - 0) * Wc {x | x ∈ Set.Icc (0:ℝ) 1 ∧ m ≤ f x} := by
    refine integral_eq_of_Ioo hm0.le (ii 0 m) (fun t ht => ?_)
    unfold Wex
    rw [image_level (P := fun v => m ≤ v) (fun x => by
      rcases hv x with h | h | h <;> rw [h] <;> constructor <;> intro <;> linarith [ht.1, ht.2])]
  have e2 : ∫ t in m..(2:ℝ), Wex {ω : Om | t < f ω.val} =
      (2 - m) * Wc {x | x ∈ Set.Icc (0:ℝ) 1 ∧ 2 ≤ f x} := by
    refine integral_eq_of_Ioo hm2.le (ii m 2) (fun t ht => ?_)
    unfold Wex
    rw [image_level (P := fun v => 2 ≤ v) (fun x => by
      rcases hv x with h | h | h <;> rw [h] <;> constructor <;> intro <;> linarith [ht.1, ht.2])]
  rw [e1, e2]
  simp only [chq, List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons,
    List.sum_nil]
  ring

lemma measurable_Xa : Measurable Xa := by
  unfold Xa
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

lemma measurable_Ya : Measurable Ya := by
  unfold Ya
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const))

lemma measurable_Ma : Measurable Ma := by
  unfold Ma
  exact (measurable_Xa.add measurable_Ya).div_const 2

lemma Xa_vals (x : ℝ) : Xa x = 0 ∨ Xa x = 1 ∨ Xa x = 2 := by
  unfold Xa; split_ifs <;> norm_num

lemma Ya_vals (x : ℝ) : Ya x = 0 ∨ Ya x = 1 ∨ Ya x = 2 := by
  unfold Ya; split_ifs <;> norm_num

lemma Ma_vals (x : ℝ) : Ma x = 0 ∨ Ma x = 1/2 ∨ Ma x = 2 := by
  unfold Ma Xa Ya; split_ifs <;> norm_num

/-- the acts `X`, `Y` of the example on `Ω = [0,1]`. -/
noncomputable def Xo : Om → ℝ := fun ω => Xa ω.val
noncomputable def Yo : Om → ℝ := fun ω => Ya ω.val

lemma Xo_act : IsAct Xo :=
  ⟨measurable_Xa.comp measurable_subtype_coe,
   ⟨0, by rintro _ ⟨ω, rfl⟩; rcases Xa_vals ω.val with h | h | h <;> simp [Xo, h]⟩,
   ⟨2, by rintro _ ⟨ω, rfl⟩; rcases Xa_vals ω.val with h | h | h <;> simp [Xo, h] <;> norm_num⟩⟩

lemma Yo_act : IsAct Yo :=
  ⟨measurable_Ya.comp measurable_subtype_coe,
   ⟨0, by rintro _ ⟨ω, rfl⟩; rcases Ya_vals ω.val with h | h | h <;> simp [Yo, h]⟩,
   ⟨2, by rintro _ ⟨ω, rfl⟩; rcases Ya_vals ω.val with h | h | h <;> simp [Yo, h] <;> norm_num⟩⟩

theorem ex_V_X : choquet Wex Xo = 1/5 := by
  rw [show Xo = (fun ω : Om => Xa ω.val) from rfl,
    ex_choquet measurable_Xa Xa_vals (by norm_num) (by norm_num)]
  exact example_X

theorem ex_V_Y : choquet Wex Yo = 1/5 := by
  rw [show Yo = (fun ω : Om => Ya ω.val) from rfl,
    ex_choquet measurable_Ya Ya_vals (by norm_num) (by norm_num)]
  exact example_Y

theorem ex_V_mid : choquet Wex (fun ω => 1/2 * Xo ω + (1 - 1/2) * Yo ω) = Real.sqrt (8/25) / 4 := by
  have e : (fun ω : Om => 1/2 * Xo ω + (1 - 1/2) * Yo ω) = (fun ω : Om => Ma ω.val) := by
    funext ω; simp only [Xo, Yo, Ma]; ring
  rw [e, ex_choquet measurable_Ma Ma_vals (by norm_num) (by norm_num)]
  exact example_mid

/-- The example preference (`U x = x`, capacity `Wex`) is not convex: `X ∼ Y` and `(X+Y)/2 ≺ X`. -/
theorem ex_not_convex : ¬ TConvex (ceuPref Wex 1 0) (fun _ _ => True) := by
  intro h
  have e1 : (fun ω : Om => 1 * Xo ω + 0) = Xo := funext fun ω => by ring
  have e2 : (fun ω : Om => 1 * Yo ω + 0) = Yo := funext fun ω => by ring
  have hXY : ceuPref Wex 1 0 Xo Yo := ⟨Xo_act, Yo_act, by rw [e1, e2, ex_V_X, ex_V_Y]⟩
  have hYX : ceuPref Wex 1 0 Yo Xo := ⟨Yo_act, Xo_act, by rw [e1, e2, ex_V_X, ex_V_Y]⟩
  obtain ⟨-, -, hle⟩ := h Xo Yo trivial hXY hYX (1/2) (by norm_num) (by norm_num)
  have e3 : (fun ω : Om => 1 * (1/2 * Xo ω + (1 - 1/2) * Yo ω) + 0) =
      (fun ω => 1/2 * Xo ω + (1 - 1/2) * Yo ω) := funext fun ω => by ring
  beta_reduce at hle
  rw [e1, e3, ex_V_X, ex_V_mid] at hle
  have : Real.sqrt (8/25) < 4/5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end Ex

end P9
