/-
eq:layer:cex, part (i), first half: "For n = 2 the identity □²ρ_{h*}(X) = ρ_{h*□h*}(X) holds for every X
with at most two values" (h*(t) = t on [0,1/4], (t+1/4)/2 on [1/4,1/2], (5t-1)/4 on [1/2,1]).
(The failure for three-valued X and for n = 3 is in eq_layer_cex.lean.)

A nonnegative X with at most two values is X = a + b·1_A, a, b ≥ 0, A an event, p = P(A).
Lean (EqBase `rho`; `box2 hs` = h*□h* as in eq_layer_cex.lean, re-defined here):
* `g_closed` : (h*□h*)(s) = c(s) on [0,1], with c(s) = s, (s+1/4)/2, s - 1/8, s/2 + 1/4 on the four
  quarters (optimal split (min s (1/2), s - min s (1/2)));
* `lower` : on ANY probability space, for every allocation (X_1,X_2) of X = a + b 1_A (measurable,
  ≥ 0, X_1 + X_2 = X pointwise): ρ_{h*}(X_1) + ρ_{h*}(X_2) ≥ (3/4) a + b c(p) = ρ_{h*□h*}(X)
  (the proof of the document: pairing T_1(t) with T_2(a-t) on [0,a], using h*(u) + h*(v) ≥ 3/4 + 5/4(u+v-1);
  pairing T_1(a+t) with T_2(a+b-t) on [0,b], whose events are disjoint subsets of A, using
  h*(u) + h*(v) + 5/4 (p - u - v) ≥ c(p) for u + v ≤ p; then E X_1 + E X_2 = a + b p);
* `rho_g` : ρ_{h*□h*}(X) = a·(h*□h*)(1) + b·(h*□h*)(p) = (3/4) a + b c(p);
* `attained` : "enough randomness": if A splits into disjoint measurable F_1, F_2 with P(F_i) = y_i and
  A^c into K_1, K_2 with P(K_i) = 1/2 - y_i, where (y_1,y_2) = (min p (1/2), p - min p (1/2)), then
  X_1 = a 1_{F_1 ∪ K_1} + b 1_{F_1}, X_2 = a 1_{F_2 ∪ K_2} + b 1_{F_2} allocate X with cost ρ_{h*□h*}(X);
* `identity` : hence □²ρ_{h*}(X) = ρ_{h*□h*}(X): ρ_{h*□h*}(X) is the least cost over all allocations.
-/
import EqBase

open MeasureTheory Set EqBase

namespace EqLayerCexTwo

noncomputable def hs (t : ℝ) : ℝ :=
  if t ≤ 1/4 then t else if t ≤ 1/2 then (t + 1/4) / 2 else (5 * t - 1) / 4

lemma hs_weight : IsWeight hs where
  mono := by
    intro a _ b _ hab
    unfold hs
    split_ifs <;> linarith
  zero := by norm_num [hs]
  one := by norm_num [hs]

/-- closed form of `h*□h*` -/
noncomputable def c (s : ℝ) : ℝ :=
  if s ≤ 1/4 then s else if s ≤ 1/2 then (s + 1/4) / 2 else if s ≤ 3/4 then s - 1/8 else s / 2 + 1/4

noncomputable def box2 (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf {v | ∃ x y : ℝ, x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ x + y = s ∧ v = h x + h y}

lemma c_le_split {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x + y ≤ 1) :
    c (x + y) ≤ hs x + hs y := by
  obtain ⟨_, _⟩ := hx; obtain ⟨_, _⟩ := hy
  unfold c hs; split_ifs <;> linarith

lemma c_attained {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    c s = hs (min s (1/2)) + hs (s - min s (1/2)) := by
  rcases le_total s (1/2) with h | h
  · rw [min_eq_left h, sub_self]; unfold c hs; split_ifs <;> linarith
  · rw [min_eq_right h]; unfold c hs; split_ifs <;> linarith

theorem g_closed {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : box2 hs s = c s := by
  apply IsLeast.csInf_eq
  refine ⟨⟨min s (1/2), s - min s (1/2), ⟨le_min h0 (by norm_num), (min_le_right _ _).trans
    (by norm_num)⟩, ⟨by linarith [min_le_left s (1/2)], by linarith [le_min h0 (by norm_num : (0:ℝ) ≤ 1/2)]⟩,
    by ring, c_attained h0 h1⟩, ?_⟩
  rintro v ⟨x, y, hx, hy, hxy, rfl⟩
  have := c_le_split hx hy (by linarith)
  rwa [hxy] at this

lemma box2_mono : MonotoneOn (box2 hs) (Icc 0 1) := by
  intro s hs0 s' hs0' hss'
  rw [g_closed hs0.1 hs0.2, g_closed hs0'.1 hs0'.2]
  unfold c; split_ifs <;> linarith

lemma box2_zero : box2 hs 0 = 0 := by rw [g_closed le_rfl (by norm_num)]; norm_num [c]

/-- `h*(u) + h*(v) ≥ 3/4 + 5/4 (u + v - 1)` -/
lemma part1_ineq {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    3/4 + 5/4 * (u + v - 1) ≤ hs u + hs v := by
  obtain ⟨_, _⟩ := hu; obtain ⟨_, _⟩ := hv
  unfold hs; split_ifs <;> linarith

/-- `h*(u) + h*(v) + 5/4 (p - u - v) ≥ c(p)` for `u + v ≤ p ≤ 1` -/
lemma part2_ineq {u v p : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u + v ≤ p)
    (hp : p ≤ 1) : c p ≤ hs u + hs v + 5/4 * (p - u - v) := by
  obtain ⟨_, _⟩ := hu; obtain ⟨_, _⟩ := hv
  unfold c hs; split_ifs <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem lower {A : Set Ω} (hA : MeasurableSet A) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {X1 X2 : Ω → ℝ} (hm1 : Measurable X1) (hm2 : Measurable X2) (h1 : ∀ ω, 0 ≤ X1 ω)
    (h2 : ∀ ω, 0 ≤ X2 ω) (hsum : ∀ ω, X1 ω + X2 ω = a + A.indicator (fun _ => b) ω) :
    3/4 * a + b * c (μ.real A) ≤ rho μ hs X1 + rho μ hs X2 := by
  set p := μ.real A
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  set M := a + b
  have hX : ∀ ω, a + A.indicator (fun _ => b) ω ≤ M := fun ω => by
    by_cases h : ω ∈ A <;> simp [h, M, hb]
  have b1 : ∀ ω, X1 ω ≤ M := fun ω => by linarith [hsum ω, h2 ω, hX ω]
  have b2 : ∀ ω, X2 ω ≤ M := fun ω => by linarith [hsum ω, h1 ω, hX ω]
  have hM : 0 ≤ M := by linarith
  rw [rho_eq_interval hs_weight.zero hM b1, rho_eq_interval hs_weight.zero hM b2]
  set T1 := surv μ X1
  set T2 := surv μ X2
  have T1m : ∀ t, T1 t ∈ Icc (0:ℝ) 1 := fun t => surv_mem t
  have T2m : ∀ t, T2 t ∈ Icc (0:ℝ) 1 := fun t => surv_mem t
  have aT1 : Antitone T1 := surv_antitone X1
  have aT2 : Antitone T2 := surv_antitone X2
  -- integrability
  have iT1 : ∀ x y, IntervalIntegrable T1 volume x y := fun x y => aT1.intervalIntegrable
  have iT2 : ∀ x y, IntervalIntegrable T2 volume x y := fun x y => aT2.intervalIntegrable
  have ihT1 : ∀ x y, IntervalIntegrable (fun t => hs (T1 t)) volume x y := fun x y =>
    (wsurv_antitone (μ := μ) hs_weight X1).intervalIntegrable
  have ihT2 : ∀ x y, IntervalIntegrable (fun t => hs (T2 t)) volume x y := fun x y =>
    (wsurv_antitone (μ := μ) hs_weight X2).intervalIntegrable
  have mT2s : ∀ d, Monotone (fun t => T2 (d - t)) := fun d x y hxy => aT2 (by linarith)
  have mhT2s : ∀ d, Monotone (fun t => hs (T2 (d - t))) := fun d x y hxy =>
    hs_weight.mono (T2m _) (T2m _) (aT2 (by linarith))
  have aT1s : Antitone (fun t => T1 (a + t)) := fun x y hxy => aT1 (by linarith)
  have ahT1s : Antitone (fun t => hs (T1 (a + t))) := fun x y hxy =>
    hs_weight.mono (T1m _) (T1m _) (aT1 (by linarith))
  -- substitutions
  have s1 : ∫ t in (0:ℝ)..a, hs (T2 (a - t)) = ∫ u in (0:ℝ)..a, hs (T2 u) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => hs (T2 u)) a]; norm_num
  have s2 : ∫ t in (0:ℝ)..b, hs (T2 (M - t)) = ∫ u in a..M, hs (T2 u) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => hs (T2 u)) M]; simp [M]
  have s3 : ∫ t in (0:ℝ)..b, hs (T1 (a + t)) = ∫ u in a..M, hs (T1 u) := by
    rw [intervalIntegral.integral_comp_add_left (fun u => hs (T1 u)) a]; simp [M]
  have s1' : ∫ t in (0:ℝ)..a, T2 (a - t) = ∫ u in (0:ℝ)..a, T2 u := by
    rw [intervalIntegral.integral_comp_sub_left T2 a]; norm_num
  have s2' : ∫ t in (0:ℝ)..b, T2 (M - t) = ∫ u in a..M, T2 u := by
    rw [intervalIntegral.integral_comp_sub_left T2 M]; simp [M]
  have s3' : ∫ t in (0:ℝ)..b, T1 (a + t) = ∫ u in a..M, T1 u := by
    rw [intervalIntegral.integral_comp_add_left T1 a]; simp [M]
  -- splits at a
  have sp1 := intervalIntegral.integral_add_adjacent_intervals (ihT1 0 a) (ihT1 a M)
  have sp2 := intervalIntegral.integral_add_adjacent_intervals (ihT2 0 a) (ihT2 a M)
  have sq1 := intervalIntegral.integral_add_adjacent_intervals (iT1 0 a) (iT1 a M)
  have sq2 := intervalIntegral.integral_add_adjacent_intervals (iT2 0 a) (iT2 a M)
  -- means
  have e1 := integral_eq_surv (μ := μ) hm1 h1 hM b1
  have e2 := integral_eq_surv (μ := μ) hm2 h2 hM b2
  have eX : ∫ ω, X1 ω ∂μ + ∫ ω, X2 ω ∂μ = a + b * p := by
    rw [← integral_add (integrable_of_bounded hm1 h1 b1) (integrable_of_bounded hm2 h2 b2)]
    simp only [hsum]
    rw [integral_add (integrable_const a) ((integrable_const b).indicator hA), integral_indicator hA]
    simp [p]; ring
  -- part 1
  have P1 : ∫ t in (0:ℝ)..a, (3/4 + 5/4 * (T1 t + T2 (a - t) - 1)) ≤
      ∫ t in (0:ℝ)..a, (hs (T1 t) + hs (T2 (a - t))) :=
    intervalIntegral.integral_mono_on ha
      (intervalIntegrable_const.add ((((iT1 0 a).add (mT2s a).intervalIntegrable).sub
        intervalIntegrable_const).const_mul _))
      ((ihT1 0 a).add (mhT2s a).intervalIntegrable) (fun t _ => part1_ineq (T1m t) (T2m _))
  -- part 2: the two events are disjoint subsets of A
  have hdisj : ∀ t ∈ Icc (0:ℝ) b, T1 (a + t) + T2 (M - t) ≤ p := by
    intro t ht
    set S1 := {ω | a + t < X1 ω}
    set S2 := {ω | M - t < X2 ω}
    have hS2 : MeasurableSet S2 := measurableSet_lt measurable_const hm2
    have hd : Disjoint S1 S2 := Set.disjoint_left.2 fun ω (h1' : a + t < X1 ω) (h2' : M - t < X2 ω) => by
      linarith [hsum ω, hX ω]
    have hsub : S1 ∪ S2 ⊆ A := by
      intro ω hω
      by_contra hnA
      have hXa : X1 ω + X2 ω = a := by rw [hsum ω]; simp [hnA]
      rcases hω with hω | hω
      · have : a + t < X1 ω := hω
        linarith [h2 ω, ht.1]
      · have : M - t < X2 ω := hω
        simp only [M] at this; linarith [h1 ω, ht.2]
    have := measureReal_union (μ := μ) hd hS2
    have hle := measureReal_mono (μ := μ) hsub
    show μ.real S1 + μ.real S2 ≤ p
    linarith
  have P2 : ∫ t in (0:ℝ)..b, (c p - 5/4 * (p - T1 (a + t) - T2 (M - t))) ≤
      ∫ t in (0:ℝ)..b, (hs (T1 (a + t)) + hs (T2 (M - t))) := by
    refine intervalIntegral.integral_mono_on hb
      (intervalIntegrable_const.sub (((intervalIntegrable_const.sub aT1s.intervalIntegrable).sub
        (mT2s M).intervalIntegrable).const_mul _))
      (ahT1s.intervalIntegrable.add (mhT2s M).intervalIntegrable) (fun t ht => ?_)
    have := part2_ineq (T1m (a + t)) (T2m (M - t)) (hdisj t ht) hp1
    linarith
  -- evaluate the left sides
  rw [intervalIntegral.integral_add intervalIntegrable_const ((((iT1 0 a).add
      (mT2s a).intervalIntegrable).sub intervalIntegrable_const).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((iT1 0 a).add (mT2s a).intervalIntegrable) intervalIntegrable_const,
    intervalIntegral.integral_add (iT1 0 a) (mT2s a).intervalIntegrable,
    intervalIntegral.integral_const, s1'] at P1
  rw [intervalIntegral.integral_add (ihT1 0 a) (mhT2s a).intervalIntegrable, s1] at P1
  rw [intervalIntegral.integral_sub intervalIntegrable_const (((intervalIntegrable_const.sub
      aT1s.intervalIntegrable).sub (mT2s M).intervalIntegrable).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegrable_const.sub aT1s.intervalIntegrable)
      (mT2s M).intervalIntegrable,
    intervalIntegral.integral_sub intervalIntegrable_const aT1s.intervalIntegrable,
    intervalIntegral.integral_const, s3', s2'] at P2
  rw [intervalIntegral.integral_add ahT1s.intervalIntegrable (mhT2s M).intervalIntegrable, s3, s2] at P2
  simp only [smul_eq_mul, sub_zero] at P1 P2
  rw [e1, e2] at eX
  nlinarith

theorem rho_g {A : Set Ω} (hA : MeasurableSet A) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rho μ (box2 hs) (fun ω => a + A.indicator (fun _ => b) ω) = 3/4 * a + b * c (μ.real A) := by
  rw [rho_two_level' (E1 := univ) (E2 := A) (d1 := a) (d2 := b) box2_mono box2_zero ha hb
    (fun ω h => by simp [h]) (fun ω _ h => by simp [h]) (fun ω h => absurd (mem_univ ω) h)
    (subset_univ _), probReal_univ, g_closed (by norm_num) le_rfl,
    g_closed measureReal_nonneg measureReal_le_one]
  norm_num [c]; ring

theorem attained {A F1 F2 K1 K2 : Set Ω} (mF1 : MeasurableSet F1) (mF2 : MeasurableSet F2)
    (mK1 : MeasurableSet K1) (mK2 : MeasurableSet K2) (hA : A = F1 ∪ F2) (hAc : Aᶜ = K1 ∪ K2)
    (dF : Disjoint F1 F2) (dK : Disjoint K1 K2)
    (pF1 : μ.real F1 = min (μ.real A) (1/2)) (pF2 : μ.real F2 = μ.real A - min (μ.real A) (1/2))
    (pK1 : μ.real K1 = 1/2 - min (μ.real A) (1/2))
    (pK2 : μ.real K2 = 1/2 - (μ.real A - min (μ.real A) (1/2)))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ X1 X2 : Ω → ℝ, Measurable X1 ∧ Measurable X2 ∧ (∀ ω, 0 ≤ X1 ω) ∧ (∀ ω, 0 ≤ X2 ω) ∧
      (∀ ω, X1 ω + X2 ω = a + A.indicator (fun _ => b) ω) ∧
      rho μ hs X1 + rho μ hs X2 = 3/4 * a + b * c (μ.real A) := by
  set p := μ.real A
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have dFK1 : Disjoint F1 K1 := by
    have : F1 ⊆ A := hA ▸ subset_union_left
    have : K1 ⊆ Aᶜ := hAc ▸ subset_union_left
    exact Set.disjoint_left.2 fun ω h1 h2 => (by assumption : K1 ⊆ Aᶜ) h2 ((by assumption : F1 ⊆ A) h1)
  have dFK2 : Disjoint F2 K2 := by
    have h1 : F2 ⊆ A := hA ▸ subset_union_right
    have h2 : K2 ⊆ Aᶜ := hAc ▸ subset_union_right
    exact Set.disjoint_left.2 fun ω hf hk => h2 hk (h1 hf)
  set X1 : Ω → ℝ := fun ω => a * (F1 ∪ K1).indicator 1 ω + b * F1.indicator 1 ω
  set X2 : Ω → ℝ := fun ω => a * (F2 ∪ K2).indicator 1 ω + b * F2.indicator 1 ω
  have hmem : ∀ ω, ω ∈ A ∨ ω ∈ Aᶜ := fun ω => em _
  refine ⟨X1, X2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (measurable_const.mul (measurable_const.indicator (mF1.union mK1))).add
      (measurable_const.mul (measurable_const.indicator mF1))
  · exact (measurable_const.mul (measurable_const.indicator (mF2.union mK2))).add
      (measurable_const.mul (measurable_const.indicator mF2))
  · intro ω; simp only [X1]
    exact add_nonneg (mul_nonneg ha (Set.indicator_nonneg (fun _ _ => zero_le_one) ω))
      (mul_nonneg hb (Set.indicator_nonneg (fun _ _ => zero_le_one) ω))
  · intro ω; simp only [X2]
    exact add_nonneg (mul_nonneg ha (Set.indicator_nonneg (fun _ _ => zero_le_one) ω))
      (mul_nonneg hb (Set.indicator_nonneg (fun _ _ => zero_le_one) ω))
  · intro ω
    simp only [X1, X2]
    by_cases hf1 : ω ∈ F1
    · have hf2 : ω ∉ F2 := Set.disjoint_left.1 dF hf1
      have hk2 : ω ∉ K2 := fun h => (hAc ▸ (show ω ∈ K1 ∪ K2 from Or.inr h) : ω ∈ Aᶜ)
        (hA ▸ Or.inl hf1)
      have hA' : ω ∈ A := hA ▸ Or.inl hf1
      simp [hf1, hf2, hk2, hA']
    · by_cases hf2 : ω ∈ F2
      · have hk1 : ω ∉ K1 := fun h => (hAc ▸ (show ω ∈ K1 ∪ K2 from Or.inl h) : ω ∈ Aᶜ)
          (hA ▸ Or.inr hf2)
        have hA' : ω ∈ A := hA ▸ Or.inr hf2
        simp [hf1, hf2, hk1, hA']
      · have hnA : ω ∉ A := by rw [hA]; simp [hf1, hf2]
        have hc : ω ∈ K1 ∪ K2 := hAc ▸ hnA
        rcases hc with hk | hk
        · have hk2 : ω ∉ K2 := Set.disjoint_left.1 dK hk
          simp [hf1, hf2, hk, hk2, hnA]
        · have hk1 : ω ∉ K1 := fun h => Set.disjoint_left.1 dK h hk
          simp [hf1, hf2, hk, hk1, hnA]
  · have r1 : rho μ hs X1 = a * hs (μ.real (F1 ∪ K1)) + b * hs (μ.real F1) :=
      rho_two_level (E1 := F1 ∪ K1) (E2 := F1) hs_weight ha hb
        (fun ω h => by simp [X1, h]) (fun ω h h' => by simp [X1, h, h'])
        (fun ω h => by simp [X1, h, show ω ∉ F1 from fun h' => h (Or.inl h')]) subset_union_left
    have r2 : rho μ hs X2 = a * hs (μ.real (F2 ∪ K2)) + b * hs (μ.real F2) :=
      rho_two_level (E1 := F2 ∪ K2) (E2 := F2) hs_weight ha hb
        (fun ω h => by simp [X2, h]) (fun ω h h' => by simp [X2, h, h'])
        (fun ω h => by simp [X2, h, show ω ∉ F2 from fun h' => h (Or.inl h')]) subset_union_left
    rw [r1, r2, measureReal_union dFK1 mK1, measureReal_union dFK2 mK2, pF1, pF2, pK1, pK2]
    have hh : hs (1/2) = 3/8 := by norm_num [hs]
    have e1 : min p (1/2) + (1/2 - min p (1/2)) = 1/2 := by ring
    have e2 : p - min p (1/2) + (1/2 - (p - min p (1/2))) = 1/2 := by ring
    rw [e1, e2, hh, c_attained hp0 hp1]
    ring

/-- the identity for two-valued `X` (given enough randomness to split `A` and `A^c`) -/
theorem identity {A F1 F2 K1 K2 : Set Ω} (mA : MeasurableSet A) (mF1 : MeasurableSet F1)
    (mF2 : MeasurableSet F2) (mK1 : MeasurableSet K1) (mK2 : MeasurableSet K2)
    (hA : A = F1 ∪ F2) (hAc : Aᶜ = K1 ∪ K2) (dF : Disjoint F1 F2) (dK : Disjoint K1 K2)
    (pF1 : μ.real F1 = min (μ.real A) (1/2)) (pF2 : μ.real F2 = μ.real A - min (μ.real A) (1/2))
    (pK1 : μ.real K1 = 1/2 - min (μ.real A) (1/2))
    (pK2 : μ.real K2 = 1/2 - (μ.real A - min (μ.real A) (1/2)))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsLeast {v | ∃ X1 X2 : Ω → ℝ, Measurable X1 ∧ Measurable X2 ∧ (∀ ω, 0 ≤ X1 ω) ∧
      (∀ ω, 0 ≤ X2 ω) ∧ (∀ ω, X1 ω + X2 ω = a + A.indicator (fun _ => b) ω) ∧
      v = rho μ hs X1 + rho μ hs X2}
      (rho μ (box2 hs) (fun ω => a + A.indicator (fun _ => b) ω)) := by
  rw [rho_g mA ha hb]
  refine ⟨?_, ?_⟩
  · obtain ⟨X1, X2, h1, h2, h3, h4, h5, h6⟩ :=
      attained mF1 mF2 mK1 mK2 hA hAc dF dK pF1 pF2 pK1 pK2 ha hb
    exact ⟨X1, X2, h1, h2, h3, h4, h5, h6.symm⟩
  · rintro v ⟨X1, X2, h1, h2, h3, h4, h5, rfl⟩
    exact lower mA ha hb h1 h2 h3 h4 h5

end EqLayerCexTwo

#print axioms EqLayerCexTwo.g_closed
#print axioms EqLayerCexTwo.lower
#print axioms EqLayerCexTwo.rho_g
#print axioms EqLayerCexTwo.attained
#print axioms EqLayerCexTwo.identity
