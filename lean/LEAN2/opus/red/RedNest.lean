/-
eq:ups:red (opus/red): utility of nested payoffs and realisation of slot data on a space with a
uniform random variable (assumption ER).

* `rho_add_top`  : adding `θ 1_E` on a set where `Y` is at its maximum `M` adds `θ w(P E)`
* `rho_nested`   : Lemma "affine and nested payoffs" (b) of eq.tex for any finite family of
                   pairwise comparable events: `ρ_w(Σ θ_k 1_{E_k}) = Σ θ_k w(P E_k)`
* `realise`      : valid slot data are realised by an allocation of the constant 1 whose utility
                   vector is `util w b θ s`
* `jackpot_realise` : the jackpot with winning probabilities `p ∈ Δ_n` exists and has utility `ŵ(p)`
-/
import RedBase

open MeasureTheory Set Filter Topology

namespace EqUpsRedOpus
open EqBase

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : ℝ → ℝ}

lemma integral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

theorem rho_add_top [IsProbabilityMeasure μ] (hw : IsWeight w) {Y : Ω → ℝ} {M θ : ℝ}
    (hM : 0 ≤ M) (hθ : 0 ≤ θ) (hY : ∀ ω, Y ω ≤ M) {E : Set Ω} (hE : ∀ ω ∈ E, Y ω = M) :
    rho μ w (fun ω => Y ω + θ * E.indicator (fun _ => (1:ℝ)) ω) =
      rho μ w Y + θ * w (μ.real E) := by
  set Z : Ω → ℝ := fun ω => Y ω + θ * E.indicator (fun _ => (1:ℝ)) ω with hZ
  have hZin : ∀ ω ∈ E, Z ω = M + θ := by
    intro ω h; simp only [hZ, Set.indicator_of_mem h, mul_one, hE ω h]
  have hZout : ∀ ω ∉ E, Z ω = Y ω := by
    intro ω h; simp only [hZ, Set.indicator_of_notMem h, mul_zero, add_zero]
  have hZb : ∀ ω, Z ω ≤ M + θ := by
    intro ω
    by_cases h : ω ∈ E
    · rw [hZin ω h]
    · rw [hZout ω h]; linarith [hY ω]
  rw [rho_eq_interval hw.zero (by linarith) hZb, rho_eq_interval hw.zero hM hY]
  have hint := fun a b => (wsurv_antitone (μ := μ) hw Z).intervalIntegrable (μ := volume)
    (a := a) (b := b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 M) (hint M (M + θ))]
  have e1 : ∫ t in (0:ℝ)..M, w (surv μ Z t) = ∫ t in (0:ℝ)..M, w (surv μ Y t) := by
    refine integral_congr_Ioo hM (fun t ht => ?_)
    have hs : {ω | t < Z ω} = {ω | t < Y ω} := by
      ext ω
      simp only [mem_setOf_eq]
      by_cases h : ω ∈ E
      · rw [hZin ω h, hE ω h]
        exact ⟨fun _ => ht.2, fun _ => by linarith [ht.2]⟩
      · rw [hZout ω h]
    show w (μ.real {ω | t < Z ω}) = w (μ.real {ω | t < Y ω})
    rw [hs]
  have e2 : ∫ t in M..(M + θ), w (surv μ Z t) = (M + θ - M) * w (μ.real E) := by
    refine integral_eq_const_on_Ioo (by linarith) (fun t ht => ?_)
    have hs : {ω | t < Z ω} = E := by
      ext ω
      simp only [mem_setOf_eq]
      by_cases h : ω ∈ E
      · rw [hZin ω h]
        exact ⟨fun _ => h, fun _ => ht.2⟩
      · rw [hZout ω h]
        exact ⟨fun h' => absurd h' (by linarith [hY ω, ht.1]), fun h' => absurd h' h⟩
    show w (μ.real {ω | t < Z ω}) = w (μ.real E)
    rw [hs]
  rw [e1, e2]; ring

/-- utility of a nonnegative combination of pairwise comparable events (finset version) -/
theorem rho_nested_finset [IsProbabilityMeasure μ] (hw : IsWeight w) {K : ℕ} (θ : Fin K → ℝ)
    (hθ : ∀ k, 0 ≤ θ k) (E : Fin K → Set Ω) (hE : ∀ k k', E k ⊆ E k' ∨ E k' ⊆ E k) :
    ∀ S : Finset (Fin K),
      rho μ w (fun ω => ∑ k ∈ S, θ k * (E k).indicator (fun _ => (1:ℝ)) ω) =
        ∑ k ∈ S, θ k * w (μ.real (E k)) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp only [Finset.sum_empty]
      exact rho_const hw le_rfl
    · obtain ⟨F, hF⟩ := Finset.exists_minimal (hS.image E)
      obtain ⟨m, hmS, hmF⟩ := Finset.mem_image.1 hF.1
      have hmin : ∀ k ∈ S, E m ⊆ E k := by
        intro k hk
        rcases hE m k with h | h
        · exact h
        · rw [hmF]
          exact hF.2 (Finset.mem_image_of_mem E hk) (by rw [← hmF]; exact h)
      set M := ∑ k ∈ S.erase m, θ k with hMdef
      have hM : 0 ≤ M := Finset.sum_nonneg (fun k _ => hθ k)
      have hind : ∀ k ω, (E k).indicator (fun _ => (1:ℝ)) ω ≤ 1 := by
        intro k ω
        by_cases h : ω ∈ E k <;> simp [h]
      have hsplit : (fun ω => ∑ k ∈ S, θ k * (E k).indicator (fun _ => (1:ℝ)) ω) =
          fun ω => (∑ k ∈ S.erase m, θ k * (E k).indicator (fun _ => (1:ℝ)) ω) +
            θ m * (E m).indicator (fun _ => (1:ℝ)) ω := by
        funext ω
        exact (Finset.sum_erase_add _ _ hmS).symm
      rw [hsplit]
      rw [rho_add_top hw (M := M) hM (hθ m)]
      · rw [ih (S.erase m) (Finset.erase_ssubset hmS), ← Finset.sum_erase_add _ _ hmS]
      · intro ω
        exact Finset.sum_le_sum (fun k _ => by
          have := hind k ω
          nlinarith [hθ k])
      · intro ω hω
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [Set.indicator_of_mem (hmin k (Finset.mem_of_mem_erase hk) hω), mul_one]

theorem rho_nested [IsProbabilityMeasure μ] (hw : IsWeight w) {K : ℕ} (θ : Fin K → ℝ)
    (hθ : ∀ k, 0 ≤ θ k) (E : Fin K → Set Ω) (hE : ∀ k k', E k ⊆ E k' ∨ E k' ⊆ E k) :
    rho μ w (fun ω => ∑ k, θ k * (E k).indicator (fun _ => (1:ℝ)) ω) =
      ∑ k, θ k * w (μ.real (E k)) :=
  rho_nested_finset hw θ hθ E hE Finset.univ

/-! ## Slots -/

/-- left end of the slot of agent `i`: `Σ_{j<i} G_j` -/
noncomputable def cumG {n : ℕ} (G : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), G j

lemma cumG_nonneg {n : ℕ} {G : Fin n → ℝ} (hG : ∀ i, 0 ≤ G i) (i : Fin n) : 0 ≤ cumG G i :=
  Finset.sum_nonneg (fun j _ => hG j)

lemma cumG_add_le {n : ℕ} {G : Fin n → ℝ} (hG : ∀ i, 0 ≤ G i) {i j : Fin n} (hij : i < j) :
    cumG G i + G i ≤ cumG G j := by
  unfold cumG
  have hnot : i ∉ Finset.univ.filter (fun l : Fin n => l < i) := by simp
  rw [add_comm, ← Finset.sum_insert hnot]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => hG l)
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  rcases hl with rfl | hl
  · exact hij
  · exact hl.trans hij

lemma cumG_add_le_sum {n : ℕ} {G : Fin n → ℝ} (hG : ∀ i, 0 ≤ G i) (i : Fin n) :
    cumG G i + G i ≤ ∑ j, G j := by
  unfold cumG
  have hnot : i ∉ Finset.univ.filter (fun l : Fin n => l < i) := by simp
  rw [add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => hG l)

/-- the event `{U ∈ [cumG_i, cumG_i + r)}` -/
def slotSet {n : ℕ} (U : Ω → ℝ) (G : Fin n → ℝ) (r : ℝ) (i : Fin n) : Set Ω :=
  U ⁻¹' Ico (cumG G i) (cumG G i + r)

lemma slotSet_mono {n : ℕ} (U : Ω → ℝ) (G : Fin n → ℝ) {r r' : ℝ} (h : r ≤ r') (i : Fin n) :
    slotSet U G r i ⊆ slotSet U G r' i := by
  intro ω hω
  simp only [slotSet, mem_preimage, mem_Ico] at hω ⊢
  exact ⟨hω.1, by linarith [hω.2]⟩

lemma slotSet_disj {n : ℕ} (U : Ω → ℝ) {G : Fin n → ℝ} (hG : ∀ i, 0 ≤ G i) {i j : Fin n}
    (hij : i ≠ j) {r r' : ℝ} (hr : r ≤ G i) (hr' : r' ≤ G j) :
    Disjoint (slotSet U G r i) (slotSet U G r' j) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  simp only [slotSet, mem_preimage, mem_Ico] at h1 h2
  rcases lt_or_gt_of_ne hij with h | h
  · have := cumG_add_le hG h; linarith [h1.2, h2.1]
  · have := cumG_add_le hG h; linarith [h2.2, h1.1]

lemma slotSet_meas {n : ℕ} {U : Ω → ℝ} (hU : Measurable U) (G : Fin n → ℝ) (r : ℝ) (i : Fin n) :
    MeasurableSet (slotSet U G r i) := hU measurableSet_Ico

/-- the set of agent `i` in layer `k` -/
def layerSet {K n : ℕ} (U : Ω → ℝ) (b : Fin K → Fin n) (s : Fin K → Fin n → ℝ)
    (G : Fin n → ℝ) (k : Fin K) (i : Fin n) : Set Ω :=
  if i = b k then (⋃ j ∈ Finset.univ.erase (b k), slotSet U G (s k j) j)ᶜ
  else slotSet U G (s k i) i

section realise
variable {K n : ℕ} {b : Fin K → Fin n} {θ : Fin K → ℝ} {s : Fin K → Fin n → ℝ} {G : Fin n → ℝ}

lemma layerSet_meas {U : Ω → ℝ} (hU : Measurable U) (k : Fin K) (i : Fin n) :
    MeasurableSet (layerSet U b s G k i) := by
  unfold layerSet
  split_ifs
  · exact (Finset.measurableSet_biUnion _ (fun j _ => slotSet_meas hU G _ j)).compl
  · exact slotSet_meas hU G _ i

/-- the sets of a layer form a partition: exactly one indicator equals one -/
lemma layer_sum_one (hV : Valid b θ s G) (U : Ω → ℝ) (k : Fin K) (ω : Ω) :
    ∑ i, (layerSet U b s G k i).indicator (fun _ => (1:ℝ)) ω = 1 := by
  obtain ⟨-, -, -, -, hsG, hG0, -, -⟩ := hV
  by_cases hin : ω ∈ ⋃ j ∈ Finset.univ.erase (b k), slotSet U G (s k j) j
  · obtain ⟨j0, hj0, hωj0⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hin
    have hj0b : j0 ≠ b k := Finset.ne_of_mem_erase hj0
    rw [Finset.sum_eq_single j0]
    · simp only [layerSet, if_neg hj0b]
      rw [Set.indicator_of_mem hωj0]
    · intro i _ hij
      rw [Set.indicator_of_notMem]
      unfold layerSet
      split_ifs with hib
      · exact fun h => h hin
      · exact Set.disjoint_left.1 (slotSet_disj U hG0 hij (hsG k i hib) (hsG k j0 hj0b)).symm
          hωj0
    · intro h; exact absurd (Finset.mem_univ j0) h
  · rw [Finset.sum_eq_single (b k)]
    · simp only [layerSet, if_pos rfl]
      rw [Set.indicator_of_mem hin]
    · intro i _ hib
      rw [Set.indicator_of_notMem]
      simp only [layerSet, if_neg hib]
      intro h
      exact hin (Set.mem_biUnion (Finset.mem_erase.2 ⟨hib, Finset.mem_univ i⟩) h)
    · intro h; exact absurd (Finset.mem_univ _) h

/-- for a fixed agent, the sets of the different layers are pairwise comparable -/
lemma layer_chain (hV : Valid b θ s G) (U : Ω → ℝ) (i : Fin n) (k k' : Fin K) :
    layerSet U b s G k i ⊆ layerSet U b s G k' i ∨ layerSet U b s G k' i ⊆ layerSet U b s G k i := by
  obtain ⟨-, -, -, -, hsG, hG0, -, hcmp⟩ := hV
  -- a small set of `i` lies in the slot of `i`, which misses every other agent's small set
  have hslot : ∀ k'', i = b k'' → ∀ r, r ≤ G i → slotSet U G r i ⊆ layerSet U b s G k'' i := by
    intro k'' hik r hr ω hω
    simp only [layerSet, if_pos hik]
    intro h
    obtain ⟨j, hj, hωj⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h
    have hji : j ≠ i := by rw [hik]; exact Finset.ne_of_mem_erase hj
    exact Set.disjoint_left.1 (slotSet_disj U hG0 hji (hsG k'' j (by
      rw [← hik]; exact hji)) hr) hωj hω
  by_cases hk : i = b k <;> by_cases hk' : i = b k'
  · -- both big
    have hbb : b k = b k' := hk.symm.trans hk'
    rcases hcmp k k' hbb with h | h
    · right
      simp only [layerSet, if_pos hk, if_pos hk', ← hbb]
      refine Set.compl_subset_compl.2 (Set.iUnion₂_mono fun j hj => slotSet_mono U G ?_ j)
      exact h j (Finset.ne_of_mem_erase hj)
    · left
      simp only [layerSet, if_pos hk, if_pos hk', ← hbb]
      refine Set.compl_subset_compl.2 (Set.iUnion₂_mono fun j hj => slotSet_mono U G ?_ j)
      exact h j (Finset.ne_of_mem_erase hj)
  · right
    have : layerSet U b s G k' i = slotSet U G (s k' i) i := by simp only [layerSet, if_neg hk']
    rw [this]; exact hslot k hk _ (hsG k' i hk')
  · left
    have : layerSet U b s G k i = slotSet U G (s k i) i := by simp only [layerSet, if_neg hk]
    rw [this]; exact hslot k' hk' _ (hsG k i hk)
  · simp only [layerSet, if_neg hk, if_neg hk']
    rcases le_total (s k i) (s k' i) with h | h
    · left; exact slotSet_mono U G h i
    · right; exact slotSet_mono U G h i

lemma layer_prob [IsProbabilityMeasure μ] {U : Ω → ℝ} (hU : Measurable U)
    (hUlaw : μ.map U = volume.restrict (Icc (0:ℝ) 1)) (hV : Valid b θ s G) (k : Fin K)
    (i : Fin n) : μ.real (layerSet U b s G k i) = Qv b s k i := by
  obtain ⟨-, -, hs0, -, hsG, hG0, hG1, -⟩ := hV
  have hsmall : ∀ j, j ≠ b k → μ.real (slotSet U G (s k j) j) = s k j := by
    intro j hj
    unfold slotSet
    rw [prob_Ico μ hU hUlaw (cumG_nonneg hG0 j) (by linarith [hs0 k j])]
    · ring
    · linarith [hsG k j hj, cumG_add_le_sum hG0 j]
  unfold layerSet Qv
  split_ifs with h
  · rw [measureReal_compl (Finset.measurableSet_biUnion _ (fun j _ => slotSet_meas hU G _ j)),
      measureReal_biUnion_finset, probReal_univ]
    · congr 1
      exact Finset.sum_congr rfl (fun j hj => hsmall j (Finset.ne_of_mem_erase hj))
    · intro j hj j' hj' hjj'
      exact slotSet_disj U hG0 hjj' (hsG k j (Finset.ne_of_mem_erase hj))
        (hsG k j' (Finset.ne_of_mem_erase hj'))
    · exact fun j _ => slotSet_meas hU G _ j
  · exact hsmall i h

/-- valid slot data are realised by an allocation of `1` with utility vector `util w b θ s` -/
theorem realise_explicit [IsProbabilityMeasure μ] (hw : IsWeight w) {U : Ω → ℝ}
    (hU : Measurable U) (hUlaw : μ.map U = volume.restrict (Icc (0:ℝ) 1)) (hV : Valid b θ s G) :
    IsAlloc (fun _ => (1:ℝ))
        (fun i ω => ∑ k, θ k * (layerSet U b s G k i).indicator (fun _ => (1:ℝ)) ω) ∧
      ∀ i, rho μ w (fun ω => ∑ k, θ k * (layerSet U b s G k i).indicator (fun _ => (1:ℝ)) ω) =
        util w b θ s i := by
  have hθ0 := hV.1
  refine ⟨⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩, fun i => ?_⟩
  · exact Finset.measurable_sum _ (fun k _ =>
      (measurable_const.indicator (layerSet_meas hU k i)).const_mul _)
  · exact Finset.sum_nonneg (fun k _ => mul_nonneg (hθ0 k)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) ω))
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp_rw [layer_sum_one hV U, mul_one]
    exact hV.2.1
  · rw [rho_nested hw θ hθ0 (fun k => layerSet U b s G k i) (fun k k' => layer_chain hV U i k k')]
    unfold util
    exact Finset.sum_congr rfl (fun k _ => by rw [layer_prob hU hUlaw hV k i])

theorem realise [IsProbabilityMeasure μ] (hER : ER μ) (hw : IsWeight w) (hV : Valid b θ s G) :
    ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ ∀ i, rho μ w (Y i) = util w b θ s i := by
  obtain ⟨U, hU, hUlaw⟩ := hER
  exact ⟨_, (realise_explicit hw hU hUlaw hV).1, (realise_explicit hw hU hUlaw hV).2⟩

end realise

/-- Jackpot realisation: for `p ∈ Δ_n` there is a jackpot allocation of `1` whose winning events
have probabilities `p i`; its utility vector is `ŵ(p)`. -/
theorem jackpot_realise [IsProbabilityMeasure μ] (hER : ER μ) (hw : IsWeight w) {n : ℕ}
    (hn : 0 < n) {p : Fin n → ℝ} (hp : p ∈ Dn n) :
    ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ IsJackpot μ (fun _ => (1:ℝ)) Y ∧
      ∀ i, rho μ w (Y i) = w (p i) := by
  obtain ⟨U, hU, hUlaw⟩ := hER
  set b0 : Fin n := ⟨0, hn⟩
  set b : Fin 1 → Fin n := fun _ => b0
  set θ : Fin 1 → ℝ := fun _ => 1
  set s : Fin 1 → Fin n → ℝ := fun _ => p
  have hV : Valid b θ s p := by
    refine ⟨fun _ => zero_le_one, by simp [θ], fun _ i => hp.1 i, fun _ i => (Dn_mem_Icc hp i).2,
      fun _ i _ => le_rfl, hp.1, hp.2.le, fun _ _ _ => Or.inl (fun _ _ => le_rfl)⟩
  obtain ⟨hA, hU'⟩ := realise_explicit (w := w) hw hU hUlaw hV
  refine ⟨_, hA, ?_, fun i => ?_⟩
  · refine ⟨fun i => layerSet U b s p 0 i, fun i => layerSet_meas hU 0 i, ?_, ?_, fun i => ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro ω hi hj
      have h1 := layer_sum_one hV U 0 ω
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)] at h1
      rw [Set.indicator_of_mem hi, Set.indicator_of_mem hj] at h1
      have : 0 ≤ ∑ l ∈ (Finset.univ.erase i).erase j,
          (layerSet U b s p 0 l).indicator (fun _ => (1:ℝ)) ω :=
        Finset.sum_nonneg (fun l _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
      linarith
    · ext ω
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_contra hno
      push_neg at hno
      have h1 := layer_sum_one hV U 0 ω
      rw [Finset.sum_eq_zero (fun i _ => Set.indicator_of_notMem (hno i) _)] at h1
      exact zero_ne_one h1
    · refine Filter.Eventually.of_forall (fun ω => ?_)
      simp [θ]
  · rw [hU' i]
    simp [util, θ, s, Qv, b]
    split_ifs with h
    · rw [h]; congr 1; linarith [hp.2]
    · rfl

end EqUpsRedOpus
