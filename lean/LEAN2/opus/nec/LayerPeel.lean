/-
eq:layer:main, file LayerPeel (opus/layer): Lemma eqP:layer:peel and the integer-allocation lower
bound HInt (proof of Theorem eq:layer:main (i), first sentence: "For integer X ≤ L ... induct on L
with Lemma eqP:layer:peel: C(X1,X2) ≥ Σ_m g(P(X ≥ m)) = ρ_g(X)").

Integer-valued variables are represented by ℕ-valued measurable functions `N : Ω → ℕ` (the real
variable is `fun ω => (N ω : ℝ)`); `rho_nat` is the document's formula ρ_h(Z) = Σ_{k≥1} h(P(Z ≥ k))
(written Σ_{k<L} h(P(Z > k))).

* `peel_abstract` : the downward induction of the peel proof (on reals: lo_r, hi_r), from Lemma
  eqP:layer:qc (`qc_incr`), as in the proof text.
* `peel_C1`       : Lemma eqP:layer:peel under (C1) P(X1=0, X2≥2) ≤ P(X1≥1, X2=0), with the
  document's Y1 = X1 - 1{X1≥1}, Y2 = X2 - 1{X1=0, X2≥1}, and the facts (F1)-(F4).
* `peel`          : Lemma eqP:layer:peel (relabelling when (C1) fails).
* `hint_nat`      : ρ_g(N1+N2) ≤ ρ_h(N1) + ρ_h(N2) for integer allocations of an integer X ≤ L.
* `HInt`          : the same in the form used by LayerLimit (real variables with values in {0..L}).
Hypotheses on h: monotone on [0,1], h(0)=0, convex on [0,t0], concave on [t0,1] (t0 ∈ [0,1]).
Continuity is not used in this part.
-/
import LayerShape
import LayerRoundB

open MeasureTheory Set EqBase EqLayerRoundA

namespace LayerOpus

/-! ## The abstract induction -/

theorem peel_abstract {h : ℝ → ℝ} (h0 : h 0 = 0)
    (hqc : ∀ m l w r : ℝ, 0 ≤ m → 0 ≤ l → l ≤ w → w ≤ r → r + m ≤ 1 →
      min (h (l + m) - h l) (h (r + m) - h r) ≤ h (w + m) - h w)
    (L : ℕ) (a : ℝ) (mu wk : ℕ → ℝ) (ha : 0 ≤ a) (hmu : ∀ k, 0 ≤ mu k)
    (hF1 : ∀ k < L, ∑ i ∈ Finset.Ico (k + 1) L, mu i ≤ wk k) (hF2 : ∀ k < L, wk k ≤ a)
    (htot : a + ∑ i ∈ Finset.range L, mu i ≤ 1) :
    ∃ lo hi : ℝ, 0 ≤ lo ∧ 0 ≤ hi ∧ lo + hi = a + ∑ i ∈ Finset.range L, mu i ∧
      h lo + h hi ≤ h a + ∑ k ∈ Finset.range L, (h (wk k + mu k) - h (wk k)) := by
  have hT : ∀ r, ∑ i ∈ Finset.Ico r L, mu i ≤ ∑ i ∈ Finset.range L, mu i := by
    intro r
    rw [Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => by simp only [Finset.mem_Ico] at hi ⊢; omega) (fun i _ _ => hmu i)
  have key : ∀ n, n ≤ L → ∃ lo hi : ℝ, 0 ≤ lo ∧ lo ≤ ∑ i ∈ Finset.Ico (L - n) L, mu i ∧ a ≤ hi ∧
      lo + hi = a + ∑ i ∈ Finset.Ico (L - n) L, mu i ∧
      h lo + h hi ≤ h a + ∑ k ∈ Finset.Ico (L - n) L, (h (wk k + mu k) - h (wk k)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨0, a, le_rfl, by simp, le_rfl, by simp, by simp [h0]⟩
    | succ n ih =>
      intro hn
      obtain ⟨lo, hi, hlo, hloT, hahi, hsum, hcost⟩ := ih (by omega)
      set k := L - (n + 1) with hk
      have hkL : k < L := by omega
      have hk1 : L - n = k + 1 := by omega
      rw [hk1] at hloT hsum hcost
      have hsplit : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.Ico k L, f i = f k + ∑ i ∈ Finset.Ico (k + 1) L, f i :=
        fun f => Finset.sum_eq_sum_Ico_succ_bot hkL f
      rw [hsplit, hsplit]
      have hlw : lo ≤ wk k := hloT.trans (hF1 k hkL)
      have hwr : wk k ≤ hi := (hF2 k hkL).trans hahi
      have hroom : hi + mu k ≤ 1 := by
        have := hT k
        rw [hsplit] at this
        linarith
      have hq := hqc (mu k) lo (wk k) hi (hmu k) hlo hlw hwr hroom
      rcases le_total (h (lo + mu k) - h lo) (h (hi + mu k) - h hi) with hc | hc
      · rw [min_eq_left hc] at hq
        refine ⟨lo + mu k, hi, by linarith [hmu k], by linarith, hahi, by linarith, ?_⟩
        linarith
      · rw [min_eq_right hc] at hq
        refine ⟨lo, hi + mu k, hlo, by linarith [hmu k], by linarith [hmu k], by linarith, ?_⟩
        linarith
  obtain ⟨lo, hi, hlo, -, hahi, hsum, hcost⟩ := key L le_rfl
  rw [Nat.sub_self, ← Finset.range_eq_Ico] at hsum hcost
  exact ⟨lo, hi, hlo, ha.trans hahi, hsum, hcost⟩

/-! ## ℕ-valued random variables -/

section nat
variable {Ω : Type*} [MeasurableSpace Ω]

lemma mset2 {N1 N2 : Ω → ℕ} (h1 : Measurable N1) (h2 : Measurable N2) (p : ℕ → ℕ → Prop) :
    MeasurableSet {ω | p (N1 ω) (N2 ω)} := by
  have hm : Measurable (fun ω => (N1 ω, N2 ω)) := h1.prodMk h2
  exact hm (Set.to_countable {q : ℕ × ℕ | p q.1 q.2}).measurableSet

lemma meas2 {N1 N2 : Ω → ℕ} (h1 : Measurable N1) (h2 : Measurable N2) (f : ℕ → ℕ → ℕ) :
    Measurable (fun ω => f (N1 ω) (N2 ω)) :=
  measurable_to_countable' fun n => mset2 h1 h2 (fun a b => f a b = n)

lemma measR {N : Ω → ℕ} (h : Measurable N) : Measurable (fun ω => (N ω : ℝ)) :=
  Measurable.of_discrete.comp h

/-- `ρ_h(N) = Σ_{k<L} h(P(N > k))` for `N ≤ L` -/
lemma rho_nat {μ : Measure Ω} [IsProbabilityMeasure μ] {h : ℝ → ℝ} (hm : MonotoneOn h (Icc 0 1))
    (h0 : h 0 = 0) {L : ℕ} {N : Ω → ℕ} (hN : ∀ ω, N ω ≤ L) :
    rho μ h (fun ω => (N ω : ℝ)) = ∑ k ∈ Finset.range L, h (μ.real {ω | k < N ω}) := by
  rw [rho_step hm h0 (L := L) (fun ω => ⟨N ω, hN ω, rfl⟩)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold surv
  congr 2
  ext ω
  simp only [mem_ofPred_eq, Nat.cast_lt]

end nat

/-! ## Lemma eqP:layer:peel -/

section peel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {h : ℝ → ℝ} {t0 : ℝ}

theorem peel_C1 (ht0 : t0 ∈ Icc (0:ℝ) 1) (hcv : ConvexOn ℝ (Icc 0 t0) h)
    (hcc : ConcaveOn ℝ (Icc t0 1) h) (hm : MonotoneOn h (Icc 0 1)) (h0 : h 0 = 0) {L : ℕ}
    {N1 N2 : Ω → ℕ} (hN1m : Measurable N1) (hN2m : Measurable N2)
    (hN : ∀ ω, N1 ω + N2 ω ≤ L + 1)
    (hC1 : μ.real {ω | N1 ω = 0 ∧ 2 ≤ N2 ω} ≤ μ.real {ω | 1 ≤ N1 ω ∧ N2 ω = 0}) :
    ∃ M1 M2 : Ω → ℕ, Measurable M1 ∧ Measurable M2 ∧ (∀ ω, M1 ω + M2 ω = N1 ω + N2 ω - 1) ∧
      boxn 2 h (μ.real {ω | 0 < N1 ω + N2 ω}) + rho μ h (fun ω => (M1 ω : ℝ)) +
        rho μ h (fun ω => (M2 ω : ℝ)) ≤
      rho μ h (fun ω => (N1 ω : ℝ)) + rho μ h (fun ω => (N2 ω : ℝ)) := by
  have hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x := fun x hx => by
    have := hm ⟨le_rfl, zero_le_one⟩ hx hx.1; rwa [h0] at this
  set M1 : Ω → ℕ := fun ω => N1 ω - 1 with hM1
  set M2 : Ω → ℕ := fun ω => if N1 ω = 0 then N2 ω - 1 else N2 ω with hM2
  have hM1m : Measurable M1 := meas2 hN1m hN2m (fun a _ => a - 1)
  have hM2m : Measurable M2 := meas2 hN1m hN2m (fun a b => if a = 0 then b - 1 else b)
  have hMs : ∀ ω, M1 ω + M2 ω = N1 ω + N2 ω - 1 := by
    intro ω; simp only [hM1, hM2]; split_ifs <;> omega
  have hM1L : ∀ ω, M1 ω ≤ L := fun ω => by have := hN ω; simp only [hM1]; omega
  have hM2L : ∀ ω, M2 ω ≤ L := fun ω => by have := hN ω; simp only [hM2]; split_ifs <;> omega
  have hN1L : ∀ ω, N1 ω ≤ L + 1 := fun ω => by have := hN ω; omega
  have hN2L : ∀ ω, N2 ω ≤ L + 1 := fun ω => by have := hN ω; omega
  have MS := mset2 hN1m hN2m
  -- the document's quantities
  set a := μ.real {ω | 0 < N1 ω} with ha
  set mu : ℕ → ℝ := fun k => μ.real {ω | N1 ω = 0 ∧ N2 ω = k + 1} with hmu
  set wk : ℕ → ℝ := fun k => μ.real {ω | k < M2 ω} with hwk
  -- (e1) P(X2 > k) = w_k + μ_k
  have e1 : ∀ k : ℕ, μ.real {ω | k < N2 ω} = wk k + mu k := by
    intro k
    have hs : {ω | k < N2 ω} = {ω | k < M2 ω} ∪ {ω | N1 ω = 0 ∧ N2 ω = k + 1} := by
      ext ω; simp only [mem_ofPred_eq, mem_union, hM2]; split_ifs <;> omega
    have hd : Disjoint {ω | k < M2 ω} {ω | N1 ω = 0 ∧ N2 ω = k + 1} := by
      rw [Set.disjoint_left]; intro ω h1 h2
      simp only [mem_ofPred_eq, hM2] at h1 h2; split_ifs at h1 <;> omega
    rw [hs, measureReal_union hd (MS (fun a b => a = 0 ∧ b = k + 1))]
  -- (e2) P(Y1 > k) = P(X1 > k+1)
  have e2 : ∀ k : ℕ, μ.real {ω | k < M1 ω} = μ.real {ω | k + 1 < N1 ω} := by
    intro k; congr 1; ext ω; simp only [mem_ofPred_eq, hM1]; omega
  -- tail sums of μ_k
  have hTail : ∀ d, d ≤ L + 1 →
      ∑ i ∈ Finset.Ico (L + 1 - d) (L + 1), mu i = μ.real {ω | N1 ω = 0 ∧ L + 1 - d < N2 ω} := by
    intro d
    induction d with
    | zero =>
      intro _
      have : {ω | N1 ω = 0 ∧ L + 1 < N2 ω} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; have := hN2L ω; omega
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, this, measureReal_empty]
    | succ d ih =>
      intro hd
      have hlt : L + 1 - (d + 1) < L + 1 := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt, show L + 1 - (d + 1) + 1 = L + 1 - d by omega,
        ih (by omega)]
      have hs : {ω | N1 ω = 0 ∧ L + 1 - (d + 1) < N2 ω} =
          {ω | N1 ω = 0 ∧ N2 ω = L + 1 - (d + 1) + 1} ∪ {ω | N1 ω = 0 ∧ L + 1 - d < N2 ω} := by
        ext ω; simp only [mem_ofPred_eq, mem_union]; omega
      have hd' : Disjoint {ω | N1 ω = 0 ∧ N2 ω = L + 1 - (d + 1) + 1}
          {ω | N1 ω = 0 ∧ L + 1 - d < N2 ω} := by
        rw [Set.disjoint_left]; intro ω h1 h2; simp only [mem_ofPred_eq] at h1 h2; omega
      rw [hs, measureReal_union hd' (MS (fun a b => a = 0 ∧ L + 1 - d < b))]
  have hT : ∀ j, j ≤ L + 1 → ∑ i ∈ Finset.Ico j (L + 1), mu i = μ.real {ω | N1 ω = 0 ∧ j < N2 ω} := by
    intro j hj
    have := hTail (L + 1 - j) (by omega)
    rwa [show L + 1 - (L + 1 - j) = j by omega] at this
  -- (F1)
  have hF1 : ∀ k < L + 1, ∑ i ∈ Finset.Ico (k + 1) (L + 1), mu i ≤ wk k := by
    intro k hk
    rw [hT (k + 1) (by omega)]
    exact measureReal_mono (fun ω hω => by
      simp only [mem_ofPred_eq, hM2] at hω ⊢; split_ifs <;> omega)
  -- (F2)+(F3)
  have hw0 : wk 0 ≤ a := by
    have hs1 : {ω | 0 < M2 ω} = {ω | 1 ≤ N1 ω ∧ 1 ≤ N2 ω} ∪ {ω | N1 ω = 0 ∧ 2 ≤ N2 ω} := by
      ext ω; simp only [mem_ofPred_eq, mem_union, hM2]; split_ifs <;> omega
    have hd1 : Disjoint {ω | 1 ≤ N1 ω ∧ 1 ≤ N2 ω} {ω | N1 ω = 0 ∧ 2 ≤ N2 ω} := by
      rw [Set.disjoint_left]; intro ω h1 h2; simp only [mem_ofPred_eq] at h1 h2; omega
    have hs2 : {ω | 0 < N1 ω} = {ω | 1 ≤ N1 ω ∧ 1 ≤ N2 ω} ∪ {ω | 1 ≤ N1 ω ∧ N2 ω = 0} := by
      ext ω; simp only [mem_ofPred_eq, mem_union]; omega
    have hd2 : Disjoint {ω | 1 ≤ N1 ω ∧ 1 ≤ N2 ω} {ω | 1 ≤ N1 ω ∧ N2 ω = 0} := by
      rw [Set.disjoint_left]; intro ω h1 h2; simp only [mem_ofPred_eq] at h1 h2; omega
    simp only [hwk, ha]
    rw [show {ω | ((0:ℕ):ℕ) < M2 ω} = {ω | 0 < M2 ω} from rfl, hs1, hs2,
      measureReal_union hd1 (MS (fun a b => a = 0 ∧ 2 ≤ b)),
      measureReal_union hd2 (MS (fun a b => 1 ≤ a ∧ b = 0))]
    linarith
  have hF2 : ∀ k < L + 1, wk k ≤ a := by
    intro k _
    refine le_trans (measureReal_mono (fun ω (hω : k < M2 ω) => (show 0 < M2 ω by omega))) hw0
  -- (F4)
  have hF4 : a + ∑ i ∈ Finset.range (L + 1), mu i = μ.real {ω | 0 < N1 ω + N2 ω} := by
    rw [Finset.range_eq_Ico, hT 0 (by omega)]
    have hs : {ω | 0 < N1 ω + N2 ω} = {ω | 0 < N1 ω} ∪ {ω | N1 ω = 0 ∧ 0 < N2 ω} := by
      ext ω; simp only [mem_ofPred_eq, mem_union]; omega
    have hd : Disjoint {ω | 0 < N1 ω} {ω | N1 ω = 0 ∧ 0 < N2 ω} := by
      rw [Set.disjoint_left]; intro ω h1 h2; simp only [mem_ofPred_eq] at h1 h2; omega
    rw [hs, measureReal_union hd (MS (fun a b => a = 0 ∧ 0 < b))]
  have hp1 : μ.real {ω | 0 < N1 ω + N2 ω} ≤ 1 := measureReal_le_one
  -- the induction
  have hqc := fun m l w r hm' hl hlw hwr hr => qc_incr (h := h) ht0 hcv hcc (m := m) (l := l) (w := w)
    (r := r) hm' hl hlw hwr hr
  obtain ⟨lo, hi, hlo, hhi, hsum, hcost⟩ := peel_abstract h0 hqc (L + 1) a mu wk measureReal_nonneg
    (fun k => measureReal_nonneg) hF1 hF2 (by rw [hF4]; exact hp1)
  rw [hF4] at hsum
  have hg : boxn 2 h (μ.real {ω | 0 < N1 ω + N2 ω}) ≤ h lo + h hi := by
    rw [← hsum]
    exact box2_le hnn ⟨hlo, by linarith⟩ ⟨hhi, by linarith⟩
  -- the costs
  have c1 : rho μ h (fun ω => (N1 ω : ℝ)) = h a + ∑ k ∈ Finset.range L, h (μ.real {ω | k + 1 < N1 ω}) := by
    rw [rho_nat hm h0 hN1L, Finset.sum_range_succ']
    simp only [ha]; ring
  have c1' : rho μ h (fun ω => (M1 ω : ℝ)) = ∑ k ∈ Finset.range L, h (μ.real {ω | k + 1 < N1 ω}) := by
    rw [rho_nat hm h0 hM1L]
    exact Finset.sum_congr rfl (fun k _ => by rw [e2])
  have c2 : rho μ h (fun ω => (N2 ω : ℝ)) = ∑ k ∈ Finset.range (L + 1), h (wk k + mu k) := by
    rw [rho_nat hm h0 hN2L]
    exact Finset.sum_congr rfl (fun k _ => by rw [e1])
  have hwL : wk L = 0 := by
    simp only [hwk]
    have : {ω | L < M2 ω} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; have := hM2L ω; omega
    rw [this]; simp
  have c2' : rho μ h (fun ω => (M2 ω : ℝ)) = ∑ k ∈ Finset.range (L + 1), h (wk k) := by
    rw [rho_nat hm h0 hM2L, Finset.sum_range_succ, hwL, h0, add_zero]
  refine ⟨M1, M2, hM1m, hM2m, hMs, ?_⟩
  rw [c1, c1', c2, c2']
  rw [Finset.sum_sub_distrib] at hcost
  linarith

/-- **Lemma eqP:layer:peel**: an integer allocation `(N1,N2)` of `X = N1+N2 ≤ L+1` costs at least
`g(P(X ≥ 1))` plus the cost of an integer allocation `(M1,M2)` of `(X-1)^+`. -/
theorem peel (ht0 : t0 ∈ Icc (0:ℝ) 1) (hcv : ConvexOn ℝ (Icc 0 t0) h)
    (hcc : ConcaveOn ℝ (Icc t0 1) h) (hm : MonotoneOn h (Icc 0 1)) (h0 : h 0 = 0) {L : ℕ}
    {N1 N2 : Ω → ℕ} (hN1m : Measurable N1) (hN2m : Measurable N2)
    (hN : ∀ ω, N1 ω + N2 ω ≤ L + 1) :
    ∃ M1 M2 : Ω → ℕ, Measurable M1 ∧ Measurable M2 ∧ (∀ ω, M1 ω + M2 ω = N1 ω + N2 ω - 1) ∧
      boxn 2 h (μ.real {ω | 0 < N1 ω + N2 ω}) + rho μ h (fun ω => (M1 ω : ℝ)) +
        rho μ h (fun ω => (M2 ω : ℝ)) ≤
      rho μ h (fun ω => (N1 ω : ℝ)) + rho μ h (fun ω => (N2 ω : ℝ)) := by
  by_cases hC1 : μ.real {ω | N1 ω = 0 ∧ 2 ≤ N2 ω} ≤ μ.real {ω | 1 ≤ N1 ω ∧ N2 ω = 0}
  · exact peel_C1 ht0 hcv hcc hm h0 hN1m hN2m hN hC1
  · -- (C1) fails, so (C2) holds: relabel the agents
    push Not at hC1
    have hC2 : μ.real {ω | N2 ω = 0 ∧ 2 ≤ N1 ω} ≤ μ.real {ω | 1 ≤ N2 ω ∧ N1 ω = 0} := by
      have i1 : μ.real {ω | N2 ω = 0 ∧ 2 ≤ N1 ω} ≤ μ.real {ω | 1 ≤ N1 ω ∧ N2 ω = 0} :=
        measureReal_mono (fun ω hω => by simp only [mem_ofPred_eq] at hω ⊢; omega)
      have i2 : μ.real {ω | N1 ω = 0 ∧ 2 ≤ N2 ω} ≤ μ.real {ω | 1 ≤ N2 ω ∧ N1 ω = 0} :=
        measureReal_mono (fun ω hω => by simp only [mem_ofPred_eq] at hω ⊢; omega)
      linarith
    obtain ⟨M1, M2, h1, h2, hs, hc⟩ :=
      peel_C1 (μ := μ) (L := L) ht0 hcv hcc hm h0 hN2m hN1m (fun ω => by have := hN ω; omega) hC2
    refine ⟨M2, M1, h2, h1, fun ω => by have := hs ω; omega, ?_⟩
    have e : {ω | 0 < N2 ω + N1 ω} = {ω | 0 < N1 ω + N2 ω} := by
      ext ω; simp only [mem_ofPred_eq]; omega
    rw [e] at hc
    linarith

/-- **Integer case of (i)**: `ρ_g(N1+N2) ≤ ρ_h(N1) + ρ_h(N2)` for every integer allocation of an
integer-valued `X ≤ L` (induction on `L` with `peel`). -/
theorem hint_nat (ht0 : t0 ∈ Icc (0:ℝ) 1) (hcv : ConvexOn ℝ (Icc 0 t0) h)
    (hcc : ConcaveOn ℝ (Icc t0 1) h) (hm : MonotoneOn h (Icc 0 1)) (h0 : h 0 = 0) :
    ∀ (L : ℕ) (N1 N2 : Ω → ℕ), Measurable N1 → Measurable N2 → (∀ ω, N1 ω + N2 ω ≤ L) →
      rho μ (boxn 2 h) (fun ω => ((N1 ω + N2 ω : ℕ) : ℝ)) ≤
        rho μ h (fun ω => (N1 ω : ℝ)) + rho μ h (fun ω => (N2 ω : ℝ)) := by
  have hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ h x := fun x hx => by
    have := hm ⟨le_rfl, zero_le_one⟩ hx hx.1; rwa [h0] at this
  have hgm := box2_mono hm hnn
  have hg0 := box2_zero hnn h0
  intro L
  induction L with
  | zero =>
    intro N1 N2 _ _ hN
    rw [rho_nat hgm hg0 (L := 0) (fun ω => hN ω), rho_nat hm h0 (L := 0)
      (fun ω => by have := hN ω; omega), rho_nat hm h0 (L := 0) (fun ω => by have := hN ω; omega)]
    simp
  | succ L ih =>
    intro N1 N2 hN1m hN2m hN
    obtain ⟨M1, M2, hM1m, hM2m, hMs, hc⟩ := peel (μ := μ) ht0 hcv hcc hm h0 hN1m hN2m hN
    have hML : ∀ ω, M1 ω + M2 ω ≤ L := fun ω => by have := hN ω; have := hMs ω; omega
    have hih := ih M1 M2 hM1m hM2m hML
    have eg : rho μ (boxn 2 h) (fun ω => ((N1 ω + N2 ω : ℕ) : ℝ)) =
        boxn 2 h (μ.real {ω | 0 < N1 ω + N2 ω}) +
          rho μ (boxn 2 h) (fun ω => ((M1 ω + M2 ω : ℕ) : ℝ)) := by
      rw [rho_nat hgm hg0 (L := L + 1) hN, rho_nat hgm hg0 (L := L) hML, Finset.sum_range_succ']
      have : ∀ k : ℕ, μ.real {ω | k + 1 < N1 ω + N2 ω} = μ.real {ω | k < M1 ω + M2 ω} := by
        intro k; congr 1; ext ω; simp only [mem_ofPred_eq]; have := hMs ω; omega
      simp only [this]; ring
    rw [eg]
    linarith

/-- **HInt** in the form of LayerLimit: `ρ_g(Z) ≤ ρ_h(Y1) + ρ_h(Y2)` for `Z` with values in `{0..L}`
and every allocation `(Y1,Y2)` of `Z` with values in `{0..L}`. -/
theorem HInt (ht0 : t0 ∈ Icc (0:ℝ) 1) (hcv : ConvexOn ℝ (Icc 0 t0) h)
    (hcc : ConcaveOn ℝ (Icc t0 1) h) (hm : MonotoneOn h (Icc 0 1)) (h0 : h 0 = 0) :
    ∀ (L : ℕ) (Z Y1 Y2 : Ω → ℝ), IntBdd L Z → IsAlloc Z ![Y1, Y2] → IntBdd L Y1 →
      IntBdd L Y2 → rho μ (boxn 2 h) Z ≤ rho μ h Y1 + rho μ h Y2 := by
  intro L Z Y1 Y2 hZ hal hY1 hY2
  obtain ⟨hmeas, -, hsum⟩ := hal
  have hs : ∀ ω, Y1 ω + Y2 ω = Z ω := fun ω => by
    have := hsum ω; simpa [Fin.sum_univ_two] using this
  choose N1 hN1L hN1 using hY1
  choose N2 hN2L hN2 using hY2
  have hm1 : Measurable Y1 := hmeas 0
  have hm2 : Measurable Y2 := hmeas 1
  have hN1m : Measurable N1 := measurable_to_countable' fun n => by
    have : N1 ⁻¹' {n} = Y1 ⁻¹' {(n : ℝ)} := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, hN1 ω, Nat.cast_inj]
    rw [this]; exact hm1 (measurableSet_singleton _)
  have hN2m : Measurable N2 := measurable_to_countable' fun n => by
    have : N2 ⁻¹' {n} = Y2 ⁻¹' {(n : ℝ)} := by
      ext ω; simp only [mem_preimage, mem_singleton_iff, hN2 ω, Nat.cast_inj]
    rw [this]; exact hm2 (measurableSet_singleton _)
  have hZN : ∀ ω, Z ω = ((N1 ω + N2 ω : ℕ) : ℝ) := fun ω => by
    rw [← hs ω, hN1 ω, hN2 ω]; push_cast; ring
  have hNL : ∀ ω, N1 ω + N2 ω ≤ L := fun ω => by
    obtain ⟨n, hn, e⟩ := hZ ω
    rw [hZN ω] at e
    have : N1 ω + N2 ω = n := by exact_mod_cast e
    omega
  have eZ : Z = fun ω => ((N1 ω + N2 ω : ℕ) : ℝ) := funext hZN
  have eY1 : Y1 = fun ω => (N1 ω : ℝ) := funext hN1
  have eY2 : Y2 = fun ω => (N2 ω : ℝ) := funext hN2
  rw [eZ, eY1, eY2]
  exact hint_nat ht0 hcv hcc hm h0 L N1 N2 hN1m hN2m hNL

end peel

end LayerOpus
