
namespace AggExAnte
open LPC.ExAnte Finset

variable {K n : ℕ}

/-- the two-point probability `(P E, P Eᶜ)` induced by the partition `{E, Eᶜ}` -/
def P2 (P : Fin K → ℝ) (E : Finset (Fin K)) : Fin 2 → ℝ := ![Pr P E, Pr P Eᶜ]

/-- lift an allocation on the two cells to an `{E, Eᶜ}`-measurable allocation on `Ω` -/
def lift (E : Finset (Fin K)) (Z : Fin 2 → ℝ) : Fin K → ℝ := fun ω => if ω ∈ E then Z 0 else Z 1

lemma P2_prob {P : Fin K → ℝ} (hP : IsProb P) (E : Finset (Fin K)) : IsProb (P2 P E) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    exacts [(Pr_mem hP E).1, (Pr_mem hP Eᶜ).1]
  · rw [Fin.sum_univ_two]
    show Pr P E + Pr P Eᶜ = 1
    rw [← hP.2]; exact sum_add_sum_compl E P

lemma Vw_lift {P : Fin K → ℝ} (hP : IsProb P) {w : ℝ → ℝ} (hw : IsWeighting w)
    (E : Finset (Fin K)) (Z : Fin 2 → ℝ) : Vw P w (lift E Z) = Vw (P2 P E) w Z := by
  have h2 := P2_prob hP E
  have q0 : Pr (P2 P E) {0} = Pr P E := by simp [Pr, P2]
  have q1 : Pr (P2 P E) {1} = Pr P Eᶜ := by simp [Pr, P2]
  rcases le_total (Z 1) (Z 0) with h | h
  · have e1 : lift E Z = fun ω => if ω ∈ E then Z 0 else Z 1 := rfl
    have e2 : Z = fun i => if i ∈ ({0} : Finset (Fin 2)) then Z 0 else Z 1 := by
      funext i; fin_cases i <;> simp
    conv_rhs => rw [e2]
    rw [e1, Vw_two hP hw E h, Vw_two h2 hw {0} h, q0]
  · have e1 : lift E Z = fun ω => if ω ∈ Eᶜ then Z 1 else Z 0 := by
      funext ω; by_cases hω : ω ∈ E <;> simp [lift, hω]
    have e2 : Z = fun i => if i ∈ ({1} : Finset (Fin 2)) then Z 1 else Z 0 := by
      funext i; fin_cases i <;> simp
    conv_rhs => rw [e2]
    rw [e1, Vw_two hP hw Eᶜ h, Vw_two h2 hw {1} h, q1]

/-- `{E, Eᶜ}`-measurable allocations -/
def Meas2 (E : Finset (Fin K)) (Y : Fin n → Fin K → ℝ) : Prop :=
  ∀ i ω ω', (ω ∈ E ↔ ω' ∈ E) → Y i ω = Y i ω'

lemma Wante_lift {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ} (hw : ∀ i, IsWeighting (w i))
    (E : Finset (Fin K)) (F : (Fin n → ℝ) → ℝ) (Z : Fin n → Fin 2 → ℝ) :
    Wante P w F (fun i => lift E (Z i)) = Wante (P2 P E) w F Z := by
  unfold Wante; congr 1; funext i; exact Vw_lift hP (hw i) E (Z i)

lemma Wpost_lift {P : Fin K → ℝ} (hP : IsProb P) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0)
    (E : Finset (Fin K)) (H : (Fin n → ℝ) → ℝ) (Z : Fin n → Fin 2 → ℝ) :
    Wpost P w0 H (fun i => lift E (Z i)) = Wpost (P2 P E) w0 H Z := by
  unfold Wpost
  rw [← Vw_lift hP hw0 E]
  congr 1; funext ω
  by_cases h : ω ∈ E <;> simp [lift, h]

/-- agg:prop:selfconj, necessity -/
theorem selfconj_nec (hn : 2 ≤ n) {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ}
    (hw : ∀ i, IsWeighting (w i)) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0) {J : Fin n → Set ℝ}
    (hJo : ∀ i, IsOpen (J i)) (hJc : ∀ i, (J i).OrdConnected) (hJne : ∀ i, (J i).Nonempty)
    {F H : (Fin n → ℝ) → ℝ} (hF : StrictMonoEach F J) (E : Finset (Fin K))
    (hE : 0 < w0 (Pr P E) ∧ w0 (Pr P E) < 1)
    (heq : ∀ Y, Alloc J Y → Meas2 E Y → Wante P w F Y = Wpost P w0 H Y) :
    w0 (Pr P E) + w0 (Pr P Eᶜ) = 1 := by
  have h2 := P2_prob hP E
  have q0 : Pr (P2 P E) {0} = Pr P E := by simp [Pr, P2]
  have q1 : Pr (P2 P E) {1} = Pr P Eᶜ := by simp [Pr, P2]
  have hND : ND (P2 P E) w0 := ⟨{0}, by rw [q0]; exact hE⟩
  have H2 : ∀ Z : Fin n → Fin 2 → ℝ, Alloc J Z → AntiPair2 Z →
      Wante (P2 P E) w F Z = Wpost (P2 P E) w0 H Z := by
    intro Z hZ _
    rw [← Wante_lift hP hw E, ← Wpost_lift hP hw0 E]
    refine heq _ (fun i ω => ?_) (fun i ω ω' h => ?_)
    · unfold lift; split_ifs
      exacts [hZ i 0, hZ i 1]
    · simp only [lift, h]
  have := (anti_nec hn h2 hw hw0 hJo hJc hJne hF hND H2).2 {0} {1} (by decide)
  have u : ({0} ∪ {1} : Finset (Fin 2)) = univ := by decide
  have one : Pr (P2 P E) univ = 1 := by rw [← h2.2]; rfl
  rw [u, one, hw0.2.2, q0, q1] at this
  exact this.symm

/-- agg:prop:selfconj, the converse: given the conclusions of Theorem 5a and the equation at `E`,
ex ante = ex post on all `{E, Eᶜ}`-measurable allocations -/
theorem selfconj_suff {P : Fin K → ℝ} (hP : IsProb P) {w : Fin n → ℝ → ℝ}
    (hw : ∀ i, IsWeighting (w i)) {w0 : ℝ → ℝ} (hw0 : IsWeighting w0) {J : Fin n → Set ℝ}
    {F H : (Fin n → ℝ) → ℝ} (hJc : ∀ i, (J i).OrdConnected) (E : Finset (Fin K))
    (hwi : ∀ i A, w i (Pr P A) = w0 (Pr P A))
    (haff : ∃ c0 : ℝ, ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ (∀ y ∈ Box J, F y = c0 + ∑ i, c i * y i) ∧
        (∀ y ∈ Box J, H y = c0 + ∑ i, c i * y i))
    (hsum : w0 (Pr P E) + w0 (Pr P Eᶜ) = 1)
    (Y : Fin n → Fin K → ℝ) (hY : Alloc J Y) (hm : Meas2 E Y) :
    Wante P w F Y = Wpost P w0 H Y := by
  have h2 := P2_prob hP E
  have q0 : Pr (P2 P E) {0} = Pr P E := by simp [Pr, P2]
  have q1 : Pr (P2 P E) {1} = Pr P Eᶜ := by simp [Pr, P2]
  have one : Pr (P2 P E) univ = 1 := by rw [← h2.2]; rfl
  have nil : Pr (P2 P E) ∅ = 0 := by simp [Pr]
  have cells : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = univ := by decide
  have hwi2 : ∀ i A, w i (Pr (P2 P E) A) = w0 (Pr (P2 P E) A) := by
    intro i A
    rcases cells A with rfl | rfl | rfl | rfl
    · rw [nil, (hw i).2.1, hw0.2.1]
    · rw [q0]; exact hwi i E
    · rw [q1]; exact hwi i Eᶜ
    · rw [one, (hw i).2.2, hw0.2.2]
  have hadd : Additive (P2 P E) w0 := by
    intro A C hAC
    have key : ∀ A C : Finset (Fin 2), Disjoint A C → A = ∅ ∨ C = ∅ ∨ (A = {0} ∧ C = {1}) ∨
        (A = {1} ∧ C = {0}) := by decide
    have z : w0 (Pr (P2 P E) ∅) = 0 := by rw [nil, hw0.2.1]
    have u : ({0} ∪ {1} : Finset (Fin 2)) = univ := by decide
    have u' : ({1} ∪ {0} : Finset (Fin 2)) = univ := by decide
    rcases key A C hAC with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, empty_union, z, zero_add]
    · rw [h, union_empty, z, add_zero]
    · rw [h, h', u, one, hw0.2.2, q0, q1, hsum]
    · rw [h, h', u', one, hw0.2.2, q0, q1, add_comm, hsum]
  -- `Y` is a lift
  have pick : ∀ S : Finset (Fin K), ∀ i, (∀ ω ∈ S, ∀ ω' ∈ S, Y i ω = Y i ω') → ∀ d ∈ J i,
      ∃ z ∈ J i, ∀ ω ∈ S, Y i ω = z := by
    intro S i hS d hd
    rcases S.eq_empty_or_nonempty with h | ⟨ω0, h0⟩
    · exact ⟨d, hd, fun ω hω => by simp [h] at hω⟩
    · exact ⟨Y i ω0, hY i ω0, fun ω hω => hS ω hω ω0 h0⟩
  have Kpos := K_pos hP
  have hz : ∀ i, ∃ Z : Fin 2 → ℝ, (∀ c, Z c ∈ J i) ∧ Y i = lift E Z := by
    intro i
    obtain ⟨a, ha, h1⟩ := pick E i (fun ω h ω' h' => hm i ω ω' (iff_of_true h h')) _ (hY i ⟨0, Kpos⟩)
    obtain ⟨b, hb, h2'⟩ := pick Eᶜ i (fun ω h ω' h' => hm i ω ω'
      (iff_of_false (mem_compl.mp h) (mem_compl.mp h'))) _ (hY i ⟨0, Kpos⟩)
    refine ⟨![a, b], fun c => by fin_cases c; exacts [ha, hb], funext fun ω => ?_⟩
    by_cases hω : ω ∈ E
    · simp [lift, hω, h1 ω hω]
    · simp [lift, hω, h2' ω (mem_compl.mpr hω)]
  choose Z hZ hYZ using hz
  have : Y = fun i => lift E (Z i) := funext hYZ
  rw [this, Wante_lift hP hw E, Wpost_lift hP hw0 E]
  obtain ⟨c0, c, -, hFc, hHc⟩ := haff
  exact anti_suff_all h2 hw hw0 hJc hwi2 c0 c hFc hHc hadd Z (fun i k => hZ i k)

/-! ### exact instances: the equation at every event does not give additivity -/

/-- a step at `a` of height `h` -/
noncomputable def stp (a h t : ℝ) : ℝ := if a ≤ t then h else 0

lemma stp_mono (a h : ℝ) (hh : 0 ≤ h) : Monotone (stp a h) := by
  intro x y hxy
  unfold stp
  by_cases hx : a ≤ x
  · rw [if_pos hx, if_pos (le_trans hx hxy)]
  · rw [if_neg hx]; split_ifs
    exacts [hh, le_rfl]

/-- values 0, 1/4 at 1/3, 3/4 at 2/3, 1 at 1 -/
noncomputable def wU (t : ℝ) : ℝ := stp (1/3) (1/4) t + stp (2/3) (1/2) t + stp 1 (1/4) t

/-- values 0, 1/10, 1/5, 2/5, 3/5, 4/5, 9/10, 1 at `k/7`, `k = 0..7` -/
noncomputable def w7 (t : ℝ) : ℝ :=
  stp (1/7) (1/10) t + stp (2/7) (1/10) t + stp (3/7) (1/5) t + stp (4/7) (1/5) t
    + stp (5/7) (1/5) t + stp (6/7) (1/10) t + stp 1 (1/10) t

lemma wU_weighting : IsWeighting wU := by
  refine ⟨?_, by norm_num [wU, stp], by norm_num [wU, stp]⟩
  exact (((stp_mono _ _ (by norm_num)).add (stp_mono _ _ (by norm_num))).add
    (stp_mono _ _ (by norm_num))).monotoneOn _

lemma w7_weighting : IsWeighting w7 := by
  refine ⟨?_, by norm_num [w7, stp], by norm_num [w7, stp]⟩
  exact (((((((stp_mono _ _ (by norm_num)).add (stp_mono _ _ (by norm_num))).add
    (stp_mono _ _ (by norm_num))).add (stp_mono _ _ (by norm_num))).add
    (stp_mono _ _ (by norm_num))).add (stp_mono _ _ (by norm_num))).add
    (stp_mono _ _ (by norm_num))).monotoneOn _

noncomputable def PU : Fin 3 → ℝ := fun _ => 1/3
noncomputable def P7 : Fin 3 → ℝ := ![1/7, 2/7, 4/7]

def Fsum (y : Fin 2 → ℝ) : ℝ := y 0 + y 1

def Yind : Fin 2 → Fin 3 → ℝ := fun i ω => if ω = (![0, 1] : Fin 2 → Fin 3) i then 1 else 0

lemma events3 (E : Finset (Fin 3)) : E = ∅ ∨ E = {0} ∨ E = {1} ∨ E = {2} ∨ E = {0, 1} ∨ E = {0, 2}
    ∨ E = {1, 2} ∨ E = univ := by
  revert E; decide

/-- common conclusion for an instance `(P, w)` with `w(P E) + w(P Eᶜ) = 1` at every event -/
lemma instance_core (P : Fin 3 → ℝ) (hP : IsProb P) (w : ℝ → ℝ) (hw : IsWeighting w)
    (heq : ∀ E, w (Pr P E) + w (Pr P Eᶜ) = 1)
    (hne : w (Pr P {0}) + w (Pr P {1}) ≠ w (Pr P {0, 1})) :
    (∀ (E : Finset (Fin 3)) (Y : Fin 2 → Fin 3 → ℝ), Meas2 E Y →
      Wante P (fun _ => w) Fsum Y = Wpost P w Fsum Y) ∧
    ¬ Additive P w ∧
    Wante P (fun _ => w) Fsum Yind ≠ Wpost P w Fsum Yind := by
  refine ⟨fun E Y hm => ?_, fun h => ?_, ?_⟩
  · refine selfconj_suff hP (fun _ => hw) hw (J := fun _ => Set.univ) (fun _ => Set.ordConnected_univ)
      E (fun _ _ => rfl) ⟨0, fun _ => 1, fun _ => one_pos, ?_, ?_⟩ (heq E) Y
      (fun _ _ => Set.mem_univ _) hm
    · intro y _; simp [Fsum, Fin.sum_univ_two]
    · intro y _; simp [Fsum, Fin.sum_univ_two]
  · have := h {0} {1} (by decide)
    have u : ({0} ∪ {1} : Finset (Fin 3)) = {0, 1} := by decide
    rw [u] at this
    exact hne this.symm
  · have y0 : Yind 0 = fun ω => if ω ∈ ({0} : Finset (Fin 3)) then 1 else 0 := by
      funext ω; fin_cases ω <;> simp [Yind]
    have y1 : Yind 1 = fun ω => if ω ∈ ({1} : Finset (Fin 3)) then 1 else 0 := by
      funext ω; fin_cases ω <;> simp [Yind]
    have ys : (fun ω => Fsum (fun i => Yind i ω))
        = fun ω => if ω ∈ ({0, 1} : Finset (Fin 3)) then 1 else 0 := by
      funext ω; fin_cases ω <;> simp [Fsum, Yind]
    unfold Wante Wpost
    rw [ys, Vw_two hP hw _ zero_le_one]
    show Vw P w (Yind 0) + Vw P w (Yind 1) ≠ _
    rw [y0, y1, Vw_two hP hw _ zero_le_one, Vw_two hP hw _ zero_le_one]
    simpa using hne

theorem instance_uniform :
    IsProb PU ∧ IsWeighting wU ∧ (∀ E, wU (Pr PU E) + wU (Pr PU Eᶜ) = 1) ∧
    (∀ (E : Finset (Fin 3)) (Y : Fin 2 → Fin 3 → ℝ), Meas2 E Y →
      Wante PU (fun _ => wU) Fsum Y = Wpost PU wU Fsum Y) ∧
    ¬ Additive PU wU ∧
    Wante PU (fun _ => wU) Fsum Yind ≠ Wpost PU wU Fsum Yind := by
  have hP : IsProb PU := ⟨fun _ => by norm_num [PU], by norm_num [PU, Fin.sum_univ_three]⟩
  have card : ∀ E : Finset (Fin 3), Pr PU E = E.card * (1/3 : ℝ) := by
    intro E; simp [Pr, PU]
  have heq : ∀ E, wU (Pr PU E) + wU (Pr PU Eᶜ) = 1 := by
    intro E
    rw [card, card, card_compl, Fintype.card_fin]
    have : E.card ≤ 3 := by simpa using card_le_univ E
    have : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 ∨ E.card = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> norm_num [wU, stp]
  have c1 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hne : wU (Pr PU {0}) + wU (Pr PU {1}) ≠ wU (Pr PU {0, 1}) := by
    rw [card, card, card, c1, card_singleton, card_singleton]; norm_num [wU, stp]
  exact ⟨hP, wU_weighting, heq, instance_core PU hP wU wU_weighting heq hne⟩

theorem instance_seven :
    IsProb P7 ∧ IsWeighting w7 ∧ (∀ E, w7 (Pr P7 E) + w7 (Pr P7 Eᶜ) = 1) ∧
    (∀ (E : Finset (Fin 3)) (Y : Fin 2 → Fin 3 → ℝ), Meas2 E Y →
      Wante P7 (fun _ => w7) Fsum Y = Wpost P7 w7 Fsum Y) ∧
    ¬ Additive P7 w7 ∧
    Wante P7 (fun _ => w7) Fsum Yind ≠ Wpost P7 w7 Fsum Yind := by
  have hP : IsProb P7 := by
    refine ⟨fun i => by fin_cases i <;> norm_num [P7], by norm_num [P7, Fin.sum_univ_three]⟩
  have s : ∀ E : Finset (Fin 3), Pr P7 E = (if 0 ∈ E then 1/7 else 0) + (if 1 ∈ E then 2/7 else 0)
      + (if 2 ∈ E then 4/7 else 0) := by
    intro E
    have : Pr P7 E = ∑ i, if i ∈ E then P7 i else 0 := by
      rw [Pr, sum_ite_mem, univ_inter]
    rw [this, Fin.sum_univ_three]
    rfl
  have heq : ∀ E, w7 (Pr P7 E) + w7 (Pr P7 Eᶜ) = 1 := by
    intro E
    rw [s, s]
    simp only [mem_compl]
    by_cases a : (0 : Fin 3) ∈ E <;> by_cases b : (1 : Fin 3) ∈ E <;>
      by_cases c : (2 : Fin 3) ∈ E <;> simp only [a, b, c, if_true, if_false, not_true, not_false_iff]
      <;> norm_num [w7, stp]
  have hne : w7 (Pr P7 {0}) + w7 (Pr P7 {1}) ≠ w7 (Pr P7 {0, 1}) := by
    rw [s, s, s]; norm_num [w7, stp, Fin.ext_iff]
  exact ⟨hP, w7_weighting, heq, instance_core P7 hP w7 w7_weighting heq hne⟩

/-! ## agg:thm:5c(ii), the minimum aggregator with minimum weighting -/

noncomputable def wmin (t : ℝ) : ℝ := if t < 1 then 0 else 1

noncomputable def Fmin (y : Fin 2 → ℝ) : ℝ := min (y 0) (y 1)

noncomputable def Ph : Fin 2 → ℝ := fun _ => 1/2

lemma Vw_min (Z : Fin 2 → ℝ) : Vw Ph wmin Z = min (Z 0) (Z 1) := by
  have hP : IsProb Ph := ⟨fun _ => by norm_num [Ph], by norm_num [Ph]⟩
  have hw : IsWeighting wmin := by
    refine ⟨fun a _ b _ h => ?_, by norm_num [wmin], by norm_num [wmin]⟩
    unfold wmin; split_ifs <;> linarith
  have half : ∀ i : Fin 2, wmin (Pr Ph {i}) = 0 := by
    intro i; simp [Pr, Ph, wmin]; norm_num
  rcases le_total (Z 1) (Z 0) with h | h
  · have e : Z = fun i => if i ∈ ({0} : Finset (Fin 2)) then Z 0 else Z 1 := by
      funext i; fin_cases i <;> simp
    conv_lhs => rw [e]
    rw [Vw_two hP hw _ h, half, min_eq_right h]; ring
  · have e : Z = fun i => if i ∈ ({1} : Finset (Fin 2)) then Z 1 else Z 0 := by
      funext i; fin_cases i <;> simp
    conv_lhs => rw [e]
    rw [Vw_two hP hw _ h, half, min_eq_left h]; ring

theorem min_counterexample :
    IsProb Ph ∧ IsWeighting wmin ∧ ¬ ND Ph wmin ∧
    (∀ y y' : Fin 2 → ℝ, (∀ i, y i ≤ y' i) → Fmin y ≤ Fmin y') ∧
    (∀ Y : Fin 2 → Fin 2 → ℝ, Wante Ph (fun _ => wmin) Fmin Y = Wpost Ph wmin Fmin Y) ∧
    ¬ (∃ c0 : ℝ, ∃ c : Fin 2 → ℝ, ∀ y, Fmin y = c0 + ∑ i, c i * y i) := by
  refine ⟨⟨fun _ => by norm_num [Ph], by norm_num [Ph]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a _ b _ h => ?_, by norm_num [wmin], by norm_num [wmin]⟩
    unfold wmin; split_ifs <;> linarith
  · rintro ⟨E, h1, h2⟩
    unfold wmin at h1 h2
    split_ifs at h1 h2 <;> linarith
  · intro y y' h; exact min_le_min (h 0) (h 1)
  · intro Y
    unfold Wante Wpost Fmin
    simp only [Vw_min]
    exact min_min_min_comm _ _ _ _
  · rintro ⟨c0, c, h⟩
    have a := h ![0, 0]
    have b := h ![1, 0]
    have c' := h ![0, 1]
    have d := h ![1, 1]
    simp [Fmin, Fin.sum_univ_two] at a b c' d
    linarith

end AggExAnte

#print axioms AggExAnte.selfconj_nec
#print axioms AggExAnte.selfconj_suff
#print axioms AggExAnte.instance_uniform
#print axioms AggExAnte.instance_seven
#print axioms AggExAnte.min_counterexample
#print axioms LPC.ExAnte.degenerate_iff
#print axioms LPC.ExAnte.nondecreasing_counterexample
