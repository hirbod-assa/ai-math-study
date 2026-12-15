/-
dep:cxmin:strong, part (i), on an atomless probability space (wave 5, group B, 11 Dec 2026).

Claim (dep.tex, current text): "Let D be uniform on {0,4,9,12,14,18}. (i) S_3(D,D,D) has no
cx-minimum: every element has E(S-28)_+ + E(S-30)_+ >= 1, whereas a cx-minimum would need this
to be at most 3/4; the exact gap is 1/8. (ii) ..." Here S_3(D,D,D) is the set of sums
X_1+X_2+X_3 with X_i ~ D on an atomless probability space, a cx-minimum is S* in the set with
S* <=_cx S for all S, and <=_cx is E phi(S*) <= E phi(S) for every convex phi.

Lean definitions against the document:
* `D` = (1/6) * sum of the Dirac masses at the six atoms `DepStrong.A i` (uniform law on the six
  points); `Coupling μ X`: `X : Fin 3 → Ω → ℝ`, each `X j` measurable with `μ.map (X j) = D`.
* `stopLoss μ X t = ∫ (X 0 + X 1 + X 2 - t)_+ dμ` (`DepStrong.stop t s = max (s-t) 0`).
* `DepStrong.minimumCost t` = the document's m(t) (stop-loss minimum), checked in
  dep_cxmin_strong.lean (copied unchanged from codex2/B into this folder).
* Atomless: `EqAtomless.Atomless μ` (every positive set has a subset of strictly smaller positive
  mass).
* cx-minimum: `∀ φ convex on ℝ, ∫ φ(S*) ≤ ∫ φ(S)` (Bochner integrals; all sums here are a.s.
  bounded, so every convex φ(S) is integrable).

Theorems:
* `coupling_lower` (any probability space, no atomlessness needed): every coupling has
  E(S-28)_+ + E(S-30)_+ >= 1, E(S-t)_+ >= m(t) for every t, and regret >= 1/8 at 28 or 30.
* `witnesses` (atomless): for every t some coupling attains m(t); couplings with
  E(S-28)_+ = 3/4 and E(S-30)_+ = 0 exist; a coupling (equal mixture of the two cyclic
  couplings) has E(S-t)_+ - m(t) <= 1/8 at every t.  So the exact gap is 1/8.
* `no_cx_minimum` (atomless): no coupling's sum is a cx-minimum of S_3(D,D,D).
Bridge: every coupling induces an admissible finite expectation functional
(`coupling_admissible`), the model in which dep_cxmin_strong.lean proved the bounds; conversely
finitely supported joint laws are realised on any atomless space (AtomlessFinite.exists_label).
Difference from the document: none for part (i). Part (ii) is not covered here.
-/
import dep_cxmin_strong
import AtomlessFinite

open MeasureTheory Set

namespace DepStrongAtomless
open DepStrong

set_option maxHeartbeats 2000000

noncomputable def D : Measure ℝ := (1/6 : ENNReal) • ∑ i : Fin 6, Measure.dirac (A i)

theorem A_inj : Function.Injective A := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [A] at h)

theorem D_apply (s : Set ℝ) : D s = (1/6 : ENNReal) * ∑ i : Fin 6, s.indicator 1 (A i) := by
  simp [D, Measure.coe_finset_sum, Finset.sum_apply, Measure.dirac_apply]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def Coupling (X : Fin 3 → Ω → ℝ) : Prop := ∀ j, Measurable (X j) ∧ μ.map (X j) = D

noncomputable def stopLoss (X : Fin 3 → Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, stop t (X 0 ω + X 1 ω + X 2 ω) ∂μ

variable {μ}

theorem mass_atom {X : Fin 3 → Ω → ℝ} (hX : Coupling μ X) (j : Fin 3) (i : Fin 6) :
    μ.real {ω | X j ω = A i} = 1/6 := by
  have h : (μ.map (X j)) {A i} = D {A i} := by rw [(hX j).2]
  rw [Measure.map_apply (hX j).1 (measurableSet_singleton _), D_apply] at h
  have hs : ∑ k : Fin 6, ({A i} : Set ℝ).indicator 1 (A k) = (1 : ENNReal) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Set.indicator, A_inj.ne hb]
    · simp
  rw [hs, mul_one] at h
  change (μ (X j ⁻¹' {A i})).toReal = 1/6
  rw [h]
  norm_num

theorem ae_atom {X : Fin 3 → Ω → ℝ} (hX : Coupling μ X) (j : Fin 3) :
    ∀ᵐ ω ∂μ, ∃ i, X j ω = A i := by
  have hr : MeasurableSet (range A) := (Set.finite_range A).measurableSet
  have h : (μ.map (X j)) (range A)ᶜ = D (range A)ᶜ := by rw [(hX j).2]
  rw [Measure.map_apply (hX j).1 hr.compl, D_apply] at h
  have hs : ∑ k : Fin 6, ((range A)ᶜ).indicator 1 (A k) = (0 : ENNReal) := by
    apply Finset.sum_eq_zero
    intro k _
    simp
  rw [hs, mul_zero] at h
  rw [ae_iff]
  convert h using 2
  ext ω
  simp [eq_comm]

/-- the atom-triple events -/
def E (X : Fin 3 → Ω → ℝ) (i j k : Fin 6) : Set Ω :=
  {ω | X 0 ω = A i} ∩ {ω | X 1 ω = A j} ∩ {ω | X 2 ω = A k}

theorem E_meas {X : Fin 3 → Ω → ℝ} (hX : Coupling μ X) (i j k : Fin 6) : MeasurableSet (E X i j k) :=
  (((hX 0).1 (measurableSet_singleton _)).inter ((hX 1).1 (measurableSet_singleton _))).inter
    ((hX 2).1 (measurableSet_singleton _))

/-- the induced expectation functional on functions of the atom triple -/
noncomputable def Lfun (μ : Measure Ω) (X : Fin 3 → Ω → ℝ) (F : Fin 6 → Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, F i j k * μ.real (E X i j k)

noncomputable def Lmap (μ : Measure Ω) (X : Fin 3 → Ω → ℝ) :
    (Fin 6 → Fin 6 → Fin 6 → ℝ) →ₗ[ℝ] ℝ where
  toFun := Lfun μ X
  map_add' f g := by
    simp only [Lfun, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Lfun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem integral_eq {X : Fin 3 → Ω → ℝ} (hX : Coupling μ X) (F : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (G : Ω → ℝ) (hG : ∀ ω i j k, X 0 ω = A i → X 1 ω = A j → X 2 ω = A k → G ω = F i j k) :
    ∫ ω, G ω ∂μ = Lfun μ X F := by
  classical
  let H : Ω → ℝ := fun ω => ∑ i, ∑ j, ∑ k, F i j k * (E X i j k).indicator 1 ω
  have hGH : G =ᵐ[μ] H := by
    filter_upwards [ae_atom hX 0, ae_atom hX 1, ae_atom hX 2] with ω ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
    rw [hG ω i j k hi hj hk]
    simp only [H]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j, Finset.sum_eq_single k]
    · simp [E, Set.indicator, hi, hj, hk]
    · intro b _ hb; simp [E, Set.indicator, hk, A_inj.ne (Ne.symm hb)]
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c _
      simp [E, Set.indicator, hj, A_inj.ne (Ne.symm hb)]
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c _
      apply Finset.sum_eq_zero; intro d _
      simp [E, Set.indicator, hi, A_inj.ne (Ne.symm hb)]
    · simp
  rw [integral_congr_ae hGH]
  simp only [H, Lfun]
  have hint : ∀ i j k, Integrable (fun ω => F i j k * (E X i j k).indicator 1 ω) μ :=
    fun i j k => ((integrable_const (1:ℝ)).indicator (E_meas hX i j k)).const_mul _
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    integrable_finset_sum _ (fun k _ => hint i j k)))]
  congr 1; funext i
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => hint i j k))]
  congr 1; funext j
  rw [integral_finset_sum _ (fun k _ => hint i j k)]
  congr 1; funext k
  rw [integral_const_mul, integral_indicator_one (E_meas hX i j k)]

/-- marginal expectation of a function of one coordinate -/
theorem marg {X : Fin 3 → Ω → ℝ} (hX : Coupling μ X) (c : Fin 3) (v : Fin 6 → ℝ) :
    Lfun μ X (fun i j k => v (![i, j, k] c)) = (∑ i, v i) / 6 := by
  classical
  let G : Ω → ℝ := fun ω => ∑ l, v l * (X c ⁻¹' {A l}).indicator 1 ω
  have hGint : ∫ ω, G ω ∂μ = (∑ i, v i) / 6 := by
    simp only [G]
    rw [integral_finset_sum]
    · rw [Finset.sum_div]
      congr 1; funext l
      rw [integral_const_mul, integral_indicator_one ((hX c).1 (measurableSet_singleton _))]
      change v l * μ.real {ω | X c ω = A l} = _
      rw [mass_atom hX c l]; ring
    · intro l _
      exact ((integrable_const (1:ℝ)).indicator ((hX c).1 (measurableSet_singleton _))).const_mul _
  rw [← hGint]
  symm
  apply integral_eq hX
  intro ω i j k hi hj hk
  simp only [G]
  have hc : X c ω = A (![i, j, k] c) := by
    fin_cases c
    · exact hi
    · exact hj
    · exact hk
  rw [Finset.sum_eq_single (![i, j, k] c)]
  · simp [Set.indicator, hc]
  · intro b _ hb; simp [Set.indicator, hc, A_inj.ne (Ne.symm hb)]
  · simp

theorem coupling_admissible {X : Fin 3 → Ω → ℝ} (hX : Coupling μ X) : Admissible (Lmap μ X) := by
  have hL : ∀ F, Lmap μ X F = Lfun μ X F := fun F => rfl
  have m0 := marg hX 0
  have m1 := marg hX 1
  have m2 := marg hX 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at m0 m1 m2
  refine ⟨fun f g h => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL, hL]
    unfold Lfun
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro k _
    exact mul_le_mul_of_nonneg_right (h i j k) measureReal_nonneg
  · rw [hL, ← integral_eq hX 1 (fun _ => 1) (fun _ _ _ _ _ _ _ => rfl)]
    simp
  · have e : (fun i j k => A i + A j + A k) =
        (fun i _ _ => A i) + (fun _ j _ => A j) + (fun _ _ k => A k) := rfl
    rw [e, map_add, map_add, hL, hL, hL, m0, m1, m2]
    simp [Fin.sum_univ_succ, A]
    norm_num
  · rw [hL, m0]; simp [Fin.sum_univ_succ, phi]; norm_num
  · rw [hL, m1]; simp [Fin.sum_univ_succ, phi]; norm_num
  · rw [hL, m2]; simp [Fin.sum_univ_succ, phi]; norm_num

theorem stopLoss_eq {X : Fin 3 → Ω → ℝ} (hX : Coupling μ X) (t : ℝ) :
    stopLoss μ X t = Lmap μ X (cost t) := by
  unfold stopLoss
  rw [integral_eq hX (cost t)]
  · rfl
  · intro ω i j k hi hj hk
    simp [cost, hi, hj, hk]

/-- **Lower bounds, valid for every coupling on every probability space.** -/
theorem coupling_lower {X : Fin 3 → Ω → ℝ} (hX : Coupling μ X) :
    1 ≤ stopLoss μ X 28 + stopLoss μ X 30 ∧
    (∀ t, minimumCost t ≤ stopLoss μ X t) ∧
    1/8 ≤ max (stopLoss μ X 28 - minimumCost 28) (stopLoss μ X 30 - minimumCost 30) := by
  have hA := coupling_admissible hX
  have g := twoLevelGap (Lmap μ X) hA.1 hA.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2
  have ex := exact_gap
  refine ⟨?_, fun t => ?_, ?_⟩
  · rw [stopLoss_eq hX, stopLoss_eq hX]; exact g.1
  · rw [stopLoss_eq hX]; exact ex.1 _ hA t
  · rw [stopLoss_eq hX, stopLoss_eq hX]; exact ex.2.2.1 _ hA

/-! ### Realisation of finitely supported couplings on an atomless space -/

/-- a finitely supported coupling: list of atom triples with weights -/
theorem realise_list (ha : EqAtomless.Atomless μ) {n : ℕ}
    (trip : Fin (n+1) → Fin 3 → Fin 6) (q : Fin (n+1) → ℝ)
    (hq : ∀ m, 0 ≤ q m) (hsum : ∑ m, q m = 1)
    (hmarg : ∀ c i, ∑ m, q m * (if trip m c = i then 1 else 0) = 1/6) :
    ∃ X : Fin 3 → Ω → ℝ, Coupling μ X ∧
      ∀ t, stopLoss μ X t = ∑ m, q m * cost t (trip m 0) (trip m 1) (trip m 2) := by
  classical
  obtain ⟨Z, hZ, hZq⟩ := AtomlessFinite.exists_label ha q hq hsum
  let X : Fin 3 → Ω → ℝ := fun c ω => A (trip (Z ω) c)
  have hXm : ∀ c, Measurable (X c) := fun c =>
    (measurable_from_top (f := fun m : Fin (n+1) => A (trip m c))).comp hZ
  refine ⟨X, fun c => ⟨hXm c, ?_⟩, fun t => ?_⟩
  · ext s hs
    rw [Measure.map_apply (hXm c) hs, D_apply]
    have hpre : X c ⁻¹' s = Z ⁻¹' {m | A (trip m c) ∈ s} := rfl
    rw [hpre, ← ofReal_measureReal, AtomlessFinite.measureReal_label hZ]
    have key : ∑ m, {m | A (trip m c) ∈ s}.indicator 1 m * μ.real (Z ⁻¹' {m}) =
        (1/6 : ℝ) * ∑ i : Fin 6, s.indicator 1 (A i) := by
      simp_rw [hZq]
      have h2 : ∀ m, {m | A (trip m c) ∈ s}.indicator (1 : Fin (n+1) → ℝ) m =
          ∑ i : Fin 6, s.indicator 1 (A i) * (if trip m c = i then 1 else 0) := by
        intro m
        rw [Finset.sum_eq_single (trip m c)]
        · simp [Set.indicator]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      simp_rw [h2, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      congr 1; funext i
      have := hmarg c i
      calc ∑ m, s.indicator 1 (A i) * (if trip m c = i then (1:ℝ) else 0) * q m
          = s.indicator 1 (A i) * ∑ m, q m * (if trip m c = i then 1 else 0) := by
            rw [Finset.mul_sum]; congr 1; funext m; ring
        _ = _ := by rw [this]; ring
    rw [key, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg
      (fun i _ => by simp only [Set.indicator]; split_ifs <;> norm_num)]
    congr 1
    · rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    · congr 1; funext i
      simp only [Set.indicator]; split_ifs <;> simp
  · unfold stopLoss
    have := AtomlessFinite.integral_label (μ := μ) hZ
      (fun m => cost t (trip m 0) (trip m 1) (trip m 2))
    simp only [cost] at this ⊢
    rw [this]
    congr 1; funext m
    rw [hZq m]; ring

/-- the two cyclic couplings and their mixture, as weighted triples -/
def trip28 : Fin 12 → Fin 3 → Fin 6 :=
  ![![0,2,5], ![2,5,0], ![5,0,2], ![0,4,4], ![4,4,0], ![4,0,4],
    ![1,2,5], ![2,5,1], ![5,1,2], ![1,3,3], ![3,3,1], ![3,1,3]]
def trip30 : Fin 6 → Fin 3 → Fin 6 :=
  ![![0,2,5], ![2,5,0], ![5,0,2], ![1,3,4], ![3,4,1], ![4,1,3]]
def tripMix : Fin 18 → Fin 3 → Fin 6 := fun m =>
  if h : m.val < 12 then trip28 ⟨m.val, h⟩ else trip30 ⟨m.val - 12, by omega⟩
noncomputable def qMix (m : Fin 18) : ℝ := if m.val < 12 then 1/24 else 1/12

theorem real28 (ha : EqAtomless.Atomless μ) :
    ∃ X, Coupling μ X ∧ ∀ t, stopLoss μ X t = C28 (cost t) := by
  obtain ⟨X, hX, hs⟩ := realise_list (μ := μ) ha trip28 (fun _ => 1/12) (fun _ => by norm_num)
    (by simp) (by intro c i; fin_cases c <;> fin_cases i <;>
      simp [Fin.sum_univ_succ, trip28] <;> norm_num)
  refine ⟨X, hX, fun t => ?_⟩
  rw [hs t]
  simp [Fin.sum_univ_succ, trip28, C28]
  ring

theorem real30 (ha : EqAtomless.Atomless μ) :
    ∃ X, Coupling μ X ∧ ∀ t, stopLoss μ X t = C30 (cost t) := by
  obtain ⟨X, hX, hs⟩ := realise_list (μ := μ) ha trip30 (fun _ => 1/6) (fun _ => by norm_num)
    (by simp) (by intro c i; fin_cases c <;> fin_cases i <;>
      simp [Fin.sum_univ_succ, trip30] <;> norm_num)
  refine ⟨X, hX, fun t => ?_⟩
  rw [hs t]
  simp [Fin.sum_univ_succ, trip30, C30]
  ring

theorem realMix (ha : EqAtomless.Atomless μ) :
    ∃ X, Coupling μ X ∧ ∀ t, stopLoss μ X t = (C28 (cost t) + C30 (cost t)) / 2 := by
  obtain ⟨X, hX, hs⟩ := realise_list (μ := μ) ha tripMix qMix
    (fun m => by unfold qMix; split_ifs <;> norm_num)
    (by simp [Fin.sum_univ_succ, qMix]; norm_num)
    (by intro c i; fin_cases c <;> fin_cases i <;>
      simp [Fin.sum_univ_succ, tripMix, trip28, trip30, qMix] <;> norm_num)
  refine ⟨X, hX, fun t => ?_⟩
  rw [hs t]
  simp [Fin.sum_univ_succ, tripMix, trip28, trip30, qMix, C28, C30]
  ring

/-- **Part (i), witnesses on an atomless space.** -/
theorem witnesses (ha : EqAtomless.Atomless μ) :
    (∀ t, ∃ X, Coupling μ X ∧ stopLoss μ X t = minimumCost t) ∧
    (∃ X, Coupling μ X ∧ stopLoss μ X 28 = 3/4) ∧
    (∃ X, Coupling μ X ∧ stopLoss μ X 30 = 0) ∧
    (∃ X, Coupling μ X ∧ ∀ t, stopLoss μ X t - minimumCost t ≤ 1/8) := by
  obtain ⟨X28, h28, s28⟩ := real28 ha
  obtain ⟨X30, h30, s30⟩ := real30 ha
  obtain ⟨Xm, hm, sm⟩ := realMix ha
  refine ⟨fun t => ?_, ⟨X28, h28, ?_⟩, ⟨X30, h30, ?_⟩, ⟨Xm, hm, fun t => ?_⟩⟩
  · have hw := (minimumCost_witness_and_regret t).1
    rcases le_total (C28 (cost t)) (C30 (cost t)) with h | h
    · exact ⟨X28, h28, by rw [s28, ← hw, min_eq_left h]⟩
    · exact ⟨X30, h30, by rw [s30, ← hw, min_eq_right h]⟩
  · rw [s28]; norm_num [C28, cost, A, stop, max_def]
  · rw [s30]; norm_num [C30, cost, A, stop, max_def]
  · rw [sm]; exact (minimumCost_witness_and_regret t).2

/-- **Part (i): S_3(D,D,D) has no cx-minimum** on any atomless probability space. -/
theorem no_cx_minimum (ha : EqAtomless.Atomless μ) :
    ¬ ∃ X, Coupling μ X ∧ ∀ Y, Coupling μ Y → ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ →
      ∫ ω, φ (X 0 ω + X 1 ω + X 2 ω) ∂μ ≤ ∫ ω, φ (Y 0 ω + Y 1 ω + Y 2 ω) ∂μ := by
  rintro ⟨X, hX, hmin⟩
  obtain ⟨-, ⟨Y28, h28, s28⟩, ⟨Y30, h30, s30⟩, -⟩ := witnesses ha
  have hconv : ∀ t : ℝ, ConvexOn ℝ univ (fun s => stop t s) := by
    intro t
    unfold stop
    exact ((convexOn_id convex_univ).sub (concaveOn_const _ convex_univ)).sup
      (convexOn_const 0 convex_univ)
  have a := hmin Y28 h28 _ (hconv 28)
  have b := hmin Y30 h30 _ (hconv 30)
  change stopLoss μ X 28 ≤ stopLoss μ Y28 28 at a
  change stopLoss μ X 30 ≤ stopLoss μ Y30 30 at b
  have := (coupling_lower hX).1
  linarith

/-- **Part (i): the exact gap is 1/8** (min over couplings of the worst regret). -/
theorem exact_gap_atomless (ha : EqAtomless.Atomless μ) :
    (∀ X, Coupling μ X → 1/8 ≤ ⨆ t : ℝ, (stopLoss μ X t - minimumCost t)) ∧
    (∃ X, Coupling μ X ∧ ⨆ t : ℝ, (stopLoss μ X t - minimumCost t) = 1/8) := by
  have hbdd : ∀ X, Coupling μ X → BddAbove (range fun t => stopLoss μ X t - minimumCost t) →
      1/8 ≤ ⨆ t : ℝ, (stopLoss μ X t - minimumCost t) := by
    intro X hX hb
    have h := (coupling_lower hX).2.2
    rcases le_max_iff.mp h with h | h
    · exact h.trans (le_ciSup hb 28)
    · exact h.trans (le_ciSup hb 30)
  constructor
  · intro X hX
    by_cases hb : BddAbove (range fun t => stopLoss μ X t - minimumCost t)
    · exact hbdd X hX hb
    · exfalso
      -- the regret is bounded: E(S-t)_+ <= E(S-t)_+ at t=0 shifted; use E(S-t)_+ - m(t) <= 54
      apply hb
      refine ⟨54, ?_⟩
      rintro _ ⟨t, rfl⟩
      show stopLoss μ X t - minimumCost t ≤ 54
      have hA := coupling_admissible hX
      rw [stopLoss_eq hX]
      have hc : ∀ i j k, cost t i j k ≤ (54 : ℝ) + minimumCost t := by
        intro i j k
        unfold cost stop minimumCost
        have hs : A i + A j + A k ≤ 54 := by
          fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [A]
        have hs0 : 0 ≤ A i + A j + A k := by
          fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [A]
        split_ifs <;> (apply max_le <;> linarith)
      have := hA.1 (cost t) (fun _ _ _ => 54 + minimumCost t) hc
      have h1 : Lmap μ X (fun _ _ _ => 54 + minimumCost t) = 54 + minimumCost t := by
        have e : (fun (_ : Fin 6) (_ : Fin 6) (_ : Fin 6) => 54 + minimumCost t) =
            (54 + minimumCost t) • (1 : Fin 6 → Fin 6 → Fin 6 → ℝ) := by
          funext i j k; simp
        rw [e, map_smul, hA.2.1, smul_eq_mul, mul_one]
      linarith
  · obtain ⟨-, -, -, ⟨X, hX, hreg⟩⟩ := witnesses ha
    have hb : BddAbove (range fun t => stopLoss μ X t - minimumCost t) :=
      ⟨1/8, by rintro _ ⟨t, rfl⟩; exact hreg t⟩
    exact ⟨X, hX, le_antisymm (ciSup_le hreg) (hbdd X hX hb)⟩

end DepStrongAtomless

#print axioms DepStrongAtomless.coupling_admissible
#print axioms DepStrongAtomless.coupling_lower
#print axioms DepStrongAtomless.witnesses
#print axioms DepStrongAtomless.no_cx_minimum
#print axioms DepStrongAtomless.exact_gap_atomless
