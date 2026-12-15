/-
eq:layer:nec (APPROACH/claims/eq.tex, Theorem eq:layer:nec), file NecReal (opus/nec):
event realisation and the first sentence of the theorem ("for every n ≥ 2 some X with values in
{0,1,2} (with enough randomness) has □^n ρ_h(X) < ρ_{□^n h}(X)").

Proof text: take events C ⊆ E ⊆ D with probabilities c, e, d and F = (D \ E) ∪ C; then
(1_E, 1_F, 0, ..., 0) allocates X = 1_D + 1_C at cost h(e) + h(f), while ρ_{g_n}(X) = g_n(d) + g_n(c).

Lean objects (unchanged from opus/layer): `boxRho μ n h X` = □^n ρ_h(X) (sInf of the costs of all
measurable allocations), `rho μ (boxn n h) X` = ρ_{□^n h}(X), `IsWeight h` = h ∈ H.

"Enough randomness" is modelled in two ways:
* `nec_atomless` : μ atomless (`EqAtomless.Atomless μ`, the model of eq_layer_main_full);
* `nec_uniform`  : the space carries a uniform variable U, i.e. P(U < a) = a for a ∈ [0,1].
-/
import NecKey
import LayerUpper

open MeasureTheory Set
open scoped ENNReal

namespace LayerNec
open EqBase LayerOpus

variable {Ω : Type*} [MeasurableSpace Ω] {h : ℝ → ℝ}

lemma costs_bdd_n {μ : Measure Ω} [IsProbabilityMeasure μ] (hw : IsWeight h) (n : ℕ)
    (X : Ω → ℝ) : BddBelow (costs μ n h X) :=
  ⟨0, by
    rintro v ⟨Y, -, rfl⟩
    exact Finset.sum_nonneg (fun i _ => rho_nonneg (fun x hx => weight_nonneg hw hx) (Y i))⟩

/-- The witness associated with two nested events. -/
noncomputable def layerWitness (C D : Set Ω) : Ω → ℝ :=
  fun ω => D.indicator (fun _ => (1 : ℝ)) ω + C.indicator (fun _ => (1 : ℝ)) ω

/-- The realisation step at the specified witness. -/
theorem strict_at_sets {μ : Measure Ω} [IsProbabilityMeasure μ] (hw : IsWeight h) {n : ℕ}
    (hn : 2 ≤ n) {C E D : Set Ω} (hC : MeasurableSet C) (hE : MeasurableSet E)
    (hD : MeasurableSet D) (hCE : C ⊆ E) (hED : E ⊆ D)
    (hlt : h (μ.real E) + h (μ.real D - μ.real E + μ.real C) <
      boxn n h (μ.real C) + boxn n h (μ.real D)) :
    let X := layerWitness C D
    Measurable X ∧ (∀ ω, X ω = 0 ∨ X ω = 1 ∨ X ω = 2) ∧
      boxRho μ n h X < rho μ (boxn n h) X := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hn1 : 1 ≤ m + 2 := by omega
  set F := (D \ E) ∪ C with hF
  have hFm : MeasurableSet F := (hD.diff hE).union hC
  have hdis : Disjoint (D \ E) C :=
    disjoint_left.2 fun ω h1 h2 => h1.2 (hCE h2)
  have hFr : μ.real F = μ.real D - μ.real E + μ.real C := by
    rw [hF, measureReal_union hdis hC, measureReal_sdiff hED hE]
  let X := layerWitness C D
  change Measurable X ∧ (∀ ω, X ω = 0 ∨ X ω = 1 ∨ X ω = 2) ∧
    boxRho μ (m + 2) h X < rho μ (boxn (m + 2) h) X
  have hCD : C ⊆ D := hCE.trans hED
  have hX2 : ∀ ω ∈ C, X ω = 1 + 1 := fun ω hω => by
    simp [X, layerWitness, Set.indicator_of_mem hω, Set.indicator_of_mem (hCD hω)]
  have hX1 : ∀ ω ∈ D, ω ∉ C → X ω = 1 := fun ω hω hc => by
    simp [X, layerWitness, Set.indicator_of_mem hω, Set.indicator_of_notMem hc]
  have hX0 : ∀ ω, ω ∉ D → X ω = 0 := fun ω hω => by
    have hc : ω ∉ C := fun h' => hω (hCD h')
    simp [X, layerWitness, Set.indicator_of_notMem hω, Set.indicator_of_notMem hc]
  have hXm : Measurable X :=
    (measurable_const.indicator hD).add (measurable_const.indicator hC)
  have hvals : ∀ ω, X ω = 0 ∨ X ω = 1 ∨ X ω = 2 := by
    intro ω
    by_cases hc : ω ∈ C
    · right; right; rw [hX2 ω hc]; norm_num
    by_cases hd : ω ∈ D
    · right; left; exact hX1 ω hd hc
    · left; exact hX0 ω hd
  -- the allocation (1_E, 1_F, 0, ..., 0)
  let Y : Fin (m + 2) → Ω → ℝ :=
    Fin.cons (E.indicator fun _ => (1:ℝ)) (Fin.cons (F.indicator fun _ => (1:ℝ)) (fun _ _ => 0))
  have hsumY : ∀ ω, ∑ i, Y i ω = X ω := by
    intro ω
    simp only [Y, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const_zero, add_zero]
    by_cases hc : ω ∈ C
    · rw [hX2 ω hc, Set.indicator_of_mem (hCE hc),
        Set.indicator_of_mem (by rw [hF]; exact Or.inr hc : ω ∈ F)]
    by_cases he : ω ∈ E
    · have hnf : ω ∉ F := by
        rintro (⟨-, h'⟩ | h')
        · exact h' he
        · exact hc h'
      rw [hX1 ω (hED he) hc, Set.indicator_of_mem he, Set.indicator_of_notMem hnf]; ring
    by_cases hd : ω ∈ D
    · rw [hX1 ω hd hc, Set.indicator_of_notMem he,
        Set.indicator_of_mem (by rw [hF]; exact Or.inl ⟨hd, he⟩ : ω ∈ F)]; ring
    · have hnf : ω ∉ F := by
        rintro (⟨h', -⟩ | h')
        · exact hd h'
        · exact hc h'
      rw [hX0 ω hd, Set.indicator_of_notMem he, Set.indicator_of_notMem hnf]; ring
  have hal : IsAlloc X Y := by
    refine ⟨fun i => ?_, fun i ω => ?_, hsumY⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact measurable_const.indicator hE
      · refine Fin.cases ?_ (fun k => ?_) j
        · exact measurable_const.indicator hFm
        · exact measurable_const
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
      · refine Fin.cases ?_ (fun k => ?_) j
        · exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
        · exact le_rfl
  have hcost : ∑ i, rho μ h (Y i) = h (μ.real E) + h (μ.real F) := by
    simp only [Y, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [rho_ind hw E zero_le_one, rho_ind hw F zero_le_one]
    have h0 : rho μ h (fun _ => (0:ℝ)) = 0 := rho_const hw le_rfl
    simp only [h0, Finset.sum_const_zero, add_zero, one_mul]
  have hbox : boxRho μ (m + 2) h X ≤ h (μ.real E) + h (μ.real F) := by
    rw [← hcost]
    exact csInf_le (costs_bdd_n hw _ X) ⟨Y, hal, rfl⟩
  have hrho : rho μ (boxn (m + 2) h) X =
      boxn (m + 2) h (μ.real C) + boxn (m + 2) h (μ.real D) := by
    rw [rho_two_level' (boxn_mono hw hn1) (boxn_zero hw hn1) zero_le_one zero_le_one hX2 hX1 hX0
      hCD]
    ring
  refine ⟨hXm, hvals, ?_⟩
  rw [hrho]
  rw [hFr] at hbox
  linarith

/-- The nested events yield a measurable witness with values in `{0,1,2}`. -/
theorem strict_of_sets {μ : Measure Ω} [IsProbabilityMeasure μ] (hw : IsWeight h) {n : ℕ}
    (hn : 2 ≤ n) {C E D : Set Ω} (hC : MeasurableSet C) (hE : MeasurableSet E)
    (hD : MeasurableSet D) (hCE : C ⊆ E) (hED : E ⊆ D)
    (hlt : h (μ.real E) + h (μ.real D - μ.real E + μ.real C) <
      boxn n h (μ.real C) + boxn n h (μ.real D)) :
    ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, X ω = 0 ∨ X ω = 1 ∨ X ω = 2) ∧
      boxRho μ n h X < rho μ (boxn n h) X :=
  ⟨layerWitness C D, strict_at_sets hw hn hC hE hD hCE hED hlt⟩

/-- Theorem eq:layer:nec, first sentence, on an atomless space -/
theorem nec_atomless {μ : Measure Ω} [IsProbabilityMeasure μ] (ha : EqAtomless.Atomless μ)
    (hw : IsWeight h) (hc : ContinuousOn h (Icc 0 1))
    (hτ : ∃ τ ∈ Ioo (0:ℝ) 1, ConcaveOn ℝ (Icc 0 τ) h) (hnc : ¬ ConcaveOn ℝ (Icc 0 1) h)
    (hND : ND h) {n : ℕ} (hn : 2 ≤ n) :
    ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, X ω = 0 ∨ X ω = 1 ∨ X ω = 2) ∧
      boxRho μ n h X < rho μ (boxn n h) X := by
  obtain ⟨c, e, f, d, hc0, hce, hed, hcf, hfd, hd1, hsum, hlt⟩ := key hw hc hτ hnc hND hn
  obtain ⟨D, -, hD, hDr⟩ := EqAtomless.divide μ ha MeasurableSet.univ (r := d)
    (by linarith) (by simp [hd1])
  obtain ⟨E, hED, hE, hEr⟩ := EqAtomless.divide μ ha hD (r := e) (by linarith) (by rw [hDr]; exact hed)
  obtain ⟨C, hCE, hC, hCr⟩ := EqAtomless.divide μ ha hE (r := c) hc0 (by rw [hEr]; exact hce)
  refine strict_of_sets hw hn hC hE hD hCE hED ?_
  rw [hCr, hEr, hDr]
  have : d - e + c = f := by linarith
  rw [this]
  exact hlt

/-- The probability cuts of a uniform variable realise any strict numerical gap. -/
theorem strict_uniform_cuts {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ}
    (hUm : Measurable U) (hU : ∀ a ∈ Icc (0:ℝ) 1, μ.real {ω | U ω < a} = a)
    (hw : IsWeight h) {n : ℕ} (hn : 2 ≤ n) {c e f d : ℝ}
    (hc0 : 0 ≤ c) (hce : c ≤ e) (hed : e ≤ d) (hd1 : d ≤ 1) (hsum : e + f = c + d)
    (hlt : h e + h f < boxn n h c + boxn n h d) :
    let X := layerWitness {ω | U ω < c} {ω | U ω < d}
    Measurable X ∧ (∀ ω, X ω = 0 ∨ X ω = 1 ∨ X ω = 2) ∧
      boxRho μ n h X < rho μ (boxn n h) X := by
  have hms (a : ℝ) : MeasurableSet {ω | U ω < a} := measurableSet_lt hUm measurable_const
  have hsub {a b : ℝ} (hab : a ≤ b) : {ω | U ω < a} ⊆ {ω | U ω < b} :=
    fun ω (hω : U ω < a) => (lt_of_lt_of_le hω hab : U ω < b)
  refine strict_at_sets hw hn (hms c) (hms e) (hms d) (hsub hce) (hsub hed) ?_
  rw [hU c ⟨hc0, by linarith⟩, hU e ⟨by linarith, by linarith⟩, hU d ⟨by linarith, hd1⟩]
  rwa [show d - e + c = f by linarith]

/-- Theorem eq:layer:nec on a space carrying a uniform variable. -/
theorem nec_uniform {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ} (hUm : Measurable U)
    (hU : ∀ a ∈ Icc (0:ℝ) 1, μ.real {ω | U ω < a} = a)
    (hw : IsWeight h) (hc : ContinuousOn h (Icc 0 1))
    (hτ : ∃ τ ∈ Ioo (0:ℝ) 1, ConcaveOn ℝ (Icc 0 τ) h) (hnc : ¬ ConcaveOn ℝ (Icc 0 1) h)
    (hND : ND h) {n : ℕ} (hn : 2 ≤ n) :
    ∃ X : Ω → ℝ, Measurable X ∧ (∀ ω, X ω = 0 ∨ X ω = 1 ∨ X ω = 2) ∧
      boxRho μ n h X < rho μ (boxn n h) X := by
  obtain ⟨c, e, f, d, hc0, hce, hed, -, -, hd1, hsum, hlt⟩ := key hw hc hτ hnc hND hn
  exact ⟨_, strict_uniform_cuts hUm hU hw hn hc0 hce hed hd1 hsum hlt⟩

/-- Cutting any positive-mass event by a uniform variable shows the space is atomless. -/
theorem atomless_of_uniform {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ}
    (hUm : Measurable U) (hU : ∀ a ∈ Icc (0:ℝ) 1, μ.real {ω | U ω < a} = a) :
    EqAtomless.Atomless μ := by
  intro s hs hp
  let A (a : ℝ) : Set Ω := {ω | U ω < a}
  let T (a : ℝ) : Set Ω := s ∩ A a
  let F (a : ℝ) : ℝ := μ.real (T a)
  have hA (a : ℝ) : MeasurableSet (A a) := measurableSet_lt hUm measurable_const
  have hT (a : ℝ) : MeasurableSet (T a) := hs.inter (hA a)
  have hmonoA : Monotone A := fun _ _ hab _ hω => lt_of_lt_of_le hω hab
  have hmonoT : Monotone T := fun _ _ hab _ hω => ⟨hω.1, hmonoA hab hω.2⟩
  have hdist {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
      (hab : a ≤ b) : F b - F a ≤ b - a := by
    have hsub : T b \ T a ⊆ A b \ A a := by
      intro ω hω
      exact ⟨hω.1.2, fun h => hω.2 ⟨hω.1.1, h⟩⟩
    have hle := measureReal_mono (μ := μ) hsub
    rw [measureReal_sdiff (hmonoT hab) (hT a), measureReal_sdiff (hmonoA hab) (hA a),
      hU _ ha, hU _ hb] at hle
    exact hle
  have hFcont : ContinuousOn F (Icc 0 1) := by
    refine continuousOn_iff_continuous_restrict.2 ?_
    apply LipschitzWith.continuous (K := 1)
    intro a b
    change edist (F a) (F b) ≤ (1 : ℝ≥0∞) * edist a b
    simp only [one_mul, edist_dist, ENNReal.ofReal_le_ofReal_iff (dist_nonneg : 0 ≤ dist a b)]
    rw [show dist a b = dist (a : ℝ) (b : ℝ) by rfl, Real.dist_eq, Real.dist_eq]
    rcases le_total (a : ℝ) b with hab | hba
    · have hF := measureReal_mono (μ := μ) (hmonoT hab)
      rw [abs_of_nonpos (sub_nonpos.2 hF), abs_of_nonpos (sub_nonpos.2 hab), neg_sub, neg_sub]
      exact hdist a.property b.property hab
    · have hF := measureReal_mono (μ := μ) (hmonoT hba)
      rw [abs_of_nonneg (sub_nonneg.2 hF), abs_of_nonneg (sub_nonneg.2 hba)]
      exact hdist b.property a.property hba
  have h0 : F 0 = 0 := by
    apply le_antisymm _ measureReal_nonneg
    exact (measureReal_mono (μ := μ) inter_subset_right).trans (hU 0 (by simp)).le
  have h1 : F 1 = μ.real s := by
    have hnull : μ.real (A 1)ᶜ = 0 := by
      rw [measureReal_compl (hA 1), hU 1 (by simp)]
      simp
    have hsub : s \ T 1 ⊆ (A 1)ᶜ := fun _ h hA' => h.2 ⟨h.1, hA'⟩
    have hle := (measureReal_mono (μ := μ) hsub).trans hnull.le
    rw [measureReal_sdiff inter_subset_left (hT 1)] at hle
    exact le_antisymm (measureReal_mono inter_subset_left) (sub_nonpos.mp hle)
  have hmid : μ.real s / 2 ∈ Icc (F 0) (F 1) := by
    rw [h0, h1]
    constructor <;> linarith
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc zero_le_one hFcont hmid
  exact ⟨T a, inter_subset_left, hT a, by change 0 < F a; linarith,
    by change F a < μ.real s; linarith⟩

end LayerNec
