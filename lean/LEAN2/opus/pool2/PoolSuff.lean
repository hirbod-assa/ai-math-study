/-
# rm:pool:thm — sufficiency (v) ⇒ (i)

* `adm_law`     : Lemma rmP:pool:exch(a): under every `P_j`, the joint law of
                  `(L_{σ 1},…,L_{σ r})` does not depend on the injective index map `σ`.
* `adm_joint_pos` : `P_j(L_1 ∈ B) > 0 ⇒ P_j(L_1 ∈ B,…,L_ℓ ∈ B) > 0` (from (rmP:pool:ciid)).
* `ess_lower`, `ess_upper` : essential infimum / supremum of a `[0,1]`-valued variable.
* `pool_step`   : `ρ(T_K(L^{(ℓ)})) ≤ ρ(T_K(L^{(ℓ-1)}))` for `ℓ ≥ 2` (Steps 1–3 of the document).
* `ExchPos`, `cstar_pool_exch` : the two properties of admissible sequences that the proof
                  uses, and sufficiency for every sequence having them.
* `cstar_implies_spe` : (C*) ⇒ [S-PE] for every S-distortion `g`.
-/
import PoolJensen
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section

namespace RMPoolSuff

open RMPoolReal RMPoolProb

variable {s : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Fin s → Set Ω}

/-! ### Total probability and exchangeability -/

lemma total_prob (ν : Measure Ω) [IsFiniteMeasure ν] {m : ℕ} {Z : Ω → Fin m}
    (hZ : Measurable Z) (A : Set Ω) :
    ν A = ∑ c, ν (Z ⁻¹' {c}) * cond ν (Z ⁻¹' {c}) A := by
  have h := sum_meas_smul_cond_fiber hZ ν
  conv_lhs => rw [← h]
  simp only [Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

lemma cond_ne_zero_imp {ν : Measure Ω} {B A : Set Ω} (hB : MeasurableSet B)
    (h : cond ν B A ≠ 0) : ν A ≠ 0 := by
  intro h0
  apply h
  rw [cond_apply hB]
  rw [measure_mono_null inter_subset_right h0, mul_zero]

/-- Lemma rmP:pool:exch(a). -/
lemma adm_law (hP : CondProb μ S) {L : ℕ → Ω → ℝ} (hL : Admissible μ S L) (j : Fin s)
    {r : ℕ} (σ σ' : Fin r → ℕ) (hσ : Function.Injective σ) (hσ' : Function.Injective σ')
    {E : Set (Fin r → ℝ)} (hE : MeasurableSet E) :
    cond μ (S j) {ω | (fun i => L (σ i) ω) ∈ E} = cond μ (S j) {ω | (fun i => L (σ' i) ω) ∈ E} := by
  have := hP j
  obtain ⟨m, Z, hZ, hc⟩ := hL.2 j
  rw [total_prob _ hZ, total_prob (cond μ (S j)) hZ {ω | (fun i => L (σ' i) ω) ∈ E}]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h0 : cond μ (S j) (Z ⁻¹' {c}) = 0
  · rw [h0, zero_mul, zero_mul]
  · congr 1
    obtain ⟨hind, hid⟩ := hc c h0
    have hQ : IsProbabilityMeasure (cond (cond μ (S j)) (Z ⁻¹' {c})) :=
      cond_isProbabilityMeasure h0
    have key : ∀ τ : Fin r → ℕ, Function.Injective τ →
        (cond (cond μ (S j)) (Z ⁻¹' {c})) {ω | (fun i => L (τ i) ω) ∈ E} =
          (Measure.pi (fun _ : Fin r => (cond (cond μ (S j)) (Z ⁻¹' {c})).map (L 0))) E := by
      intro τ hτ
      have hi : iIndepFun (fun i => L (τ i)) (cond (cond μ (S j)) (Z ⁻¹' {c})) :=
        hind.precomp hτ
      have hm := (iIndepFun_iff_map_fun_eq_pi_map
        (fun i => ((hL.1 (τ i)).1).aemeasurable)).1 hi
      have hmeas : Measurable (fun ω i => L (τ i) ω) :=
        measurable_pi_iff.2 (fun i => (hL.1 (τ i)).1)
      have e : (fun i : Fin r => (cond (cond μ (S j)) (Z ⁻¹' {c})).map (L (τ i))) =
          fun _ => (cond (cond μ (S j)) (Z ⁻¹' {c})).map (L 0) := by
        funext i; exact (hid (τ i)).map_eq
      rw [e] at hm
      rw [← hm, Measure.map_apply hmeas hE]
      rfl
    rw [key σ hσ, key σ' hσ']

lemma adm_marginal (hP : CondProb μ S) {L : ℕ → Ω → ℝ} (hL : Admissible μ S L) (j : Fin s)
    (i : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    cond μ (S j) (L i ⁻¹' B) = cond μ (S j) (L 0 ⁻¹' B) :=
  adm_law hP hL j (r := 1) (fun _ => i) (fun _ => 0)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    (E := {v | v 0 ∈ B}) (measurable_pi_apply 0 hB)

lemma adm_joint_pos (hP : CondProb μ S) {L : ℕ → Ω → ℝ} (hL : Admissible μ S L) (j : Fin s)
    {B : Set ℝ} (hB : MeasurableSet B) (h : cond μ (S j) (L 0 ⁻¹' B) ≠ 0) (ℓ : ℕ) :
    cond μ (S j) {ω | ∀ i < ℓ, L i ω ∈ B} ≠ 0 := by
  have := hP j
  obtain ⟨m, Z, hZ, hc⟩ := hL.2 j
  rw [total_prob _ hZ] at h
  obtain ⟨c, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h0 : cond μ (S j) (Z ⁻¹' {c}) ≠ 0 := left_ne_zero_of_mul hne
  have h1 : cond (cond μ (S j)) (Z ⁻¹' {c}) (L 0 ⁻¹' B) ≠ 0 := right_ne_zero_of_mul hne
  obtain ⟨hind, hid⟩ := hc c h0
  apply cond_ne_zero_imp (hZ (measurableSet_singleton c)) (B := Z ⁻¹' {c})
  have hset : {ω | ∀ i < ℓ, L i ω ∈ B} = ⋂ i ∈ Finset.range ℓ, L i ⁻¹' B := by
    ext ω; simp
  rw [hset, hind.measure_inter_preimage_eq_mul (Finset.range ℓ) (sets := fun _ => B)
    (fun _ _ => hB)]
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [(hid i).measure_mem_eq hB]
  exact h1

/-- What the sufficiency proof uses of an admissible sequence: values in `[0,1]`; under every
`P_j` the joint law of finitely many distinct terms does not depend on the indices
(Lemma rmP:pool:exch(a)); and `P_j(L_1 ∈ B) > 0` forces `P_j(L_1 ∈ B,…,L_ℓ ∈ B) > 0`
(consequence of (rmP:pool:ciid)).  Every admissible sequence has these properties
(`exchPos_of_admissible`); so does every sequence that is conditionally i.i.d. given an
arbitrary `Z_j`, which is the document's class. -/
def ExchPos (μ : Measure Ω) (S : Fin s → Set Ω) (L : ℕ → Ω → ℝ) : Prop :=
  (∀ n, L01 (L n)) ∧
  (∀ (j : Fin s) (r : ℕ) (σ σ' : Fin r → ℕ), Function.Injective σ → Function.Injective σ' →
    ∀ E : Set (Fin r → ℝ), MeasurableSet E →
      cond μ (S j) {ω | (fun i => L (σ i) ω) ∈ E} =
        cond μ (S j) {ω | (fun i => L (σ' i) ω) ∈ E}) ∧
  (∀ (j : Fin s) (B : Set ℝ), MeasurableSet B → cond μ (S j) (L 0 ⁻¹' B) ≠ 0 →
    ∀ ℓ : ℕ, cond μ (S j) {ω | ∀ i < ℓ, L i ω ∈ B} ≠ 0)

lemma exchPos_of_admissible (hP : CondProb μ S) {L : ℕ → Ω → ℝ} (hL : Admissible μ S L) :
    ExchPos μ S L :=
  ⟨hL.1, fun j _ σ σ' hσ hσ' _ hE => adm_law hP hL j σ σ' hσ hσ' hE,
    fun j _ hB h ℓ => adm_joint_pos hP hL j hB h ℓ⟩

lemma exch_marginal {L : ℕ → Ω → ℝ} (hL : ExchPos μ S L) (j : Fin s)
    (i : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    cond μ (S j) (L i ⁻¹' B) = cond μ (S j) (L 0 ⁻¹' B) :=
  hL.2.1 j 1 (fun _ => i) (fun _ => 0)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    {v | v 0 ∈ B} (measurable_pi_apply 0 hB)

/-! ### Essential bounds -/

lemma ess_lower (ν : Measure Ω) [IsProbabilityMeasure ν] (Y : Ω → ℝ)
    (hY : ∀ ω, Y ω ∈ Icc (0:ℝ) 1) :
    ∃ a : ℝ, ν {ω | Y ω < a} = 0 ∧ ∀ ε > 0, ν {ω | Y ω < a + ε} ≠ 0 := by
  set G : Set ℝ := {a | ν {ω | Y ω < a} = 0} with hG
  have h0 : (0:ℝ) ∈ G := by
    show ν {ω | Y ω < 0} = 0
    have : {ω | Y ω < 0} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact (hY ω).1
    rw [this, measure_empty]
  have hbdd : BddAbove G := by
    refine ⟨1, fun a ha => ?_⟩
    by_contra hc
    push Not at hc
    have : {ω | Y ω < a} = univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]; linarith [(hY ω).2]
    have ha' : ν {ω | Y ω < a} = 0 := ha
    rw [this, measure_univ] at ha'
    exact one_ne_zero ha'
  refine ⟨sSup G, ?_, ?_⟩
  · have hset : {ω | Y ω < sSup G} = ⋃ n : ℕ, {ω | Y ω < sSup G - 1 / ((n:ℝ) + 1)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
    rw [hset, measure_iUnion_null_iff]
    intro n
    have hlt : sSup G - 1 / ((n:ℝ) + 1) < sSup G := by
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      linarith
    obtain ⟨a', ha', hlt'⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hlt
    exact measure_mono_null (fun ω (hω : Y ω < sSup G - 1 / ((n:ℝ) + 1)) =>
      (show Y ω < a' from lt_trans hω hlt')) ha'
  · intro ε hε h
    have : sSup G + ε ≤ sSup G := le_csSup hbdd h
    linarith

lemma ess_upper (ν : Measure Ω) [IsProbabilityMeasure ν] (Y : Ω → ℝ)
    (hY : ∀ ω, Y ω ∈ Icc (0:ℝ) 1) :
    ∃ b : ℝ, ν {ω | b < Y ω} = 0 ∧ ∀ ε > 0, ν {ω | b - ε < Y ω} ≠ 0 := by
  obtain ⟨a, ha, hpos⟩ := ess_lower ν (fun ω => 1 - Y ω)
    (fun ω => ⟨by linarith [(hY ω).2], by linarith [(hY ω).1]⟩)
  refine ⟨1 - a, ?_, ?_⟩
  · have : {ω | 1 - a < Y ω} = {ω | 1 - Y ω < a} := by
      ext ω; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [this]; exact ha
  · intro ε hε
    have : {ω | 1 - a - ε < Y ω} = {ω | 1 - Y ω < a + ε} := by
      ext ω; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [this]; exact hpos ε hε

/-! ### The tranche map -/

lemma T_mono {K : ℝ} (hK : K < 1) {x y : ℝ} (h : x ≤ y) : T K x ≤ T K y := by
  unfold T
  exact div_le_div_of_nonneg_right (max_le_max (by linarith) le_rfl) (by linarith)

lemma T_add_le {K : ℝ} (hK : K < 1) (x : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    T K (x + η) ≤ T K x + η / (1 - K) := by
  unfold T
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply max_le
  · linarith [le_max_left (x - K) 0]
  · linarith [le_max_right (x - K) 0]

lemma T_mem {K : ℝ} (hK0 : 0 ≤ K) (hK : K < 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    T K x ∈ Icc (0:ℝ) 1 := by
  unfold T
  constructor
  · exact div_nonneg (le_max_right _ _) (by linarith)
  · rw [div_le_one (by linarith)]
    exact max_le (by linarith [hx.2]) (by linarith)

lemma T_measurable (K : ℝ) : Measurable (T K) := by
  unfold T
  exact ((measurable_id.sub_const K).max measurable_const).div_const _

lemma T_jensen {K : ℝ} (hK : K < 1) {n : ℕ} (a : Fin (n+1) → ℝ) :
    T K ((∑ k, a k) / ((n:ℝ) + 1)) ≤ (∑ k, T K (a k)) / ((n:ℝ) + 1) := by
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hK' : (0:ℝ) < 1 - K := by linarith
  have e : (∑ k, T K (a k)) / ((n:ℝ) + 1) =
      ((∑ k, max (a k - K) 0) / ((n:ℝ) + 1)) / (1 - K) := by
    unfold T
    rw [← Finset.sum_div]
    ring
  rw [e]
  unfold T
  apply div_le_div_of_nonneg_right _ hK'.le
  apply max_le
  · rw [le_div_iff₀ hn]
    have : ∑ k, (a k - K) ≤ ∑ k, max (a k - K) 0 :=
      Finset.sum_le_sum (fun k _ => le_max_left _ _)
    rw [Finset.sum_sub_distrib] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    rw [sub_mul, div_mul_cancel₀ _ hn.ne']
    linarith
  · exact div_nonneg (Finset.sum_nonneg (fun k _ => le_max_right _ _)) hn.le

/-! ### The main step -/

/-- leave-one-out tranche variables `X_k = T_K(L^{(ℓ)}_{-k})`, `ℓ = n+2` -/
def Xk (L : ℕ → Ω → ℝ) (K : ℝ) (n : ℕ) (k : Fin (n+2)) : Ω → ℝ :=
  fun ω => T K ((∑ i : Fin (n+1), L ((k.succAbove i : Fin (n+2)) : ℕ) ω) / ((n:ℝ) + 1))

lemma pool_eq_fin (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    pool L (n+1) ω = (∑ i : Fin (n+1), L (i : ℕ) ω) / ((n:ℝ) + 1) := by
  unfold pool
  rw [Fin.sum_univ_eq_sum_range (fun i => L i ω) (n+1)]
  push_cast
  rfl

lemma pool_eq_mean_loo (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    pool L (n+2) ω = (∑ k : Fin (n+2), (∑ i : Fin (n+1), L ((k.succAbove i : Fin (n+2)) : ℕ) ω)
      / ((n:ℝ) + 1)) / (((n+1 : ℕ) : ℝ) + 1) := by
  rw [pool_eq_fin L (n+1) ω]
  have h : ∀ k : Fin (n+2), ∑ i : Fin (n+1), L ((k.succAbove i : Fin (n+2)) : ℕ) ω =
      (∑ i : Fin (n+2), L (i : ℕ) ω) - L (k : ℕ) ω := by
    intro k
    rw [Fin.sum_univ_succAbove (fun i : Fin (n+2) => L (i : ℕ) ω) k]
    ring
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem pool_step (hP : CondProb μ S) {g : (Fin s → ℝ) → ℝ} (hg : SDist g) (hC : CStar g)
    {L : ℕ → Ω → ℝ} (hL : ExchPos μ S L) {K : ℝ} (hK0 : 0 ≤ K) (hK : K < 1) (n : ℕ) :
    rho μ S g (fun ω => T K (pool L (n+2) ω)) ≤ rho μ S g (fun ω => T K (pool L (n+1) ω)) := by
  have hK' : (0:ℝ) < 1 - K := by linarith
  have hLm : ∀ i, Measurable (L i) := fun i => (hL.1 i).1
  have hL01 : ∀ i ω, L i ω ∈ Icc (0:ℝ) 1 := fun i => (hL.1 i).2
  -- Step 1
  have step1 : rho μ S g (fun ω => T K (pool L (n+2) ω)) ≤ rho μ S g (mean (Xk L K n)) := by
    apply rho_mono hP hg
    intro ω
    rw [pool_eq_mean_loo]
    exact T_jensen hK _
  -- measurability and range of the X_k
  have hXm : ∀ k, Measurable (Xk L K n k) := fun k =>
    (T_measurable K).comp ((Finset.measurable_sum _ (fun i _ => hLm _)).div_const _)
  have hX01 : ∀ k ω, Xk L K n k ω ∈ Icc (0:ℝ) 1 := fun k ω =>
    T_mem hK0 hK ⟨le_mean (fun i => (hL01 _ ω).1), mean_le (fun i => (hL01 _ ω).2)⟩
  -- Step 2: joint contact
  have hJ : JC μ S (Xk L K n) := by
    intro j
    have := hP j
    obtain ⟨a, ha0, hapos⟩ := ess_lower (cond μ (S j)) (L 0) (hL01 0)
    obtain ⟨b, hb0, hbpos⟩ := ess_upper (cond μ (S j)) (L 0) (hL01 0)
    have hae : ∀ᵐ ω ∂(cond μ (S j)), ∀ i : ℕ, a ≤ L i ω ∧ L i ω ≤ b := by
      rw [ae_all_iff]
      intro i
      have h1 : cond μ (S j) {ω | L i ω < a} = 0 := by
        have := exch_marginal hL j i (measurableSet_Iio (a := a))
        exact this.trans ha0
      have h2 : cond μ (S j) {ω | b < L i ω} = 0 := by
        have := exch_marginal hL j i (measurableSet_Ioi (a := b))
        exact this.trans hb0
      have h1' : ∀ᵐ ω ∂(cond μ (S j)), ¬ L i ω < a := ae_iff.2 (by simpa using h1)
      have h2' : ∀ᵐ ω ∂(cond μ (S j)), ¬ b < L i ω := ae_iff.2 (by simpa using h2)
      filter_upwards [h1', h2'] with ω c1 c2
      exact ⟨not_lt.1 c1, not_lt.1 c2⟩
    refine ⟨T K a, T K b, ?_, ?_, ?_⟩
    · filter_upwards [hae] with ω hω k
      exact ⟨T_mono hK (le_mean (fun i => (hω _).1)), T_mono hK (mean_le (fun i => (hω _).2))⟩
    · intro ε hε
      set η := ε * (1 - K) / 2 with hη
      have hη0 : 0 < η := by positivity
      have hjoint := hL.2.2 j _ (measurableSet_Iio (a := a + η)) (hapos η hη0) (n+2)
      intro h0
      apply hjoint
      apply measure_mono_null _ h0
      intro ω hω k
      have hlt : (∑ i : Fin (n+1), L ((k.succAbove i : Fin (n+2)) : ℕ) ω) / ((n:ℝ) + 1)
          < a + η := mean_lt (fun i => hω _ (Fin.is_lt _))
      have h1 := T_mono hK hlt.le
      have h2 := T_add_le hK a hη0.le
      have h3 : η / (1 - K) = ε / 2 := by rw [hη]; field_simp
      show Xk L K n k ω < T K a + ε
      unfold Xk
      linarith
    · intro ε hε
      set η := ε * (1 - K) / 2 with hη
      have hη0 : 0 < η := by positivity
      have hjoint := hL.2.2 j _ (measurableSet_Ioi (a := b - η)) (hbpos η hη0) (n+2)
      intro h0
      apply hjoint
      apply measure_mono_null _ h0
      intro ω hω k
      have hlt : b - η < (∑ i : Fin (n+1), L ((k.succAbove i : Fin (n+2)) : ℕ) ω) /
          ((n:ℝ) + 1) := lt_mean (fun i => hω _ (Fin.is_lt _))
      have h1 := T_mono hK hlt.le
      have h2 := T_add_le hK (b - η) hη0.le
      rw [sub_add_cancel] at h2
      have h3 : η / (1 - K) = ε / 2 := by rw [hη]; field_simp
      show T K b - ε < Xk L K n k ω
      unfold Xk
      linarith
  -- Step 3
  have step2 := contactJensen hP hg hC (n+1) (Xk L K n) hXm hX01 hJ
  have step3 : ∀ k, rho μ S g (Xk L K n k) = rho μ S g (fun ω => T K (pool L (n+1) ω)) := by
    intro k
    apply rho_congr
    intro t
    funext j
    unfold surv
    simp only [measureReal_def]
    congr 1
    set E : Set (Fin (n+1) → ℝ) := {v | t < T K ((∑ i, v i) / ((n:ℝ) + 1))} with hE
    have hEm : MeasurableSet E :=
      measurableSet_lt measurable_const ((T_measurable K).comp
        ((Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).div_const _))
    have h := hL.2.1 j _ (fun i : Fin (n+1) => ((k.succAbove i : Fin (n+2)) : ℕ))
      (fun i : Fin (n+1) => (i : ℕ))
      (Fin.val_injective.comp Fin.succAbove_right_injective) Fin.val_injective E hEm
    have e2 : {ω | t < T K (pool L (n+1) ω)} = {ω | (fun i : Fin (n+1) => L (i : ℕ) ω) ∈ E} := by
      ext ω
      simp only [mem_ofPred_eq, hE, pool_eq_fin]
    rw [e2, ← h]
    rfl
  calc rho μ S g (fun ω => T K (pool L (n+2) ω))
      ≤ rho μ S g (mean (Xk L K n)) := step1
    _ ≤ (∑ k, rho μ S g (Xk L K n k)) / (((n+1 : ℕ) : ℝ) + 1) := step2
    _ = rho μ S g (fun ω => T K (pool L (n+1) ω)) := by
        simp_rw [step3]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

/-- Sufficiency for every sequence with the two properties `ExchPos` (this covers sequences
that are conditionally i.i.d. given an arbitrary `Z_j`). -/
theorem cstar_pool_exch (hP : CondProb μ S) {g : (Fin s → ℝ) → ℝ} (hg : SDist g)
    (hC : CStar g) {L : ℕ → Ω → ℝ} (hL : ExchPos μ S L) (ℓ ℓ' : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ ℓ')
    {K : ℝ} (hK0 : 0 ≤ K) (hK : K < 1) :
    rho μ S g (fun ω => T K (pool L ℓ' ω)) ≤ rho μ S g (fun ω => T K (pool L ℓ ω)) := by
  induction ℓ', h2 using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact le_trans (pool_step hP hg hC hL hK0 hK n) ih

/-- Sufficiency (v) ⇒ (i): (C*) implies [S-PE], for every S-distortion function. -/
theorem cstar_implies_spe (hP : CondProb μ S) {g : (Fin s → ℝ) → ℝ} (hg : SDist g)
    (hC : CStar g) : SPE μ S g :=
  fun _ hL ℓ ℓ' h1 h2 _ hK0 hK =>
    cstar_pool_exch hP hg hC (exchPos_of_admissible hP hL) ℓ ℓ' h1 h2 hK0 hK

end RMPoolSuff
