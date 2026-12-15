/-
eq:ups:two (opus worker): definitions, survival functions, the layer formula and part (a).
The haiku definitions `rho`, `IsWeighting`, `equpsSet` are imported unchanged from
EqUpsTwoBase (a verbatim copy of haiku/two2/eq_ups_two.lean).
-/
import EqUpsTwoBase
import EqUpsTwoHull
open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace EqUpsTwoOpus
open EqUpsTwo

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Assumption ER of eq.tex specialised to a constant total wealth: a random variable `U`
uniform on `[0,1]` (independence from a constant `X` is automatic). -/
def ER (P : Measure Ω) : Prop :=
  ∃ U : Ω → ℝ, Measurable U ∧ P.map U = volume.restrict (Icc (0:ℝ) 1)

/-- An allocation `(Y1, Y2)` of the constant total wealth `x`. -/
def IsAlloc (x : ℝ) (Y1 Y2 : Ω → ℝ) : Prop :=
  Measurable Y1 ∧ Measurable Y2 ∧ (∀ ω, 0 ≤ Y1 ω) ∧ (∀ ω, 0 ≤ Y2 ω) ∧ (∀ ω, Y1 ω + Y2 ω = x)

/-- Survival function `S_Y(t) = P(Y > t)`. -/
noncomputable def surv (P : Measure Ω) (Y : Ω → ℝ) (t : ℝ) : ℝ := P.real {ω | t < Y ω}

/-- RDU functional `ρ_w(u(Y))`. -/
noncomputable def rduU (w u : ℝ → ℝ) (P : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  rho w P (fun ω => u (Y ω))

/-- UPS for two RDU agents. -/
def rduSet (P : Measure Ω) (x : ℝ) (w1 w2 u1 u2 : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {v | ∃ Y1 Y2 : Ω → ℝ, IsAlloc x Y1 Y2 ∧ v = (rduU w1 u1 P Y1, rduU w2 u2 P Y2)}

/-- `K = UPS - ℝ²₊`. -/
def KSet (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := lowerSet2 S

/-- Pareto optimality of an allocation for functionals `U1`, `U2`. -/
def IsPO (U1 U2 : (Ω → ℝ) → ℝ) (x : ℝ) (Y1 Y2 : Ω → ℝ) : Prop :=
  IsAlloc x Y1 Y2 ∧ ¬ ∃ Z1 Z2 : Ω → ℝ, IsAlloc x Z1 Z2 ∧ U1 Y1 ≤ U1 Z1 ∧ U2 Y2 ≤ U2 Z2 ∧
    (U1 Y1 < U1 Z1 ∨ U2 Y2 < U2 Z2)

/-- `λ`-optimality: the allocation maximises `λ1 U1 + λ2 U2` over all allocations. -/
def IsLamOpt (U1 U2 : (Ω → ℝ) → ℝ) (x l1 l2 : ℝ) (Y1 Y2 : Ω → ℝ) : Prop :=
  IsAlloc x Y1 Y2 ∧ ∀ Z1 Z2 : Ω → ℝ, IsAlloc x Z1 Z2 →
    l1 * U1 Z1 + l2 * U2 Z2 ≤ l1 * U1 Y1 + l2 * U2 Y2

/-- Jackpot allocation `(x 1_A, x 1_{A^c})` (almost surely). -/
def IsJackpot (P : Measure Ω) (x : ℝ) (Y1 Y2 : Ω → ℝ) : Prop :=
  ∃ A : Set Ω, MeasurableSet A ∧ Y1 =ᵐ[P] A.indicator (fun _ => x) ∧
    Y2 =ᵐ[P] Aᶜ.indicator (fun _ => x)

lemma equpsSet_eq (P : Measure Ω) (x : ℝ) (w1 w2 : ℝ → ℝ) :
    equpsSet P x w1 w2 = {v | ∃ Y1 Y2 : Ω → ℝ, IsAlloc x Y1 Y2 ∧ v = (rho w1 P Y1, rho w2 P Y2)} := by
  ext v
  simp only [equpsSet, IsAlloc, mem_setOf_eq, and_assoc]

/-! ## Survival functions -/

section surv
variable (P : Measure Ω) [IsProbabilityMeasure P]

lemma surv_nonneg (Y : Ω → ℝ) (t : ℝ) : 0 ≤ surv P Y t := measureReal_nonneg

lemma surv_le_one (Y : Ω → ℝ) (t : ℝ) : surv P Y t ≤ 1 := measureReal_le_one

lemma surv_mem (Y : Ω → ℝ) (t : ℝ) : surv P Y t ∈ Icc (0:ℝ) 1 :=
  ⟨surv_nonneg P Y t, surv_le_one P Y t⟩

lemma surv_anti (Y : Ω → ℝ) : Antitone (surv P Y) := by
  intro s t hst
  exact measureReal_mono (fun ω hω => lt_of_le_of_lt hst hω) (measure_ne_top P _)

lemma surv_eq_zero {Y : Ω → ℝ} {x : ℝ} (hY : ∀ ω, Y ω ≤ x) {t : ℝ} (ht : x ≤ t) :
    surv P Y t = 0 := by
  have : {ω | t < Y ω} = ∅ := by
    ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
    exact (hY ω).trans ht
  simp [surv, this]

lemma surv_eq_one {Y : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω) {t : ℝ} (ht : t < 0) :
    surv P Y t = 1 := by
  have : {ω | t < Y ω} = univ := by
    ext ω; simp only [mem_setOf_eq, mem_univ, iff_true]
    exact lt_of_lt_of_le ht (hY ω)
  simp [surv, this]

/-- Right-continuity of the survival function. -/
lemma surv_right_cont (Y : Ω → ℝ) (t a : ℝ) (ha : a < surv P Y t) :
    ∃ ε > 0, a < surv P Y (t + ε) := by
  by_cases ha0 : a < 0
  · exact ⟨1, one_pos, lt_of_lt_of_le ha0 (surv_nonneg P Y _)⟩
  push Not at ha0
  set s : ℕ → Set Ω := fun n => {ω | t + 1 / ((n:ℝ) + 1) < Y ω} with hs
  have hmono : Monotone s := by
    intro m n hmn ω hω
    simp only [hs, mem_setOf_eq] at hω ⊢
    have : 1 / ((n:ℝ) + 1) ≤ 1 / ((m:ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hU : (⋃ n, s n) = {ω | t < Y ω} := by
    ext ω
    simp only [hs, mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨n, hn⟩
      have : 0 < 1 / ((n:ℝ) + 1) := by positivity
      linarith
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨n, by linarith⟩
  have hT := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU] at hT
  have hlt : ENNReal.ofReal a < P {ω | t < Y ω} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).2 ha
  obtain ⟨n, hn⟩ := (hT.eventually_const_lt hlt).exists
  refine ⟨1 / ((n:ℝ) + 1), by positivity, ?_⟩
  simp only [Function.comp_apply] at hn
  have := (ENNReal.ofReal_lt_iff_lt_toReal ha0 (measure_ne_top P _)).1 hn
  exact this

lemma comp_anti {w : ℝ → ℝ} (hw : IsWeighting w) (Y : Ω → ℝ) :
    Antitone (fun t => w (surv P Y t)) := fun s t hst =>
  hw.1 (surv_mem P Y t) (surv_mem P Y s) (surv_anti P Y hst)

lemma comp_mono {w : ℝ → ℝ} (hw : IsWeighting w) (Y : Ω → ℝ) :
    Monotone (fun t => w (1 - surv P Y t)) := by
  intro s t hst
  have h1 := surv_mem P Y s
  have h2 := surv_mem P Y t
  exact hw.1 ⟨by linarith [h1.2], by linarith [h1.1]⟩ ⟨by linarith [h2.2], by linarith [h2.1]⟩
    (by linarith [surv_anti P Y hst])

end surv

lemma w_mem {w : ℝ → ℝ} (hw : IsWeighting w) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    w s ∈ Icc (0:ℝ) 1 := hw.2.1 hs

/-- A function on `ℝ` that is antitone and vanishes from `B` on is integrable on `(0,∞)`. -/
lemma integrableOn_Ioi_of_antitone {f : ℝ → ℝ} (hf : Antitone f) (B : ℝ)
    (h0 : ∀ t, B ≤ t → f t = 0) : IntegrableOn f (Ioi 0) := by
  set B' := max B 0
  have h1 : IntegrableOn f (Icc 0 B') :=
    (hf.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h2 : IntegrableOn f (Ioi B') :=
    (integrableOn_zero).congr_fun (fun t ht => (h0 t ((le_max_left B 0).trans ht.le)).symm)
      measurableSet_Ioi
  refine (h1.union h2).mono_set fun t ht => ?_
  by_cases htB : t ≤ B'
  · exact Or.inl ⟨le_of_lt ht, htB⟩
  · exact Or.inr (not_le.1 htB)

/-! ## Layer formula for an allocation of a constant -/

section layer
variable (P : Measure Ω) [IsProbabilityMeasure P]

lemma rho_eq_Ioc {w : ℝ → ℝ} (hw : IsWeighting w) {Y : Ω → ℝ} {x : ℝ} (hx : 0 < x)
    (hY : ∀ ω, Y ω ≤ x) : rho w P Y = ∫ t in Ioc 0 x, w (surv P Y t) := by
  unfold rho
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_
  intro t ht
  have htx : x ≤ t := by
    by_contra h
    exact ht.2 ⟨ht.1, (not_le.1 h).le⟩
  have := surv_eq_zero P hY htx
  simp only [surv] at this
  rw [this, hw.2.2.1]

lemma integrableOn_w {w : ℝ → ℝ} (hw : IsWeighting w) (Y : Ω → ℝ) (x : ℝ) :
    IntegrableOn (fun t => w (surv P Y t)) (Ioc 0 x) :=
  ((comp_anti P hw Y).antitoneOn _).integrableOn_isCompact isCompact_Icc |>.mono_set
    Ioc_subset_Icc_self

lemma integrableOn_w2 {w : ℝ → ℝ} (hw : IsWeighting w) (Y : Ω → ℝ) (x : ℝ) :
    IntegrableOn (fun t => w (1 - surv P Y t)) (Ioc 0 x) :=
  ((comp_mono P hw Y).monotoneOn _).integrableOn_isCompact isCompact_Icc |>.mono_set
    Ioc_subset_Icc_self

/-- Layer formula, agent 1. -/
theorem layer1 {w1 : ℝ → ℝ} (hw1 : IsWeighting w1) {x : ℝ} (hx : 0 < x) {Y1 Y2 : Ω → ℝ}
    (hA : IsAlloc x Y1 Y2) : rho w1 P Y1 = ∫ t in Ioc 0 x, w1 (surv P Y1 t) :=
  rho_eq_Ioc P hw1 hx (fun ω => by linarith [hA.2.2.2.2 ω, hA.2.2.2.1 ω])

/-- Layer formula, agent 2: `U2 = ∫_0^x w2(1 - S_{Y1}(r)) dr`. -/
theorem layer2 {w2 : ℝ → ℝ} (hw2 : IsWeighting w2) {x : ℝ} (hx : 0 < x) {Y1 Y2 : Ω → ℝ}
    (hA : IsAlloc x Y1 Y2) : rho w2 P Y2 = ∫ t in Ioc 0 x, w2 (1 - surv P Y1 t) := by
  rw [rho_eq_Ioc P hw2 hx (fun ω => by linarith [hA.2.2.2.2 ω, hA.2.2.1 ω])]
  set g : ℝ → ℝ := fun r => w2 (P.real {ω | Y1 ω < r}) with hg
  have h1 : ∀ t, w2 (surv P Y2 t) = g (x - t) := by
    intro t
    simp only [surv, hg]
    congr 2
    ext ω
    simp only [mem_setOf_eq]
    have := hA.2.2.2.2 ω
    constructor <;> intro h <;> linarith
  simp_rw [h1]
  rw [← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_comp_sub_left g x,
    sub_self, sub_zero, intervalIntegral.integral_of_le hx.le]
  refine integral_congr_ae ?_
  have := complementary_tail P (volume : Measure ℝ) Y1 hA.1
  filter_upwards [ae_restrict_of_ae this] with t ht
  simp only [hg, surv]
  rw [ht]

/-- The utility vector of an allocation is the integral of `φ(S(t))` over `(0,x]`. -/
theorem layer_pair {w1 w2 : ℝ → ℝ} (hw1 : IsWeighting w1) (hw2 : IsWeighting w2) {x : ℝ}
    (hx : 0 < x) {Y1 Y2 : Ω → ℝ} (hA : IsAlloc x Y1 Y2) :
    (rho w1 P Y1, rho w2 P Y2) =
      ∫ t in Ioc 0 x, (w1 (surv P Y1 t), w2 (1 - surv P Y1 t)) := by
  rw [integral_pair (integrableOn_w P hw1 Y1 x) (integrableOn_w2 P hw2 Y1 x),
    layer1 P hw1 hx hA, layer2 P hw2 hx hA]

end layer

/-! ## Part (a) -/

/-- Forward inclusion of part (a): `UPS(x) ⊆ x · conv{(w1(s), w2(1-s))}`. -/
theorem forward_inclusion (P : Measure Ω) [IsProbabilityMeasure P] {x : ℝ} (hx : 0 < x)
    {w1 w2 : ℝ → ℝ} (hw1 : IsWeighting w1) (hw2 : IsWeighting w2) :
    equpsSet P x w1 w2 ⊆ x • convexHull ℝ ((fun s => (w1 s, w2 (1 - s))) '' Icc (0:ℝ) 1) := by
  intro v hv
  rw [equpsSet_eq] at hv
  obtain ⟨Y1, Y2, hA, rfl⟩ := hv
  rw [layer_pair P hw1 hw2 hx hA]
  set μ : Measure ℝ := volume.restrict (Ioc 0 x)
  have hμreal : μ.real univ = x := by
    simp only [μ, measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx.le]
  have hμ : μ ≠ 0 := by
    intro h
    have : μ.real univ = 0 := by rw [h]; simp
    linarith
  have hint : Integrable (fun t => (w1 (surv P Y1 t), w2 (1 - surv P Y1 t))) μ :=
    (integrableOn_w P hw1 Y1 x).prodMk (integrableOn_w2 P hw2 Y1 x)
  have hmem := mean_mem_convexHull2 μ hμ _ hint ((fun s => (w1 s, w2 (1 - s))) '' Icc (0:ℝ) 1)
    (Eventually.of_forall fun t => ⟨surv P Y1 t, surv_mem P Y1 t, rfl⟩)
  rw [hμreal] at hmem
  have hx0 : x ≠ 0 := hx.ne'
  have := Set.smul_mem_smul_set (a := x) hmem
  rwa [smul_smul, mul_inv_cancel₀ hx0, one_smul] at this

/-- Part (a): `UPS(x) = x · conv{(w1(s), w2(1-s)) : s ∈ [0,1]}`, and `UPS(x)` is convex. -/
theorem part_a (P : Measure Ω) [IsProbabilityMeasure P] (hER : ER P) {x : ℝ} (hx : 0 < x)
    {w1 w2 : ℝ → ℝ} (hw1 : IsWeighting w1) (hw2 : IsWeighting w2) :
    equpsSet P x w1 w2 = x • convexHull ℝ ((fun s => (w1 s, w2 (1 - s))) '' Icc (0:ℝ) 1) ∧
      Convex ℝ (equpsSet P x w1 w2) := by
  obtain ⟨U, hU, hUlaw⟩ := hER
  have heq : equpsSet P x w1 w2 =
      x • convexHull ℝ ((fun s => (w1 s, w2 (1 - s))) '' Icc (0:ℝ) 1) := by
    refine Subset.antisymm (forward_inclusion P hx hw1 hw2) ?_
    rintro v ⟨c, hc, rfl⟩
    have := reverse_inclusion P hU hUlaw hx hw1 hw2 c hc
    exact this
  exact ⟨heq, heq ▸ (convex_convexHull ℝ _).smul x⟩

#print axioms surv_right_cont
#print axioms layer1
#print axioms layer2
#print axioms layer_pair
#print axioms forward_inclusion
#print axioms part_a

end EqUpsTwoOpus
