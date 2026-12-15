/-
eq:ups:red (opus/red worker, 11-12 Dec 2026): shared definitions and elementary lemmas.

Objects of APPROACH/claims/eq.tex (notation section and subsection eq:ups), on top of
EqBase (eq/lib, unchanged): `rho μ w Y = ∫_0^∞ w(P(Y>t)) dt`, `IsWeight`, `IsAlloc`, `IsCavex`,
`IsConcEnv`, `gammaSet`.
* `ER μ`            : a random variable `U` uniform on `[0,1]` (assumption ER for constant wealth)
* `Dn n`            : the simplex `Δ_n = {p ∈ ℝ^n_+ : Σ p_i = 1}`
* `what w p`        : `ŵ(p) = (w(p_1),...,w(p_n))`
* `Cset w n`        : `conv ŵ(Δ_n) - ℝ^n_+`
* `Qv`, `Valid`, `util` : finite "slot" data describing a mixture of nested jackpot partitions
  (used for the realisation of hull points; see RedNest).
-/
import Mathlib
import EqBase

open MeasureTheory Set Filter Topology

namespace EqUpsRedOpus
open EqBase

section defs
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Assumption ER for a constant total wealth: there is a random variable uniform on `[0,1]`. -/
def ER (μ : Measure Ω) : Prop :=
  ∃ U : Ω → ℝ, Measurable U ∧ μ.map U = volume.restrict (Icc (0:ℝ) 1)

/-- the simplex `Δ_n` -/
def Dn (n : ℕ) : Set (Fin n → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- `ŵ(p) = (w(p_1), …, w(p_n))` -/
def what {n : ℕ} (w : ℝ → ℝ) (p : Fin n → ℝ) : Fin n → ℝ := fun i => w (p i)

/-- `conv ŵ(Δ_n) - ℝ^n_+` -/
def Cset (w : ℝ → ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {v | ∃ c ∈ convexHull ℝ ((what w) '' Dn n), v ≤ c}

/-- winning probability of agent `i` in layer `k` of slot data: the designated agent `b k` takes
the complement of the other agents' sets. -/
noncomputable def Qv {K n : ℕ} (b : Fin K → Fin n) (s : Fin K → Fin n → ℝ) (k : Fin K)
    (i : Fin n) : ℝ :=
  if i = b k then 1 - ∑ j ∈ Finset.univ.erase (b k), s k j else s k i

/-- valid slot data: layer weights `θ ∈ Δ_K`, slot lengths `G` with `Σ G ≤ 1`, small winning
probabilities `s k i ≤ G i` (agents other than the designated one), and, for two layers with the
same designated agent, the other agents' probabilities ordered the same way. -/
def Valid {K n : ℕ} (b : Fin K → Fin n) (θ : Fin K → ℝ) (s : Fin K → Fin n → ℝ)
    (G : Fin n → ℝ) : Prop :=
  (∀ k, 0 ≤ θ k) ∧ ∑ k, θ k = 1 ∧ (∀ k i, 0 ≤ s k i) ∧ (∀ k i, s k i ≤ 1) ∧
  (∀ k i, i ≠ b k → s k i ≤ G i) ∧ (∀ i, 0 ≤ G i) ∧ ∑ i, G i ≤ 1 ∧
  (∀ k k', b k = b k' → (∀ i, i ≠ b k → s k i ≤ s k' i) ∨ (∀ i, i ≠ b k → s k' i ≤ s k i))

/-- utility vector of the mixture described by slot data -/
noncomputable def util {K n : ℕ} (w : ℝ → ℝ) (b : Fin K → Fin n) (θ : Fin K → ℝ)
    (s : Fin K → Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ k, θ k * w (Qv b s k i)

end defs

/-! ## Elementary facts -/

lemma weight_mem {w : ℝ → ℝ} (hw : IsWeight w) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ w s ∧ w s ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have := hw.mono ⟨le_rfl, zero_le_one⟩ hs hs.1
    rw [hw.zero] at this; exact this
  · have := hw.mono hs ⟨zero_le_one, le_rfl⟩ hs.2
    rw [hw.one] at this; exact this

lemma Dn_mem_Icc {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ Dn n) (i : Fin n) : p i ∈ Icc (0:ℝ) 1 := by
  refine ⟨hp.1 i, ?_⟩
  rw [← hp.2]
  exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

lemma Qv_mem {K n : ℕ} {b : Fin K → Fin n} {θ : Fin K → ℝ} {s : Fin K → Fin n → ℝ}
    {G : Fin n → ℝ} (hV : Valid b θ s G) (k : Fin K) (i : Fin n) : Qv b s k i ∈ Icc (0:ℝ) 1 := by
  obtain ⟨-, -, hs0, hs1, hsG, hG0, hG1, -⟩ := hV
  unfold Qv
  split_ifs with h
  · have hle : ∑ j ∈ Finset.univ.erase (b k), s k j ≤ 1 := by
      calc ∑ j ∈ Finset.univ.erase (b k), s k j ≤ ∑ j ∈ Finset.univ.erase (b k), G j :=
            Finset.sum_le_sum (fun j hj => hsG k j (Finset.ne_of_mem_erase hj))
        _ ≤ ∑ j, G j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun j _ _ => hG0 j)
        _ ≤ 1 := hG1
    have h0 : 0 ≤ ∑ j ∈ Finset.univ.erase (b k), s k j := Finset.sum_nonneg (fun j _ => hs0 k j)
    exact ⟨by linarith, by linarith⟩
  · exact ⟨hs0 k i, hs1 k i⟩

section rho
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : ℝ → ℝ}

lemma rho_bounds [IsProbabilityMeasure μ] (hw : IsWeight w) {Y : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hY : ∀ ω, Y ω ≤ M) : 0 ≤ rho μ w Y ∧ rho μ w Y ≤ M := by
  rw [rho_eq_interval hw.zero hM hY]
  have hi : IntervalIntegrable (fun t => w (surv μ Y t)) volume 0 M :=
    (wsurv_antitone hw Y).intervalIntegrable
  refine ⟨intervalIntegral.integral_nonneg hM (fun t _ => (weight_mem hw (surv_mem t)).1), ?_⟩
  calc ∫ t in (0:ℝ)..M, w (surv μ Y t) ≤ ∫ t in (0:ℝ)..M, (1:ℝ) :=
        intervalIntegral.integral_mono_on hM hi intervalIntegrable_const
          (fun t _ => (weight_mem hw (surv_mem t)).2)
    _ = M := by simp

lemma rho_mono [IsProbabilityMeasure μ] (hw : IsWeight w) {Y Y' : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hYY : ∀ ω, Y ω ≤ Y' ω) (hY' : ∀ ω, Y' ω ≤ M) : rho μ w Y ≤ rho μ w Y' := by
  rw [rho_eq_interval hw.zero hM (fun ω => (hYY ω).trans (hY' ω)), rho_eq_interval hw.zero hM hY']
  refine intervalIntegral.integral_mono_on hM (wsurv_antitone hw Y).intervalIntegrable
    (wsurv_antitone hw Y').intervalIntegrable (fun t _ => ?_)
  refine hw.mono (surv_mem t) (surv_mem t) ?_
  exact measureReal_mono (fun ω (hω : t < Y ω) => lt_of_lt_of_le hω (hYY ω))

lemma rho_smul (Y : Ω → ℝ) {c : ℝ} (hc : 0 < c) :
    rho μ w (fun ω => c * Y ω) = c * rho μ w Y := by
  unfold rho surv
  have hset : ∀ t, {ω | t < c * Y ω} = {ω | c⁻¹ * t < Y ω} := by
    intro t
    ext ω
    simp only [mem_setOf_eq]
    rw [inv_mul_lt_iff₀ hc]
  simp_rw [hset]
  rw [integral_comp_mul_left_Ioi (fun s => w (μ.real {ω | s < Y ω})) 0 (inv_pos.2 hc),
    mul_zero, inv_inv, smul_eq_mul]

end rho

/-- probability that a uniform variable falls in `[a,b)` -/
lemma prob_Ico {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U : Ω → ℝ} (hU : Measurable U) (hUlaw : μ.map U = volume.restrict (Icc (0:ℝ) 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    μ.real (U ⁻¹' Ico a b) = b - a := by
  rw [measureReal_def, ← Measure.map_apply hU measurableSet_Ico, hUlaw,
    Measure.restrict_apply measurableSet_Ico]
  have hset : Ico a b ∩ Icc (0:ℝ) 1 = Ico a b := by
    ext u
    simp only [mem_inter_iff, mem_Ico, mem_Icc]
    constructor
    · rintro ⟨h, _⟩; exact h
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
  rw [hset, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]

end EqUpsRedOpus
