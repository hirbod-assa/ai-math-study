/-
eq:ups:Q, module 1 of 4 (opus/Q worker, 11 Dec 2026): definitions for RDU agents with
heterogeneous weighting functions and utilities, the Choquet integral of a bounded signed
random variable, monotonicity, interval forms, and the separation step
(convex K and Pareto optimal => lambda-optimal).

Document objects (APPROACH/claims/eq.tex, "Setting and notation"):
* S_Y(t) = P(Y > t), rho_w(Y) = int_0^infty w(S_Y(t)) dt, weighting function, allocation:
  taken verbatim from EqBase (`surv`, `rho`, `IsWeight`, `IsAlloc`, `IsJackpot`).
* RDU agent i evaluates Y by rho_{w_i}(u_i(Y)).  For utilities that may take negative values
  (part (i) allows arbitrary increasing u_i) we use the Choquet integral
  `choq μ w V = ∫_{t>0} w(S_V(t)) dt - ∫_{t≤0} (1 - w(S_V(t))) dt`, which equals `rho μ w V`
  whenever V ≥ 0 (`choq_eq_rho`), i.e. it is the document's rho_w on its domain.
* UPS, K = UPS - R^n_+, Pareto optimum, lambda-optimal: `UPSr`, `Kr`, `IsPOr`, `IsLamOptr`
  (same shape as EqBase.UPS/Kset/IsPO/IsLamOpt, with agent-dependent w_i, u_i).
-/
import EqBase
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Independence.Basic

open MeasureTheory Set Filter EqBase

namespace EqUpsQFull

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Choquet integral of a (bounded, possibly signed) random variable with respect to `w ∘ P`. -/
noncomputable def choq (μ : Measure Ω) (w : ℝ → ℝ) (V : Ω → ℝ) : ℝ :=
  (∫ t in Ioi (0:ℝ), w (surv μ V t)) - ∫ t in Iic (0:ℝ), (1 - w (surv μ V t))

/-- RDU value `ρ_w(u(Y))` of agent with weighting `w` and utility `u`. -/
noncomputable def rdu (μ : Measure Ω) (w u : ℝ → ℝ) (Y : Ω → ℝ) : ℝ :=
  choq μ w (fun ω => u (Y ω))

/-- utility possibility set for RDU agents `(w i, u i)` -/
def UPSr {n : ℕ} (μ : Measure Ω) (w u : Fin n → ℝ → ℝ) (X : Ω → ℝ) : Set (Fin n → ℝ) :=
  {v | ∃ Y, IsAlloc X Y ∧ ∀ i, v i = rdu μ (w i) (u i) (Y i)}

/-- `K(X) = UPS(X) - R^n_+` -/
def Kr {n : ℕ} (μ : Measure Ω) (w u : Fin n → ℝ → ℝ) (X : Ω → ℝ) : Set (Fin n → ℝ) :=
  {v | ∃ v' ∈ UPSr μ w u X, v ≤ v'}

/-- Pareto optimal allocation -/
def IsPOr {n : ℕ} (μ : Measure Ω) (w u : Fin n → ℝ → ℝ) (X : Ω → ℝ)
    (Y : Fin n → Ω → ℝ) : Prop :=
  IsAlloc X Y ∧ ¬ ∃ Z, IsAlloc X Z ∧ (∀ i, rdu μ (w i) (u i) (Y i) ≤ rdu μ (w i) (u i) (Z i)) ∧
    ∃ i, rdu μ (w i) (u i) (Y i) < rdu μ (w i) (u i) (Z i)

/-- λ-optimal allocation -/
def IsLamOptr {n : ℕ} (μ : Measure Ω) (w u : Fin n → ℝ → ℝ) (X : Ω → ℝ) (lam : Fin n → ℝ)
    (Y : Fin n → Ω → ℝ) : Prop :=
  IsAlloc X Y ∧ ∀ Z, IsAlloc X Z →
    ∑ i, lam i * rdu μ (w i) (u i) (Z i) ≤ ∑ i, lam i * rdu μ (w i) (u i) (Y i)

/-- Assumption ER (as in opus/T2b): a random variable `U`, uniform on `[0,1]`, independent of `X`. -/
def ER (μ : Measure Ω) (X U : Ω → ℝ) : Prop :=
  Measurable U ∧ ProbabilityTheory.IndepFun X U μ ∧ μ.map U = volume.restrict (Icc (0:ℝ) 1)

section lemmas
variable {μ : Measure Ω} {w : ℝ → ℝ}

lemma w_mem (hw : IsWeight w) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : w s ∈ Icc (0:ℝ) 1 := by
  have h0 := hw.mono ⟨le_refl (0:ℝ), zero_le_one⟩ hs hs.1
  have h1 := hw.mono hs ⟨zero_le_one, le_refl (1:ℝ)⟩ hs.2
  rw [hw.zero] at h0; rw [hw.one] at h1
  exact ⟨h0, h1⟩

lemma surv_mono_of_le [IsFiniteMeasure μ] {V V' : Ω → ℝ} (h : ∀ ω, V ω ≤ V' ω) (t : ℝ) :
    surv μ V t ≤ surv μ V' t :=
  measureReal_mono (fun ω (hω : t < V ω) => lt_of_lt_of_le hω (h ω))

/-- `ρ_w` is monotone in the pointwise order (bounded variables). -/
theorem rho_mono [IsProbabilityMeasure μ] (hw : IsWeight w) {V V' : Ω → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hV'M : ∀ ω, V' ω ≤ M) (h : ∀ ω, V ω ≤ V' ω) :
    rho μ w V ≤ rho μ w V' := by
  rw [rho_eq_interval hw.zero hM (fun ω => (h ω).trans (hV'M ω)), rho_eq_interval hw.zero hM hV'M]
  apply intervalIntegral.integral_mono_on hM
    ((wsurv_antitone hw V).intervalIntegrable) ((wsurv_antitone hw V').intervalIntegrable)
  intro t _
  exact hw.mono (surv_mem t) (surv_mem t) (surv_mono_of_le h t)

/-- On nonnegative variables the Choquet integral is the document's `ρ_w`. -/
theorem choq_eq_rho [IsProbabilityMeasure μ] (hw : IsWeight w) {V : Ω → ℝ}
    (hV : ∀ ω, 0 ≤ V ω) : choq μ w V = rho μ w V := by
  unfold choq rho
  have : ∫ t in Iic (0:ℝ), (1 - w (surv μ V t)) = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    have h0 : ∀ t ∈ Iio (0:ℝ), 1 - w (surv μ V t) = 0 := by
      intro t ht
      have : surv μ V t = 1 := by
        unfold surv
        have : {ω | t < V ω} = univ := by
          ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
          exact lt_of_lt_of_le ht (hV ω)
        rw [this, probReal_univ]
      rw [this, hw.one, sub_self]
    rw [setIntegral_congr_fun measurableSet_Iio h0, integral_zero]
  rw [this, sub_zero]

/-- interval form of the Choquet integral for `L ≤ V ≤ H`, `L ≤ 0 ≤ H` -/
theorem choq_eq_interval [IsProbabilityMeasure μ] (hw : IsWeight w) {V : Ω → ℝ} {L H : ℝ}
    (hL0 : L ≤ 0) (hH0 : 0 ≤ H) (hL : ∀ ω, L ≤ V ω) (hH : ∀ ω, V ω ≤ H) :
    choq μ w V = (∫ t in (0:ℝ)..H, w (surv μ V t)) -
      ∫ t in (L - 1)..0, (1 - w (surv μ V t)) := by
  have h1 := rho_eq_interval (μ := μ) hw.zero hH0 hH
  unfold rho at h1
  unfold choq
  rw [h1]
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Iic Ioc_subset_Iic_self]
  refine Eventually.of_forall (fun t ht => ?_)
  have htL : t ≤ L - 1 := by
    simp only [Set.mem_diff, mem_Iic, mem_Ioc, not_and, not_le] at ht
    by_contra hc; push_neg at hc
    exact absurd ht.1 (not_le.mpr (ht.2 hc))
  have : surv μ V t = 1 := by
    unfold surv
    have : {ω | t < V ω} = univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
      linarith [hL ω]
    rw [this, probReal_univ]
  rw [this, hw.one, sub_self]

/-- Concavity in the law: if `S_M = a S_Y + b S_Z` and `w` is concave, then
`choq M ≥ a choq Y + b choq Z` (bounded variables). -/
theorem choq_mixture [IsProbabilityMeasure μ] (hw : IsWeight w) (hwc : ConcaveOn ℝ (Icc 0 1) w)
    {Vm Vy Vz : Ω → ℝ} {L H a b : ℝ} (hL0 : L ≤ 0) (hH0 : 0 ≤ H)
    (hLm : ∀ ω, L ≤ Vm ω) (hHm : ∀ ω, Vm ω ≤ H) (hLy : ∀ ω, L ≤ Vy ω) (hHy : ∀ ω, Vy ω ≤ H)
    (hLz : ∀ ω, L ≤ Vz ω) (hHz : ∀ ω, Vz ω ≤ H) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hS : ∀ t, surv μ Vm t = a * surv μ Vy t + b * surv μ Vz t) :
    a * choq μ w Vy + b * choq μ w Vz ≤ choq μ w Vm := by
  rw [choq_eq_interval hw hL0 hH0 hLm hHm, choq_eq_interval hw hL0 hH0 hLy hHy,
    choq_eq_interval hw hL0 hH0 hLz hHz]
  have iy : IntervalIntegrable (fun t => w (surv μ Vy t)) volume 0 H :=
    (wsurv_antitone hw Vy).intervalIntegrable
  have iz : IntervalIntegrable (fun t => w (surv μ Vz t)) volume 0 H :=
    (wsurv_antitone hw Vz).intervalIntegrable
  have im : IntervalIntegrable (fun t => w (surv μ Vm t)) volume 0 H :=
    (wsurv_antitone hw Vm).intervalIntegrable
  have my : Monotone (fun t => 1 - w (surv μ Vy t)) := fun s t hst => by
    have := wsurv_antitone (μ := μ) hw Vy hst; simp only; linarith
  have mz : Monotone (fun t => 1 - w (surv μ Vz t)) := fun s t hst => by
    have := wsurv_antitone (μ := μ) hw Vz hst; simp only; linarith
  have mm : Monotone (fun t => 1 - w (surv μ Vm t)) := fun s t hst => by
    have := wsurv_antitone (μ := μ) hw Vm hst; simp only; linarith
  have jy : IntervalIntegrable (fun t => 1 - w (surv μ Vy t)) volume (L - 1) 0 :=
    my.intervalIntegrable
  have jz : IntervalIntegrable (fun t => 1 - w (surv μ Vz t)) volume (L - 1) 0 :=
    mz.intervalIntegrable
  have jm : IntervalIntegrable (fun t => 1 - w (surv μ Vm t)) volume (L - 1) 0 :=
    mm.intervalIntegrable
  have hpt : ∀ t, a * w (surv μ Vy t) + b * w (surv μ Vz t) ≤ w (surv μ Vm t) := by
    intro t
    have := hwc.2 (surv_mem (μ := μ) (Y := Vy) t) (surv_mem (μ := μ) (Y := Vz) t) ha hb hab
    simp only [smul_eq_mul] at this
    rw [hS t]; exact this
  have h1 : a * (∫ t in (0:ℝ)..H, w (surv μ Vy t)) + b * (∫ t in (0:ℝ)..H, w (surv μ Vz t)) ≤
      ∫ t in (0:ℝ)..H, w (surv μ Vm t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (iy.const_mul a) (iz.const_mul b)]
    exact intervalIntegral.integral_mono_on hH0 ((iy.const_mul a).add (iz.const_mul b)) im
      (fun t _ => hpt t)
  have h2 : (∫ t in (L-1)..0, (1 - w (surv μ Vm t))) ≤
      a * (∫ t in (L-1)..0, (1 - w (surv μ Vy t))) + b * (∫ t in (L-1)..0, (1 - w (surv μ Vz t))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (jy.const_mul a) (jz.const_mul b)]
    refine intervalIntegral.integral_mono_on (by linarith) jm ((jy.const_mul a).add (jz.const_mul b))
      (fun t _ => ?_)
    have := hpt t
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith
  nlinarith

/-- Separation step (proof file, Lemma "separation"): if the downward closure `K` of the
utility vectors is convex, every Pareto optimal point is λ-optimal for some `λ ∈ Δ_n`. -/
theorem lamopt_of_convex {n : ℕ} (hn : 0 < n) {A : Type*} (U : A → Fin n → ℝ)
    (hK : Convex ℝ {v : Fin n → ℝ | ∃ a, v ≤ U a}) (y : A)
    (hPO : ¬ ∃ z, (∀ i, U y i ≤ U z i) ∧ ∃ i, U y i < U z i) :
    ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      ∀ z, ∑ i, lam i * U z i ≤ ∑ i, lam i * U y i := by
  set K := {v : Fin n → ℝ | ∃ a, v ≤ U a} with hKdef
  set S := {v : Fin n → ℝ | ∀ i, U y i < v i} with hSdef
  have hSo : IsOpen S := by
    rw [hSdef, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hSc : Convex ℝ S := by
    rw [hSdef, ofPred_forall]
    exact convex_iInter fun i => convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).isLinear _
  have hdisj : Disjoint S K := by
    rw [Set.disjoint_left]
    rintro v hvS ⟨z, hz⟩
    exact hPO ⟨z, fun i => ((hvS i).trans_le (hz i)).le, ⟨⟨0, hn⟩, (hvS _).trans_le (hz _)⟩⟩
  obtain ⟨f, c, hfS, hfK⟩ := geometric_hahn_banach_open hSc hSo hK hdisj
  -- coordinates
  let e : Fin n → (Fin n → ℝ) := fun i => Pi.single i 1
  have hrep : ∀ v : Fin n → ℝ, f v = ∑ i, v i * f (e i) := by
    intro v
    have := LinearMap.pi_apply_eq_sum_univ (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) v
    rw [ContinuousLinearMap.coe_coe] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 2
    funext j
    by_cases h : i = j
    · subst h; simp [e]
    · simp [e, h, Ne.symm h]
  have hUyK : U y ∈ K := ⟨y, le_rfl⟩
  -- f(e_i) ≤ 0 since K is downward closed
  have hneg : ∀ i, f (e i) ≤ 0 := by
    intro i
    by_contra hpos; push_neg at hpos
    set t := (f (U y) - c + 1) / f (e i)
    have ht : 0 ≤ t := div_nonneg (by linarith [hfK _ hUyK]) hpos.le
    have hmem : U y - t • e i ∈ K := ⟨y, fun j => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e]
      have : 0 ≤ t * (Pi.single i (1:ℝ) : Fin n → ℝ) j := by
        rw [Pi.single_apply]; split_ifs <;> simp [ht]
      linarith⟩
    have := hfK _ hmem
    rw [map_sub, map_smul, smul_eq_mul] at this
    have : t * f (e i) = f (U y) - c + 1 := div_mul_cancel₀ _ hpos.ne'
    linarith
  -- f (U y) ≤ c
  have hUy : f (U y) ≤ c := by
    set s1 := ∑ i, (1:ℝ) * f (e i) with hs1
    have h2 : s1 ≤ 0 := Finset.sum_nonpos fun i _ => by rw [one_mul]; exact hneg i
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hd : 0 < ε / (1 - s1) := div_pos hε (by linarith)
    have hmem : U y + (ε / (1 - s1)) • (fun _ => (1:ℝ)) ∈ S := fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      linarith
    have h1 := hfS _ hmem
    rw [map_add, map_smul, smul_eq_mul, hrep (fun _ => (1:ℝ))] at h1
    have h4 : -ε ≤ ε / (1 - s1) * s1 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  -- the weights
  set L := ∑ i, -f (e i) with hL
  have hL0 : 0 < L := by
    rcases (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => neg_nonneg.mpr (hneg i))).lt_or_eq
      with h | h
    · exact h
    · exfalso
      have hz : ∀ i, f (e i) = 0 := by
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) =>
          neg_nonneg.mpr (hneg j))).mp h.symm i (Finset.mem_univ _)
        linarith
      have hf0 : ∀ v, f v = 0 := fun v => by rw [hrep v]; simp [hz]
      have hmem : U y + (fun _ => (1:ℝ)) ∈ S := fun i => by simp
      have := hfS _ hmem
      have := hfK _ hUyK
      rw [hf0] at *; linarith
  refine ⟨fun i => -f (e i) / L, fun i => div_nonneg (neg_nonneg.mpr (hneg i)) hL0.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hL0.ne']
  · intro z
    have hz := hfK _ (⟨z, le_rfl⟩ : U z ∈ K)
    rw [hrep] at hz hUy
    have : ∑ i, -f (e i) / L * U z i = (∑ i, U z i * f (e i)) * (-1 / L) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    have : ∑ i, -f (e i) / L * U y i = (∑ i, U y i * f (e i)) * (-1 / L) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    have hneg' : -1 / L < 0 := div_neg_of_neg_of_pos (by norm_num) hL0
    nlinarith

end lemmas

#print axioms choq_mixture
#print axioms lamopt_of_convex

end EqUpsQFull
