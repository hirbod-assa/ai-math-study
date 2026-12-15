import DegU
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter RmPrudP2 RmPrudP RmPrudQ RmMain
open scoped Topology

noncomputable section
namespace RmDeg
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private def hinge (p t : ℝ) (x : ℝ) : ℝ := max (x - t) 0 ^ p

private theorem hinge_deriv {p : ℝ} (hp : 1 < p) (t x : ℝ) :
    HasDerivAt (hinge p t) (p * hinge (p - 1) t x) x := by
  rcases lt_trichotomy x t with h | rfl | h
  · have hh := hasDerivAt_const x (c := (0 : ℝ))
    have ev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] hinge p t := by
      filter_upwards [gt_mem_nhds h] with y hy
      simp [hinge, max_eq_right (sub_nonpos.mpr hy.le), Real.zero_rpow (by linarith : p ≠ 0)]
    simpa [hinge, max_eq_right (sub_nonpos.mpr h.le), Real.zero_rpow (by linarith : p - 1 ≠ 0)] using
      hh.congr_of_eventuallyEq ev.symm
  · have h₁ : HasDerivWithinAt (hinge p x) 0 (Iic x) x := by
      apply (hasDerivAt_const x (c := (0 : ℝ))).hasDerivWithinAt.congr_of_mem _ (mem_Iic.2 le_rfl)
      intro y hy
      simp [hinge, max_eq_right (sub_nonpos.mpr (mem_Iic.mp hy)), Real.zero_rpow (by linarith : p ≠ 0)]
    have hr := ((hasDerivAt_id x).sub_const x).rpow_const (p := p) (Or.inr hp.le)
    have h₂ : HasDerivWithinAt (hinge p x) 0 (Ici x) x := by
      have hh := hr.hasDerivWithinAt (s := Ici x)
      simp only [id_eq, sub_self, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero] at hh
      apply hh.congr_of_mem _ (mem_Ici.2 le_rfl)
      intro y hy
      simp [hinge, max_eq_left (sub_nonneg.mpr (mem_Ici.mp hy))]
    have hh := h₁.union h₂
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hh
    simpa [hinge, Real.zero_rpow (by linarith : p - 1 ≠ 0)] using hh
  · have hh := ((hasDerivAt_id x).sub_const t).rpow_const (p := p) (Or.inr hp.le)
    have ev : (fun y : ℝ => (y - t) ^ p) =ᶠ[𝓝 x] hinge p t := by
      filter_upwards [lt_mem_nhds h] with y hy
      simp [hinge, max_eq_left (sub_nonneg.mpr hy.le)]
    simpa [hinge, max_eq_left (sub_nonneg.mpr h.le)] using hh.congr_of_eventuallyEq ev.symm

private def falling (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => falling p k * (p - k)

private theorem falling_nonneg (p : ℝ) : ∀ k : ℕ, (k : ℝ) ≤ p → 0 ≤ falling p k
  | 0, _ => zero_le_one
  | k+1, hk => by
    have h : (k : ℝ) ≤ p := by push_cast at hk; linarith
    exact mul_nonneg (falling_nonneg p k h) (sub_nonneg.mpr h)

private theorem iter_hinge_sub (p t s : ℝ) :
    ∀ k : ℕ, (k : ℝ) < p →
      iteratedDeriv k (fun x => hinge p t x - hinge p s x) =
        fun x => falling p k * (hinge (p - k) t x - hinge (p - k) s x)
  | 0, _ => by rw [iteratedDeriv_zero]; simp [falling]
  | k+1, hk => by
    push_cast at hk
    rw [iteratedDeriv_succ, iter_hinge_sub p t s k (by linarith)]
    funext x
    have h : 1 < p - (k : ℝ) := by linarith
    have hd : HasDerivAt (fun x => falling p k * (hinge (p - (k:ℝ)) t x - hinge (p - (k:ℝ)) s x))
        (falling p k * ((p - k) * hinge (p - k - 1) t x - (p - k) * hinge (p - k - 1) s x)) x :=
      ((hinge_deriv h t x).sub (hinge_deriv h s x)).const_mul (falling p k)
    rw [hd.deriv]
    simp only [falling, Nat.cast_succ]
    rw [show p - (↑k + 1) = p - ↑k - 1 by ring]
    ring

private theorem hinge_sub_UN {n : ℕ} {p t s : ℝ} (hp : (n : ℝ) < p) (hts : t ≤ s) :
    UN n (fun x => hinge p t x - hinge p s x) := by
  have hb : ∀ k : ℕ, k ≤ n → (k : ℝ) < p := fun k hk =>
    lt_of_le_of_lt (by exact_mod_cast hk) hp
  constructor
  · intro k hk
    rw [iter_hinge_sub p t s k (hb k hk.le)]
    intro x
    have h : 1 < p - (k : ℝ) := by
      have := hb (k+1) (by omega)
      push_cast at this
      linarith
    exact (((hinge_deriv h t x).sub (hinge_deriv h s x)).const_mul _).differentiableAt
  · intro k _ hk x
    rw [iter_hinge_sub p t s k (hb k hk)]
    apply mul_nonneg (falling_nonneg p k (hb k hk).le)
    apply sub_nonneg.mpr
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max (by linarith) le_rfl)
      (sub_nonneg.mpr (hb k hk).le)

private theorem hinge_cont {p : ℝ} (hp : 0 ≤ p) (t : ℝ) : Continuous (hinge p t) := by
  exact ((continuous_id.sub continuous_const).max continuous_const).rpow_const (fun _ => Or.inr hp)

private theorem integral_hinge_cont {p : ℝ} (hp : 0 ≤ p) {X : Ω → ℝ} (hX : Bdd X) (t : ℝ) :
    ContinuousAt (fun s => ∫ ω, hinge p s (X ω) ∂P) t := by
  obtain ⟨hm, B, hB⟩ := hX
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (|B| + |t| + 1) ^ p)
  · exact Eventually.of_forall fun s => ((hinge_cont hp s).measurable.comp hm).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with s hs
    refine Eventually.of_forall fun ω => ?_
    have hst : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hsB : |s| ≤ |t| + 1 := by
      have h := abs_add_le (s-t) t
      rw [sub_add_cancel] at h
      linarith
    rw [Real.norm_eq_abs]
    simp only [hinge]
    rw [abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    apply Real.rpow_le_rpow (le_max_right _ _) _ hp
    exact max_le (by linarith [le_abs_self (X ω), neg_abs_le s, hB ω, le_abs_self B]) (by positivity)
  · exact integrable_const _
  · exact Eventually.of_forall fun ω => by
      apply Continuous.continuousAt
      exact ((continuous_const.sub continuous_id).max continuous_const).rpow_const (fun _ => Or.inr hp)

private theorem leN_hinge_real {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : ((n - 1 : ℕ) : ℝ) ≤ p) {X Y : Ω → ℝ} (hX : Bdd X) (hY : Bdd Y)
    (h : LeNU P n X Y) (t : ℝ) :
    (∫ ω, hinge p t (X ω) ∂P) ≤ ∫ ω, hinge p t (Y ω) ∂P := by
  rcases hp.eq_or_lt with he | hp
  · rw [← he]
    simpa [hinge, Real.rpow_natCast] using leN_stoploss hn hX hY h t
  · have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
    have hn' : (n : ℝ) < p+1 := by
      have e : (n : ℝ) = ((n-1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      linarith
    have havg (x : ℝ) {a b : ℝ} (hab : a < b) :
        (b-a) * (p+1) * hinge p b x ≤ hinge (p+1) a x - hinge (p+1) b x ∧
        hinge (p+1) a x - hinge (p+1) b x ≤ (b-a) * (p+1) * hinge p a x := by
      have hd (s : ℝ) : HasDerivAt (fun s => hinge (p+1) s x) (-(p+1) * hinge p s x) s := by
        have hh := (hinge_deriv (show 1 < p + 1 by linarith) 0 (x - s)).comp s
          ((hasDerivAt_id s).const_sub x)
        convert hh using 1
        · ext y; simp [hinge, Function.comp_def]
        · simp [hinge]; ring
      have hf : Continuous (fun s => hinge (p+1) s x) := continuous_iff_continuousAt.mpr fun s =>
        (hd s).continuousAt
      obtain ⟨z, hz, heq⟩ := exists_deriv_eq_slope (f := fun s => hinge (p+1) s x)
        hab hf.continuousOn (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      rw [(hd z).deriv] at heq
      have hmid : hinge (p+1) a x - hinge (p+1) b x = (b-a) * (p+1) * hinge p z x := by
        have e := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp heq
        linarith [show (b - a) * (p + 1) * hinge p z x = - (-(p + 1) * hinge p z x * (b-a)) by ring]
      rw [hmid]
      have ant : Antitone (fun s => hinge p s x) := fun s s' hs =>
        Real.rpow_le_rpow (le_max_right _ _) (max_le_max (by linarith) le_rfl) hp0.le
      exact ⟨mul_le_mul_of_nonneg_left (ant hz.2.le) (by positivity),
        mul_le_mul_of_nonneg_left (ant hz.1.le) (by positivity)⟩
    have hh : ∀ a < t, (∫ ω, hinge p t (X ω) ∂P) ≤ ∫ ω, hinge p a (Y ω) ∂P := by
      intro a ha
      set C := (t-a) * (p+1)
      have hC : 0 < C := mul_pos (sub_pos.mpr ha) (by linarith)
      have hX' := integral_mono ((intg1 (P := P) hX _ (hinge_cont hp0.le t)).const_mul C)
        ((intg1 (P := P) hX _ (hinge_cont (by linarith : 0 ≤ p+1) a)).sub
          (intg1 (P := P) hX _ (hinge_cont (by linarith : 0 ≤ p+1) t)))
        (fun ω => (havg (X ω) ha).1)
      have hY' := integral_mono
        ((intg1 (P := P) hY _ (hinge_cont (by linarith : 0 ≤ p+1) a)).sub
          (intg1 (P := P) hY _ (hinge_cont (by linarith : 0 ≤ p+1) t)))
        ((intg1 (P := P) hY _ (hinge_cont hp0.le a)).const_mul C)
        (fun ω => (havg (Y ω) ha).2)
      rw [integral_const_mul] at hX' hY'
      exact le_of_mul_le_mul_left (hX'.trans ((h _ (hinge_sub_UN hn' ha.le)).trans hY')) hC
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      ((integral_hinge_cont hp0.le hY t).continuousWithinAt (s := Iio t))
      (eventually_nhdsWithin_of_forall (fun a ha => hh a ha))


/-- the `k`-th iterated derivative of the identity: `id` at `k = 0`, the constant `1` at `k = 1`,
and `0` for `k ≥ 2`. -/
private theorem iter_id_ge1 : ∀ k : ℕ, iteratedDeriv (k+1) (fun x : ℝ => x) = fun _ => if k = 0 then 1 else 0
  | 0 => by
    rw [iteratedDeriv_one]
    simpa using deriv_id''
  | k+1 => by
    rw [iteratedDeriv_succ, iter_id_ge1 k]
    simp [deriv_const']

private theorem UN_id (n : ℕ) : UN n (fun x : ℝ => x) := by
  refine ⟨fun k _ => ?_, fun k hk1 _ x => ?_⟩
  · cases k with
    | zero => simpa using differentiable_id
    | succ k => rw [iter_id_ge1 k]; exact differentiable_const _
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [iter_id_ge1 j]
    split_ifs <;> norm_num

theorem rhoP_consN_of_ge {n : ℕ} (hn : 3 ≤ n) {p c : ℝ}
    (hp : ((n - 1 : ℕ) : ℝ) ≤ p) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    ConsN P n (rhoP P p c) := by
  intro X Y hX hY h
  have hp₁ : 1 ≤ p := le_trans (by exact_mod_cast (show 1 ≤ n - 1 by omega)) hp
  apply RmPrudP.core hp₁ hc₀ hc₁ hX hY
  · exact h (fun x => x) (UN_id n)
  · apply Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (le_max_right _ _) _) _
      (by positivity)
    exact leN_hinge_real (by omega) hp hX hY h _

end RmDeg
end

#print axioms RmDeg.rhoP_consN_of_ge
