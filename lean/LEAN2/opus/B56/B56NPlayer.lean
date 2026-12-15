/-
ins:prop:B56 (b): the mean-field equilibrium is an O(1/N)-equilibrium of the N-player game with
comonotone losses X_j = X and capital A = N a (the pro-rata game of part (a)'s file: `costN`,
`recov`, `prem`, with all losses equal to X).
-/
import B56Exist

open MeasureTheory Set Filter Topology Finset

namespace InsB56

/-- the uniform error between the N-player cost and the mean-field cost -/
noncomputable def epsN (M ρ a : ℝ) (N : ℕ) : ℝ :=
  4 * M ^ 2 * (a + (1 + ρ) * M) / (a ^ 2 * ((N : ℝ) - 1))

lemma epsN_nonneg {M ρ a : ℝ} (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ epsN M ρ a N := by
  unfold epsN
  have : (2:ℝ) ≤ N := by exact_mod_cast hN
  apply div_nonneg (mul_nonneg (by positivity) (by positivity))
  apply mul_nonneg (by positivity); linarith

/-- the N-player fraction against the mean-field fraction, for one realisation -/
lemma frac_bound {M a Pm P P' y y' : ℝ} {N : ℕ} (ha : 0 < a) (hN : 2 ≤ N)
    (hNa : 2 * M ≤ N * a) (hP : 0 ≤ P) (hPm : P ≤ Pm) (hP' : 0 ≤ P') (hPm' : P' ≤ Pm)
    (hy : 0 ≤ y) (hyM : y ≤ M) (hy' : 0 ≤ y') (hyM' : y' ≤ M) :
    |(if y' + ((N:ℝ) - 1) * y = 0 then 1
        else min 1 ((N * a + (P' + ((N:ℝ) - 1) * P)) / (y' + ((N:ℝ) - 1) * y))) * y'
      - (if y = 0 then 1 else min 1 ((a + P) / y)) * y'|
      ≤ 4 * M ^ 2 * (a + Pm) / (a ^ 2 * ((N:ℝ) - 1)) := by
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ N - 1 := by linarith
  have hM0 : 0 ≤ M := hy.trans hyM
  have hPm0 : 0 ≤ a + Pm := by linarith
  have hB : 0 ≤ 4 * M ^ 2 * (a + Pm) / (a ^ 2 * ((N:ℝ) - 1)) :=
    div_nonneg (mul_nonneg (by positivity) hPm0) (mul_nonneg (by positivity) (by linarith))
  rcases lt_or_ge y (a / 2) with hsmall | hbig
  · have hφ : (if y = 0 then (1:ℝ) else min 1 ((a + P) / y)) = 1 := by
      split_ifs with h0
      · rfl
      · have hy0 : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
        exact min_eq_left ((one_le_div hy0).2 (by linarith))
    have hR : (if y' + ((N:ℝ) - 1) * y = 0 then (1:ℝ)
        else min 1 ((N * a + (P' + ((N:ℝ) - 1) * P)) / (y' + ((N:ℝ) - 1) * y))) = 1 := by
      split_ifs with h0
      · rfl
      · have hT0 : 0 ≤ y' + ((N:ℝ) - 1) * y := by
          have := mul_nonneg (by linarith : (0:ℝ) ≤ N - 1) hy; linarith
        have hT : 0 < y' + ((N:ℝ) - 1) * y := lt_of_le_of_ne hT0 (Ne.symm h0)
        apply min_eq_left
        rw [one_le_div hT]
        have h1 : ((N:ℝ) - 1) * y ≤ ((N:ℝ) - 1) * (a / 2) :=
          mul_le_mul_of_nonneg_left hsmall.le (by linarith)
        have h2 : 0 ≤ ((N:ℝ) - 1) * P := mul_nonneg (by linarith) hP
        nlinarith
    rw [hφ, hR, sub_self, abs_zero]; exact hB
  · have hy0 : 0 < y := by linarith
    have hT : 0 < y' + ((N:ℝ) - 1) * y := by
      have := mul_pos (by linarith : (0:ℝ) < N - 1) hy0; linarith
    rw [if_neg hT.ne', if_neg hy0.ne', ← sub_mul, abs_mul, abs_of_nonneg hy']
    have hmin := abs_min_sub_min_le_max (1:ℝ)
      ((N * a + (P' + ((N:ℝ) - 1) * P)) / (y' + ((N:ℝ) - 1) * y)) 1 ((a + P) / y)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hmin
    have hdiff : |(N * a + (P' + ((N:ℝ) - 1) * P)) / (y' + ((N:ℝ) - 1) * y) - (a + P) / y|
        ≤ 4 * M * (a + Pm) / (a ^ 2 * ((N:ℝ) - 1)) := by
      rw [div_sub_div _ _ hT.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hT hy0)]
      have e : (N * a + (P' + ((N:ℝ) - 1) * P)) * y - (y' + ((N:ℝ) - 1) * y) * (a + P)
          = (a + P') * y - (a + P) * y' := by ring
      rw [e, div_le_div_iff₀ (mul_pos hT hy0) (mul_pos (by positivity) (by linarith))]
      have h1 : |(a + P') * y - (a + P) * y'| ≤ (a + Pm) * M := by
        have u1 : 0 ≤ (a + P') * y := mul_nonneg (by linarith) hy
        have u2 : (a + P') * y ≤ (a + Pm) * M := mul_le_mul (by linarith) hyM hy hPm0
        have u3 : 0 ≤ (a + P) * y' := mul_nonneg (by linarith) hy'
        have u4 : (a + P) * y' ≤ (a + Pm) * M := mul_le_mul (by linarith) hyM' hy' hPm0
        rw [abs_le]; constructor <;> linarith
      have h2 : a ^ 2 * ((N:ℝ) - 1) ≤ 4 * ((y' + ((N:ℝ) - 1) * y) * y) := by
        have hyy : a ^ 2 / 4 ≤ y * y := by nlinarith
        have h3 : ((N:ℝ) - 1) * (a ^ 2 / 4) ≤ ((N:ℝ) - 1) * (y * y) :=
          mul_le_mul_of_nonneg_left hyy (by linarith)
        have h4 : 0 ≤ y' * y := mul_nonneg hy' hy
        nlinarith
      calc |(a + P') * y - (a + P) * y'| * (a ^ 2 * ((N:ℝ) - 1))
          ≤ (a + Pm) * M * (4 * ((y' + ((N:ℝ) - 1) * y) * y)) :=
            mul_le_mul h1 h2 (mul_nonneg (by positivity) (by linarith))
              (mul_nonneg hPm0 hM0)
        _ = 4 * M * (a + Pm) * ((y' + ((N:ℝ) - 1) * y) * y) := by ring
    calc |min 1 ((N * a + (P' + ((N:ℝ) - 1) * P)) / (y' + ((N:ℝ) - 1) * y))
          - min 1 ((a + P) / y)| * y'
        ≤ (4 * M * (a + Pm) / (a ^ 2 * ((N:ℝ) - 1))) * M :=
          mul_le_mul (hmin.trans hdiff) hyM' hy'
            (div_nonneg (mul_nonneg (by positivity) hPm0)
              (mul_nonneg (by positivity) (by linarith)))
      _ = 4 * M ^ 2 * (a + Pm) / (a ^ 2 * ((N:ℝ) - 1)) := by ring

lemma sum_update_const {N : ℕ} (i : Fin N) (g : (ℝ → ℝ) → ℝ) (I I' : ℝ → ℝ) :
    ∑ j, g (Function.update (fun _ => I) i I' j) = g I' + ((N:ℝ) - 1) * g I := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  have h : ∀ j ∈ Finset.univ.erase i, g (Function.update (fun _ => I) i I' j) = g I := by
    intro j hj; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
  rw [Nat.cast_sub hN, Nat.cast_one]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {M : ℝ}

lemma premX_nrm (ρ : ℝ) {X : Ω → ℝ} (hXM : ∀ ω, X ω ∈ Icc 0 M) (I : ℝ → ℝ) :
    premX μ ρ X I = premX μ ρ X (nrm M I) := by
  have hc : ∀ ω, cl M (X ω) = X ω := fun ω => cl_of_mem (hXM ω)
  simp only [premX, nrm, hc]

/-- **Uniform O(1/N) approximation**: in the N-player game with comonotone losses `X_j = X`
and capital `N a`, when the others use `I` and player `i` uses `I'`, her cost differs from the
mean-field cost by at most `epsN = 4 M² (a + (1+ρ) M) / (a² (N-1))`, for `N ≥ 2`, `N ≥ 2M/a`. -/
theorem costN_approx {f : ℝ → ℝ} (hf : IsDist f) (hM : 0 < M) {ρ a : ℝ} (hρ : 0 ≤ ρ)
    (ha : 0 < a) {X : Ω → ℝ} (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M) {N : ℕ}
    (hN : 2 ≤ N) (hNa : 2 * M ≤ N * a) (i : Fin N) {I I' : ℝ → ℝ} (hI : Adm M I)
    (hI' : Adm M I') :
    |costN μ f M (N * a) ρ (fun _ => X) (Function.update (fun _ => I) i I') i
      - costMF μ f M ρ a X I I'| ≤ epsN M ρ a N := by
  have hM0 := hM.le
  have hnI := hI.nadm hM0
  have hnI' := hI'.nadm hM0
  have hval : ∀ (J : ℝ → ℝ) ω, J (X ω) = nrm M J (X ω) := fun J ω => (nrm_of_mem J (hXM ω)).symm
  have hP0 : 0 ≤ premX μ ρ X I := by rw [premX_nrm μ ρ hXM]; exact premX_nonneg μ hρ hnI X
  have hP1 : premX μ ρ X I ≤ (1 + ρ) * M := by
    rw [premX_nrm μ ρ hXM]; exact premX_le μ hM0 hρ hnI hX
  have hP0' : 0 ≤ premX μ ρ X I' := by rw [premX_nrm μ ρ hXM]; exact premX_nonneg μ hρ hnI' X
  have hP1' : premX μ ρ X I' ≤ (1 + ρ) * M := by
    rw [premX_nrm μ ρ hXM]; exact premX_le μ hM0 hρ hnI' hX
  set prof := Function.update (fun _ : Fin N => I) i I' with hprof
  have hprof_i : prof i = I' := Function.update_self _ _ _
  have hsumT : ∀ ω, ∑ j, prof j (X ω) = I' (X ω) + ((N:ℝ) - 1) * I (X ω) :=
    fun ω => sum_update_const i (fun J => J (X ω)) I I'
  have hsumP : ∑ j, prem μ ρ (fun _ => X) prof j = premX μ ρ X I' + ((N:ℝ) - 1) * premX μ ρ X I :=
    sum_update_const i (fun J => premX μ ρ X J) I I'
  have hpw : ∀ ω, |(X ω - recov μ (N * a) ρ (fun _ => X) prof ω * prof i (X ω))
      - (X ω - phiMF μ ρ a X I (X ω) * I' (X ω))| ≤ epsN M ρ a N := by
    intro ω
    have e1 : recov μ (N * a) ρ (fun _ => X) prof ω
        = if I' (X ω) + ((N:ℝ) - 1) * I (X ω) = 0 then 1
          else min 1 ((N * a + (premX μ ρ X I' + ((N:ℝ) - 1) * premX μ ρ X I))
            / (I' (X ω) + ((N:ℝ) - 1) * I (X ω))) := by
      unfold recov
      rw [hsumT ω, hsumP]
    rw [hprof_i, e1]
    have e2 : ∀ R φ : ℝ, (X ω - R * I' (X ω)) - (X ω - φ * I' (X ω)) = -(R * I' (X ω) - φ * I' (X ω)) :=
      fun R φ => by ring
    rw [e2, abs_neg]
    unfold phiMF epsN
    rw [hval I ω, hval I' ω]
    exact frac_bound ha hN hNa hP0 hP1 hP0' hP1' (hnI.nonneg _) (hnI.le_M hM0 _)
      (hnI'.nonneg _) (hnI'.le_M hM0 _)
  have hR := rhoF_abs_sub_le μ hf hM0 (epsN_nonneg hM0 hρ ha hN) hpw
  have hprem : prem μ ρ (fun _ => X) prof i = premX μ ρ X I' := by
    show (1 + ρ) * ∫ ω, prof i (X ω) ∂μ = premX μ ρ X I'
    rw [hprof_i]; rfl
  have e3 : costN μ f M (N * a) ρ (fun _ => X) prof i
      = rhoF μ f M (fun ω => X ω - recov μ (N * a) ρ (fun _ => X) prof ω * prof i (X ω))
        + premX μ ρ X I' := by
    rw [← hprem]; rfl
  rw [e3]
  unfold costMF
  have e4 : ∀ u v w : ℝ, u + w - (v + w) = u - v := fun u v w => by ring
  rw [e4]
  exact hR

/-- **The mean-field equilibrium is an O(1/N)-equilibrium of the N-player game**: no unilateral
deviation `I'` lowers player `i`'s cost by more than `2 epsN`. -/
theorem MFE_eps_equilibrium {f : ℝ → ℝ} (hf : IsDist f) (hM : 0 < M) {ρ a : ℝ} (hρ : 0 ≤ ρ)
    (ha : 0 < a) {X : Ω → ℝ} (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M) {I : ℝ → ℝ}
    (hI : IsMFE μ f M ρ a X I) {N : ℕ} (hN : 2 ≤ N) (hNa : 2 * M ≤ N * a) (i : Fin N)
    {I' : ℝ → ℝ} (hI' : Adm M I') :
    costN μ f M (N * a) ρ (fun _ => X) (fun _ => I) i
      ≤ costN μ f M (N * a) ρ (fun _ => X) (Function.update (fun _ => I) i I') i
        + 2 * epsN M ρ a N := by
  have h1 := costN_approx μ hf hM hρ ha hX hXM hN hNa i hI.1 hI.1
  have h2 := costN_approx μ hf hM hρ ha hX hXM hN hNa i hI.1 hI'
  have h3 := hI.2 I' hI'
  have e : Function.update (fun _ : Fin N => I) i I = fun _ => I :=
    Function.update_eq_self i (fun _ : Fin N => I)
  rw [e] at h1
  rw [abs_le] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- `epsN = O(1/N)`: `2 epsN ≤ C / N` with `C = 16 M² (a + (1+ρ)M) / a²`, for `N ≥ 2`. -/
lemma two_epsN_le {ρ a : ℝ} (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) :
    2 * epsN M ρ a N ≤ (16 * M ^ 2 * (a + (1 + ρ) * M) / a ^ 2) / N := by
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hK : 0 ≤ M ^ 2 * (a + (1 + ρ) * M) := by positivity
  unfold epsN
  rw [div_div, mul_div_assoc', div_le_div_iff₀ (mul_pos (by positivity) (by linarith))
    (mul_pos (by positivity) (by linarith))]
  have : 0 ≤ M ^ 2 * (a + (1 + ρ) * M) * a ^ 2 * ((N:ℝ) - 2) :=
    mul_nonneg (mul_nonneg hK (by positivity)) (by linarith)
  nlinarith

lemma epsN_tendsto {ρ a : ℝ} (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => 2 * epsN M ρ a N) atTop (𝓝 0) := by
  have hC := tendsto_const_div_atTop_nhds_zero_nat (16 * M ^ 2 * (a + (1 + ρ) * M) / a ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have := epsN_nonneg hM hρ ha hN; linarith
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact two_epsN_le hM hρ ha hN

end InsB56

#print axioms InsB56.costN_approx
#print axioms InsB56.MFE_eps_equilibrium
#print axioms InsB56.epsN_tendsto
