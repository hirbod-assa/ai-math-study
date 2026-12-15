/-
eq:ups:Jn (Theorem "J_n for every λ when γ ≥ 1/3"), APPROACH/claims/eq.tex l.240;
proof APPROACH/proofs/eq.tex, eqP:ups.  opus/jn worker, 12 Dec 2026.
Main theorem: `EqUpsJnFull.eq_ups_Jn_full`.

Claim: P atomless, X ≡ x > 0, n ≥ 2, distortion agents with a common continuous weighting
function w with γ(w) ≥ 1/3.  Then V(λ) = x h(λ) for every λ ∈ ℝ^n_+, attained by a jackpot
allocation; equivalently UPS(x) ⊆ x conv ŵ(Δ_n) - ℝ^n_+.  Neither cavexity nor smoothness of w is
assumed.  In particular, under H-RDU with n = 3 and constant X ≤ x0 the jackpot conjecture holds
for every λ.

Lean (objects of EqBase / opus/red / opus/stack, all copied unchanged into opus/jn):
* atomless: `EqAtomless.Atomless μ`;  weighting function: `IsWeight w` + `ContinuousOn w [0,1]`;
* γ(w) ≥ 1/3: `IsConcEnv w wb` (w̄ = concave envelope) and `IsGreatest (gammaSet w wb) γ`, `1/3 ≤ γ`;
* `Vx μ w x λ = sup {Σ λ_i ρ_w(Y_i) : Y allocation of x}` (sSup; shown to be a maximum);
  `hval w λ = sup_{p∈Δ_n} Σ λ_i w(p_i)` (opus/red);  J_n = `EqUpsRedOpus.Jn μ w n`
  (`V(λ) = h(λ)` for all λ ≥ 0 at unit wealth);
* `UPS μ w (fun _ => x)` (EqBase) and `x • conv ŵ(Δ_n) - ℝ^n_+` = `{v | ∃ c ∈ conv ŵ(Δ_n), v ≤ x • c}`;
* H-RDU: `HRDUw w 3` (weighting part, opus/red: cavex, w = w̄ on [0,1/3]) and `HRDUu u x0`
  (utility part); RDU utility `Urdu μ w u Y = ρ_w(u(Y))`.
J_n is NOT a hypothesis anywhere: it is proved (JnCore.Jn_third) from the stacking construction
(opus/stack) and the transfer lemma (JnTransfer).
-/
import JnCore
import eq_ups_red_full

open MeasureTheory Set Filter EqBase EqUpsRedOpus

namespace EqUpsJnFull

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- the values `Σ λ_i ρ_w(Y_i)` over allocations `Y` of the constant wealth `x` -/
def Vxset (μ : Measure Ω) {n : ℕ} (w : ℝ → ℝ) (x : ℝ) (lam : Fin n → ℝ) : Set ℝ :=
  {r | ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => x) Y ∧ r = ∑ i, lam i * rho μ w (Y i)}

/-- `V(λ)` at wealth `x` -/
noncomputable def Vx (μ : Measure Ω) {n : ℕ} (w : ℝ → ℝ) (x : ℝ) (lam : Fin n → ℝ) : ℝ :=
  sSup (Vxset μ w x lam)

lemma rho_div {w : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (Y : Ω → ℝ) :
    rho μ w Y = x * rho μ w (fun ω => Y ω / x) := by
  rw [← rho_smul _ hx]
  congr 1
  funext ω
  field_simp

lemma rho_mul {w : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (Z : Ω → ℝ) :
    rho μ w (fun ω => x * Z ω) = x * rho μ w Z := rho_smul Z hx

/-- scaling a jackpot allocation of 1 by `x` gives a jackpot allocation of `x` -/
lemma jackpot_scale {n : ℕ} {Z : Fin n → Ω → ℝ} (hJ : IsJackpot μ (fun _ => (1:ℝ)) Z) (x : ℝ) :
    IsJackpot μ (fun _ => x) (fun i ω => x * Z i ω) := by
  obtain ⟨A, hAm, hAd, hAu, hAe⟩ := hJ
  refine ⟨A, hAm, hAd, hAu, fun i => ?_⟩
  filter_upwards [hAe i] with ω hω
  show x * Z i ω = (A i).indicator (fun _ => x) ω
  rw [hω]
  by_cases h : ω ∈ A i <;> simp [h]

section main
variable {n : ℕ} {w wb : ℝ → ℝ}

/-- `V(λ) = x h(λ)` as a maximum, attained by a jackpot allocation of `x` -/
theorem Vx_eq (ha : EqAtomless.Atomless μ) (hn : 2 ≤ n) (hw : IsWeight w)
    (hcont : ContinuousOn w (Icc 0 1)) (hwb : IsConcEnv w wb)
    (h3 : ∀ s ∈ Icc (0:ℝ) (1/3), w s = wb s) {x : ℝ} (hx : 0 < x)
    (lam : Fin n → ℝ) (hl : ∀ i, 0 ≤ lam i) :
    IsGreatest (Vxset μ w x lam) (x * hval w lam) ∧ Vx μ w x lam = x * hval w lam ∧
      ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => x) Y ∧ IsJackpot μ (fun _ => x) Y ∧
        ∑ i, lam i * rho μ w (Y i) = Vx μ w x lam := by
  obtain ⟨hJ, hatt⟩ := JnCore.Jn_third ha hn hw hcont hwb h3
  obtain ⟨Z, hZ, hJZ, hZv⟩ := hatt lam hl
  rw [hJ lam hl] at hZv
  have hsc : ∀ Z' : Fin n → Ω → ℝ,
      ∑ i, lam i * rho μ w (fun ω => x * Z' i ω) = x * ∑ i, lam i * rho μ w (Z' i) := by
    intro Z'
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [rho_mul hx]; ring
  have hval_mem : x * hval w lam ∈ Vxset μ w x lam :=
    ⟨fun i ω => x * Z i ω, alloc_mul hZ hx, by rw [hsc, hZv]⟩
  have hG : IsGreatest (Vxset μ w x lam) (x * hval w lam) := by
    refine ⟨hval_mem, ?_⟩
    rintro r ⟨Y, hY, rfl⟩
    have hb := JnCore.V_le_h (μ := μ) hn lam hl hw hwb h3 (alloc_div hY hx)
    have e : ∑ i, lam i * rho μ w (Y i) =
        x * ∑ i, lam i * rho μ w (fun ω => Y i ω / x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [rho_div hx (Y i)]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hb hx.le
  have hV : Vx μ w x lam = x * hval w lam := hG.csSup_eq
  refine ⟨hG, hV, fun i ω => x * Z i ω, alloc_mul hZ hx, jackpot_scale hJZ x, ?_⟩
  rw [hsc, hZv, hV]

/-- the set form: `UPS(x) ⊆ x conv ŵ(Δ_n) - ℝ^n_+` -/
theorem ups_sub (ha : EqAtomless.Atomless μ) (hn : 2 ≤ n) (hw : IsWeight w)
    (hcont : ContinuousOn w (Icc 0 1)) (hwb : IsConcEnv w wb)
    (h3 : ∀ s ∈ Icc (0:ℝ) (1/3), w s = wb s) {x : ℝ} (hx : 0 < x) :
    UPS (n := n) μ w (fun _ => x) ⊆
      {v | ∃ c ∈ convexHull ℝ ((what w) '' Dn n), v ≤ x • c} := by
  obtain ⟨hJ, -⟩ := JnCore.Jn_third ha hn hw hcont hwb h3
  rintro u ⟨Y, hY, hu⟩
  obtain ⟨c, hc, hle⟩ := ups_sub_of_Jn (by omega) hw hcont hJ (alloc_div hY hx)
  refine ⟨c, hc, fun i => ?_⟩
  rw [hu i, rho_div hx (Y i)]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hle i) hx.le

/-- RDU form under H-RDU: for `x ≤ x0`, the weighted RDU optimum over allocations of `x` is
`a x h(λ)` (`a = u(x0)/x0`), a maximum attained by a jackpot allocation -/
theorem rdu_form (ha : EqAtomless.Atomless μ) (hn : 2 ≤ n) (hw : IsWeight w)
    (hcont : ContinuousOn w (Icc 0 1)) (hwb : IsConcEnv w wb)
    (h3 : ∀ s ∈ Icc (0:ℝ) (1/3), w s = wb s) {u : ℝ → ℝ} {x0 x : ℝ} (hu : HRDUu u x0)
    (hx : 0 < x) (hxx : x ≤ x0) (lam : Fin n → ℝ) (hl : ∀ i, 0 ≤ lam i) :
    IsGreatest {r | ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => x) Y ∧
        r = ∑ i, lam i * Urdu μ w u (Y i)} (u x0 / x0 * x * hval w lam) ∧
      ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => x) Y ∧ IsJackpot μ (fun _ => x) Y ∧
        ∑ i, lam i * Urdu μ w u (Y i) = u x0 / x0 * x * hval w lam := by
  obtain ⟨hJ, hatt⟩ := JnCore.Jn_third ha hn hw hcont hwb h3
  obtain ⟨Z, hZ, hJZ, hZv⟩ := hatt lam hl
  rw [hJ lam hl] at hZv
  have hs : 0 ≤ u x0 / x0 * x := (mul_pos (a_pos hu) hx).le
  have hsc : ∀ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => x) Y →
      ∑ i, lam i * Urdu μ w u (Y i) =
        u x0 / x0 * x * ∑ i, lam i * rho μ w (fun ω => Y i ω / x) := by
    intro Y hY
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Urdu_scale hu hx hxx hY i]; ring
  have hjv : ∑ i, lam i * Urdu μ w u ((fun i ω => x * Z i ω) i) = u x0 / x0 * x * hval w lam := by
    rw [hsc _ (alloc_mul hZ hx)]
    simp only [div_mul_cancel_fun hx]
    rw [hZv]
  refine ⟨⟨⟨_, alloc_mul hZ hx, hjv.symm⟩, ?_⟩,
    ⟨fun i ω => x * Z i ω, alloc_mul hZ hx, jackpot_scale hJZ x, hjv⟩⟩
  rintro r ⟨Y, hY, rfl⟩
  rw [hsc Y hY]
  exact mul_le_mul_of_nonneg_left (JnCore.V_le_h hn lam hl hw hwb h3 (alloc_div hY hx)) hs

end main

/-- **eq:ups:Jn, full statement.** -/
theorem eq_ups_Jn_full (ha : EqAtomless.Atomless μ) :
    (∀ (n : ℕ), 2 ≤ n → ∀ (w wb : ℝ → ℝ) (γ : ℝ), IsWeight w → ContinuousOn w (Icc 0 1) →
      IsConcEnv w wb → IsGreatest (gammaSet w wb) γ → 1 / 3 ≤ γ →
      -- J_n at unit wealth (V(λ) = h(λ) for all λ ≥ 0)
      Jn μ w n ∧
      ∀ x : ℝ, 0 < x →
        -- V(λ) = x h(λ) for every λ ≥ 0, attained by a jackpot allocation of x
        (∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) →
          Vx μ w x lam = x * hval w lam ∧
          ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => x) Y ∧ IsJackpot μ (fun _ => x) Y ∧
            ∑ i, lam i * rho μ w (Y i) = Vx μ w x lam) ∧
        -- equivalently (set form): UPS(x) ⊆ x conv ŵ(Δ_n) - ℝ^n_+
        UPS (n := n) μ w (fun _ => x) ⊆
          {v | ∃ c ∈ convexHull ℝ ((what w) '' Dn n), v ≤ x • c}) ∧
    -- in particular: H-RDU with n = 3 and constant X = x ≤ x0
    (∀ w : ℝ → ℝ, HRDUw w 3 →
      Jn μ w 3 ∧
      ∀ (u : ℝ → ℝ) (x0 x : ℝ), HRDUu u x0 → 0 < x → x ≤ x0 →
        ∀ lam : Fin 3 → ℝ, (∀ i, 0 ≤ lam i) →
          IsGreatest {r | ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => x) Y ∧
              r = ∑ i, lam i * Urdu μ w u (Y i)} (u x0 / x0 * x * hval w lam) ∧
          ∃ Y : Fin 3 → Ω → ℝ, IsAlloc (fun _ => x) Y ∧ IsJackpot μ (fun _ => x) Y ∧
            ∑ i, lam i * Urdu μ w u (Y i) = u x0 / x0 * x * hval w lam) := by
  refine ⟨fun n hn w wb γ hw hcont hwb hγ hγ3 => ?_, fun w hH => ?_⟩
  · have h3 : ∀ s ∈ Icc (0:ℝ) (1/3), w s = wb s :=
      (JnCore.gamma_ge_iff hγ (1/3) ⟨by norm_num, by norm_num⟩).1 hγ3
    refine ⟨(JnCore.Jn_third ha hn hw hcont hwb h3).1, fun x hx => ⟨fun lam hl => ?_,
      ups_sub ha hn hw hcont hwb h3 hx⟩⟩
    obtain ⟨-, hV, hY⟩ := Vx_eq ha hn hw hcont hwb h3 hx lam hl
    exact ⟨hV, hY⟩
  · obtain ⟨hw, hcav, wb, hwb, h3'⟩ := hH
    have h3 : ∀ s ∈ Icc (0:ℝ) (1/3), w s = wb s := fun s hs =>
      h3' s ⟨hs.1, by have := hs.2; norm_num at this ⊢; linarith⟩
    refine ⟨(JnCore.Jn_third ha (by norm_num) hw hcav.1 hwb h3).1,
      fun u x0 x hu hx hxx lam hl => rdu_form ha (by norm_num) hw hcav.1 hwb h3 hu hx hxx lam hl⟩

end EqUpsJnFull

#print axioms EqUpsJnFull.eq_ups_Jn_full
