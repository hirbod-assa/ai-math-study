/-
eq:ups:Q -- full assembly (opus/Q worker, 11 Dec 2026).

Claim (APPROACH/claims/eq.tex, Theorem eq:ups:Q, "concave, convex and strictly concave weighting"):
(i)   Under ER, for RDU agents with concave w_i and arbitrary increasing utilities, any n and any X:
      K(X) is convex and every Pareto optimum is λ-optimal.
(ii)  On any probability space, for RDU agents with convex w_i and concave increasing u_i ≥ 0:
      K(X) is convex.
(iii) Under ER, for distortion agents with strictly concave w_i: every Pareto optimum is a jackpot
      allocation.
Remark: under H-RDU with X ≤ x_0 and w concave (strictly concave), (i) (resp. (iii)) applies.

Modules (build order): QBase, QConvexW, QTransfer, QParts, QCX, QPart3, eq_ups_Q_full.
Modelling (see QBase header): EqBase's `surv`, `rho`, `IsWeight`, `IsAlloc` (pointwise allocation,
X_i ≥ 0), `IsJackpot`; RDU value = Choquet integral `choq` of u(Y) (= EqBase.rho when u(Y) ≥ 0,
`choq_eq_rho`); ER = `U` measurable, independent of `X`, law Leb|[0,1] (as in opus/T2b);
"X bounded" = `∀ ω, X ω ≤ M`; "increasing" = `MonotoneOn u (Ici 0)` (nondecreasing);
λ-optimality is proved with λ in the simplex (λ ≥ 0, Σλ = 1), which implies λ ∈ R^n_+ \ {0}.
-/
import QPart3

open MeasureTheory ProbabilityTheory Set Filter EqBase

namespace EqUpsQFull

section hrdu
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- positive homogeneity of `ρ_w` -/
theorem rho_smul {w : ℝ → ℝ} (hw : IsWeight w) {Y : Ω → ℝ} {M a : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hY : ∀ ω, Y ω ≤ M) : rho μ w (fun ω => a * Y ω) = a * rho μ w Y := by
  rw [rho_eq_interval hw.zero (mul_nonneg ha.le hM)
      (fun ω => mul_le_mul_of_nonneg_left (hY ω) ha.le), rho_eq_interval hw.zero hM hY]
  have e : ∀ t, surv μ (fun ω => a * Y ω) t = surv μ Y (t / a) := by
    intro t; unfold surv; congr 1; ext ω
    exact (div_lt_iff₀' ha).symm
  simp_rw [e]
  rw [intervalIntegral.integral_comp_div (fun s => w (surv μ Y s)) ha.ne', zero_div,
    mul_div_cancel_left₀ _ ha.ne', smul_eq_mul]

/-- H-RDU remark, concave case: (i) applies (common concave `w`, common increasing `u`;
the remaining H-RDU conditions are not needed). -/
theorem hrdu_i {n : ℕ} (hn : 0 < n) (w u : ℝ → ℝ) (hw : IsWeight w)
    (hwc : ConcaveOn ℝ (Icc 0 1) w) (hum : MonotoneOn u (Ici 0)) {X U : Ω → ℝ}
    (hX : Measurable X) {M : ℝ} (hXM : ∀ ω, X ω ≤ M) (hER : ER μ X U) :
    Convex ℝ (Kr μ (fun _ : Fin n => w) (fun _ => u) X) ∧
      ∀ Y, IsPOr μ (fun _ : Fin n => w) (fun _ => u) X Y → ∃ lam : Fin n → ℝ,
        (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ IsLamOptr μ (fun _ => w) (fun _ => u) X lam Y :=
  part_i hn _ _ (fun _ => hw) (fun _ => hwc) (fun _ => hum) hX hXM hER

/-- H-RDU remark, strictly concave case: with `u` linear on `[0, x0]` (`u(0) = 0 < u(x0)`) and
`X ≤ x0`, every Pareto optimum of the RDU agents `(w, u)` is a jackpot allocation. -/
theorem hrdu_iii {n : ℕ} (hn : 0 < n) (w u : ℝ → ℝ) (hw : IsWeight w)
    (hwc : StrictConcaveOn ℝ (Icc 0 1) w) {x0 : ℝ} (hx0 : 0 < x0) (hux0 : 0 < u x0)
    (hlin : ∀ y ∈ Icc (0:ℝ) x0, u y = u x0 / x0 * y) {X U : Ω → ℝ} (hX : Measurable X)
    (hXx0 : ∀ ω, X ω ≤ x0) (hER : ER μ X U) (Y : Fin n → Ω → ℝ)
    (hPO : IsPOr μ (fun _ => w) (fun _ => u) X Y) : IsJackpot μ X Y := by
  set a := u x0 / x0 with ha_def
  have ha : 0 < a := div_pos hux0 hx0
  have conv : ∀ {V : Fin n → Ω → ℝ}, IsAlloc X V → ∀ i,
      rdu μ w u (V i) = a * rdu μ w id (V i) := by
    intro V hV i
    have hb : ∀ ω, V i ω ∈ Icc (0:ℝ) x0 := fun ω =>
      ⟨hV.2.1 i ω, (alloc_le hV i ω).trans (hXx0 ω)⟩
    have e : (fun ω => u (V i ω)) = fun ω => a * V i ω := funext fun ω => hlin _ (hb ω)
    unfold rdu
    have e2 : (fun ω => id (V i ω)) = V i := rfl
    rw [e, e2, choq_eq_rho hw (fun ω => mul_nonneg ha.le (hb ω).1),
      choq_eq_rho hw (fun ω => (hb ω).1), rho_smul hw ha hx0.le (fun ω => (hb ω).2)]
  have hY := hPO.1
  refine part_iii hn (fun _ => w) (fun _ => hw) (fun _ => hwc) hX hXx0 hER Y
    ⟨hY, fun ⟨Z, hZ, hle, i, hlt⟩ => hPO.2 ⟨Z, hZ, fun j => ?_, i, ?_⟩⟩
  · rw [conv hY, conv hZ]; exact mul_le_mul_of_nonneg_left (hle j) ha.le
  · rw [conv hY, conv hZ]; exact mul_lt_mul_of_pos_left hlt ha

end hrdu

universe uΩ

/-- **Theorem eq:ups:Q, bundled.** -/
theorem eq_ups_Q_full :
    -- (i)
    (∀ (Ω : Type uΩ) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ),
      0 < n → ∀ (w u : Fin n → ℝ → ℝ), (∀ i, IsWeight (w i)) →
      (∀ i, ConcaveOn ℝ (Icc 0 1) (w i)) → (∀ i, MonotoneOn (u i) (Ici 0)) →
      ∀ (X U : Ω → ℝ) (M : ℝ), Measurable X → (∀ ω, X ω ≤ M) → ER μ X U →
        Convex ℝ (Kr μ w u X) ∧
          ∀ Y, IsPOr μ w u X Y → ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
            IsLamOptr μ w u X lam Y) ∧
    -- (ii)
    (∀ (Ω : Type uΩ) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
      (w u : Fin n → ℝ → ℝ), (∀ i, IsWeight (w i)) → (∀ i, ConvexOn ℝ (Icc 0 1) (w i)) →
      (∀ i, ConcaveOn ℝ (Ici 0) (u i)) → (∀ i, MonotoneOn (u i) (Ici 0)) →
      (∀ i x, 0 ≤ x → 0 ≤ u i x) → ∀ (X : Ω → ℝ) (M : ℝ), (∀ ω, X ω ≤ M) →
        Convex ℝ (Kr μ w u X)) ∧
    -- (iii)
    (∀ (Ω : Type uΩ) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ),
      0 < n → ∀ (w : Fin n → ℝ → ℝ), (∀ i, IsWeight (w i)) →
      (∀ i, StrictConcaveOn ℝ (Icc 0 1) (w i)) →
      ∀ (X U : Ω → ℝ) (M : ℝ), Measurable X → (∀ ω, X ω ≤ M) → ER μ X U →
        ∀ Y, IsPOr μ w (fun _ => id) X Y → IsJackpot μ X Y) ∧
    -- H-RDU remark, (iii) case ((i) case: `hrdu_i`, an instance of (i))
    (∀ (Ω : Type uΩ) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ),
      0 < n → ∀ (w u : ℝ → ℝ), IsWeight w → StrictConcaveOn ℝ (Icc 0 1) w →
      ∀ x0 : ℝ, 0 < x0 → 0 < u x0 → (∀ y ∈ Icc (0:ℝ) x0, u y = u x0 / x0 * y) →
      ∀ (X U : Ω → ℝ), Measurable X → (∀ ω, X ω ≤ x0) → ER μ X U →
        ∀ Y : Fin n → Ω → ℝ, IsPOr μ (fun _ => w) (fun _ => u) X Y → IsJackpot μ X Y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω _ μ _ n hn w u hw hwc hum X U M hX hXM hER
    exact part_i hn w u hw hwc hum hX hXM hER
  · intro Ω _ μ _ n w u hw hwc huc hum hu0 X M hXM
    exact part_ii w u hw hwc huc hum hu0 X hXM
  · intro Ω _ μ _ n hn w hw hwc X U M hX hXM hER Y hPO
    exact part_iii hn w hw hwc hX hXM hER Y hPO
  · intro Ω _ μ _ n hn w u hw hwc x0 hx0 hux0 hlin X U hX hXx0 hER Y hPO
    exact hrdu_iii hn w u hw hwc hx0 hux0 hlin hX hXx0 hER Y hPO

#print axioms choq_eq_rho
#print axioms part_i
#print axioms part_ii
#print axioms part_iii
#print axioms hrdu_i
#print axioms hrdu_iii
#print axioms eq_ups_Q_full

end EqUpsQFull
