/-
eq:ups:env (Proposition "envelope frontier"), APPROACH/claims/eq.tex; proof APPROACH/proofs/eq.tex,
"Proof of Proposition eq:ups:env".

Claim. Assume ER, a common continuous `w`, any `n` and `X`. Let `K̄ = UPS_{w̄}(X) - R^n_+`.
(a) `K ⊆ K̄`, `K̄` is convex, and `V ≤ V̄` (the optimal values for `w` and `w̄`).
(b) If `u ∈ UPS_w(X)` and no `v ∈ UPS_{w̄}(X)` has `v ≫ u`, then `u` is λ-optimal for some `λ ∈ Δ_n`.
(c) If a jackpot with all winning probabilities at most `γ(w)` is λ-optimal for `w̄`, it is
λ-optimal for `w` and `V(λ) = V̄(λ)`. So a Pareto optimum that is not λ-optimal, if one exists, lies
strictly inside `K̄` and some agent wins with probability above `γ`.

Lean modelling. Probability space `(Ω, μ)`; ER as in opus/Q (`EqUpsQFull.ER μ X U`: `U` uniform on
`[0,1]`, independent of `X`); `X` measurable and bounded above (`X ≤ M` pointwise; allocations are
nonnegative, so `0 ≤ X` wherever an allocation exists); `n ≥ 1`; `IsWeight w`,
`ContinuousOn w [0,1]`, `IsConcEnv w wb`, `γ = γ(w)` via `IsGreatest (gammaSet w wb) γ`.
`UPS`, `Kset` (= `UPS - R^n_+`), `IsLamOpt`, `IsPO` from EqBase (pointwise allocations,
`ρ_w` = `EqBase.rho`). `V(λ) = VX μ X lam w = sup_{Y alloc of X} Σ λ_i ρ_w(Y_i)` for `λ ∈ R^n_+`.
"A jackpot with winning probabilities ≤ γ": an allocation `Z` with `Z_i = X 1_{A_i}` a.s. for a
measurable partition `(A_i)` and `P(A_i ∩ {X > 0}) ≤ γ` (part (c)); part (c') proves the same for
every allocation with `P(Z_i > 0) ≤ γ` (for a jackpot this is the winning probability).
Final sentence, as proved: if `Y` is Pareto optimal and λ-optimal for no `λ ∈ Δ_n`, then
`U_w(Y) ∈ interior K̄`, some allocation `Z` has `U_{w̄}(Z) ≫ U_w(Y)`, and every such `Z` has an agent
`i` with `P(Z_i > 0) > γ` (for a jackpot `Z`: an agent winning with probability above `γ`).
Stronger reading, for `X ≡ 1` on an atomless space (`po_wins_above_gamma_X1`): such a Pareto
optimum `Y` itself has an agent with `P(Y_i > 0) > γ` (proof: otherwise `E Y_i ≤ P(Y_i>0) ≤ γ`,
Jensen for `w̄` and Pareto optimality give `U_w(Y) = ŵ(E Y)`, which no `U_{w̄}(Z)` strictly
dominates since `Σ E Z_i = 1`; then (b) makes `Y` λ-optimal). For general `X` only the reading
about the dominating allocations is proved.

Proof. `w̄` is a weighting function (DomEnvBase.wb_weight; `w̄(0) = 0` uses continuity); `w ≤ w̄`
gives `ρ_w ≤ ρ_{w̄}`; convexity of `K̄` is eq:ups:Q (i) for the concave `w̄`
(EqUpsQFull.part_i, opus/Q, unchanged); (b) is the separation step of codex2/A
(EqUpsEnv.envelope_frontier, unchanged) whose supplied inputs (pointwise dominance, convexity) are
proved here; (c) is EqUpsEnv.transfer_envelope_optimality with the contact identity
`ρ_w(Z_i) = ρ_{w̄}(Z_i)` for `P(Z_i > 0) ≤ γ` proved here (DomEnvBase.rho_eq_env_of_small).
-/
import DomEnvBase
import eq_ups_env
import QCX

open MeasureTheory Set Filter Topology EqBase

namespace EqUpsEnvFull

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `V(λ)` for weighting `w` and total `X`: `sup` over allocations of `X` of `Σ λ_i ρ_w(Y_i)` -/
noncomputable def VX (μ : Measure Ω) (X : Ω → ℝ) {n : ℕ} (lam : Fin n → ℝ) (w : ℝ → ℝ) : ℝ :=
  sSup ((fun Y => ∑ i, lam i * rho μ w (Y i)) '' {Y : Fin n → Ω → ℝ | IsAlloc X Y})

open DomEnvBase EqUpsQFull

variable {w wb : ℝ → ℝ} {n : ℕ} {X : Ω → ℝ}

lemma alloc_le_M {M : ℝ} (hXM : ∀ ω, X ω ≤ M) {Y : Fin n → Ω → ℝ} (hY : IsAlloc X Y)
    (i : Fin n) (ω : Ω) : Y i ω ≤ max M 0 :=
  ((alloc_le hY i ω).trans (hXM ω)).trans (le_max_left _ _)

lemma sSup_image_mono {A : Type*} {S : Set A} {f g : A → ℝ} (hfg : ∀ a ∈ S, f a ≤ g a)
    (hb : BddAbove (g '' S)) : sSup (f '' S) ≤ sSup (g '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (hfg a ha).trans (le_csSup hb ⟨a, ha, rfl⟩)

lemma VX_bdd {M : ℝ} (hXM : ∀ ω, X ω ≤ M) (lam : Fin n → ℝ) (hlam0 : ∀ i, 0 ≤ lam i)
    {f : ℝ → ℝ} (hf : IsWeight f) :
    BddAbove ((fun Y => ∑ i, lam i * rho μ f (Y i)) '' {Y : Fin n → Ω → ℝ | IsAlloc X Y}) := by
  refine ⟨∑ i, lam i * max M 0, ?_⟩
  rintro _ ⟨Y, hY, rfl⟩
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (rho_le_bound hf (le_max_right _ _) (alloc_le_M hXM hY i)) (hlam0 i)

/-- the envelope `K̄` as the downward closure used by eq:ups:Q (i) -/
lemma Kset_eq_Kr (hwbw : IsWeight wb) :
    Kset (n := n) μ wb X = Kr μ (fun _ => wb) (fun _ x => x) X := by
  ext v
  constructor
  · rintro ⟨u, ⟨Y, hY, hu⟩, hle⟩
    exact ⟨u, ⟨Y, hY, fun i => (hu i).trans (choq_eq_rho hwbw (hY.2.1 i)).symm⟩, hle⟩
  · rintro ⟨u, ⟨Y, hY, hu⟩, hle⟩
    exact ⟨u, ⟨Y, hY, fun i => (hu i).trans (choq_eq_rho hwbw (hY.2.1 i))⟩, hle⟩

/-- the downward closure of the range of the `w̄`-utility map is `K̄` -/
lemma down_eq_Kset :
    EqUpsEnv.down (range fun a : {Y : Fin n → Ω → ℝ // IsAlloc X Y} => fun i => rho μ wb (a.1 i))
      = Kset μ wb X := by
  ext z
  constructor
  · rintro ⟨v, ⟨a, rfl⟩, hz⟩
    exact ⟨_, ⟨a.1, a.2, fun i => rfl⟩, hz⟩
  · rintro ⟨u, ⟨Y, hY, hu⟩, hz⟩
    exact ⟨_, ⟨⟨Y, hY⟩, rfl⟩, fun i => (hz i).trans (hu i).le⟩

/-- **eq:ups:env, full statement.** -/
theorem eq_ups_env_full (hn : 0 < n) {U : Ω → ℝ} (hX : Measurable X) {M : ℝ}
    (hXM : ∀ ω, X ω ≤ M) (hER : ER μ X U) (hw : IsWeight w) (hwc : ContinuousOn w (Icc 0 1))
    (hwb : IsConcEnv w wb) {γ : ℝ} (hγ : IsGreatest (gammaSet w wb) γ) :
    -- (a) K ⊆ K̄, K̄ convex, V ≤ V̄
    (Kset (n := n) μ w X ⊆ Kset μ wb X ∧ Convex ℝ (Kset (n := n) μ wb X) ∧
      ∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) → VX μ X lam w ≤ VX μ X lam wb) ∧
    -- (b) no strictly dominating envelope utility ⇒ λ-optimal for some λ ∈ Δ_n
    (∀ Y : Fin n → Ω → ℝ, IsAlloc X Y →
      (¬ ∃ v ∈ UPS (n := n) μ wb X, ∀ i, rho μ w (Y i) < v i) →
      ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ IsLamOpt μ w X lam Y) ∧
    -- (c) a jackpot with winning probabilities ≤ γ that is λ-optimal for w̄
    (∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) → ∀ Z : Fin n → Ω → ℝ, IsAlloc X Z →
      (∃ A : Fin n → Set Ω, (∀ i, MeasurableSet (A i)) ∧ (Pairwise fun i j => Disjoint (A i) (A j)) ∧
        (⋃ i, A i) = univ ∧ (∀ i, Z i =ᵐ[μ] (A i).indicator X) ∧
        ∀ i, μ.real (A i ∩ {ω | 0 < X ω}) ≤ γ) →
      IsLamOpt μ wb X lam Z → IsLamOpt μ w X lam Z ∧ VX μ X lam w = VX μ X lam wb) ∧
    -- (c') the same for every allocation with P(Z_i > 0) ≤ γ
    (∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) → ∀ Z : Fin n → Ω → ℝ, IsAlloc X Z →
      (∀ i, μ.real {ω | 0 < Z i ω} ≤ γ) →
      IsLamOpt μ wb X lam Z → IsLamOpt μ w X lam Z ∧ VX μ X lam w = VX μ X lam wb) ∧
    -- final sentence
    (∀ Y : Fin n → Ω → ℝ, IsPO μ w X Y →
      (¬ ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ IsLamOpt μ w X lam Y) →
      (fun i => rho μ w (Y i)) ∈ interior (Kset μ wb X) ∧
      (∃ Z : Fin n → Ω → ℝ, IsAlloc X Z ∧ ∀ i, rho μ w (Y i) < rho μ wb (Z i)) ∧
      ∀ Z : Fin n → Ω → ℝ, IsAlloc X Z → (∀ i, rho μ w (Y i) < rho μ wb (Z i)) →
        ∃ i, γ < μ.real {ω | 0 < Z i ω}) := by
  have hwbw : IsWeight wb := wb_weight hw hwc hwb
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  -- pointwise dominance ρ_w ≤ ρ_{w̄} on allocations
  have hdom : ∀ Y : Fin n → Ω → ℝ, IsAlloc X Y → ∀ i, rho μ w (Y i) ≤ rho μ wb (Y i) :=
    fun Y hY i => rho_le_env hw hwbw hwb hM0 (alloc_le_M hXM hY i)
  -- convexity of K̄ (eq:ups:Q (i) for the concave w̄)
  have hconvK : Convex ℝ (Kset (n := n) μ wb X) := by
    rw [Kset_eq_Kr hwbw]
    exact (part_i hn (fun _ => wb) (fun _ x => x) (fun _ => hwbw) (fun _ => hwb.1)
      (fun _ => monotoneOn_id) hX hXM hER).1
  -- the utility maps on allocations
  set A := {Y : Fin n → Ω → ℝ // IsAlloc X Y}
  set Uw : A → Fin n → ℝ := fun a i => rho μ w (a.1 i) with hUw
  set Ub : A → Fin n → ℝ := fun a i => rho μ wb (a.1 i) with hUb
  have hUE : ∀ a, Uw a ≤ Ub a := fun a i => hdom a.1 a.2 i
  have hconv : Convex ℝ (EqUpsEnv.down (range Ub)) := by
    rw [hUb, down_eq_Kset]; exact hconvK
  have hVle : ∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) → VX μ X lam w ≤ VX μ X lam wb := by
    intro lam hlam0
    exact sSup_image_mono (fun Y hY => Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hdom Y hY i) (hlam0 i)) (VX_bdd hXM lam hlam0 hwbw)
  -- (b)
  have partb : ∀ Y : Fin n → Ω → ℝ, IsAlloc X Y →
      (¬ ∃ v ∈ UPS (n := n) μ wb X, ∀ i, rho μ w (Y i) < v i) →
      ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ IsLamOpt μ w X lam Y := by
    intro Y hY hno
    have hbd : ¬ ∃ b, ∀ i, Uw ⟨Y, hY⟩ i < Ub b i :=
      fun ⟨b, hb⟩ => hno ⟨Ub b, ⟨b.1, b.2, fun i => rfl⟩, hb⟩
    obtain ⟨-, l, hl0, hl1, hl⟩ := EqUpsEnv.envelope_frontier Uw Ub hUE hconv ⟨Y, hY⟩ hbd
    exact ⟨l, hl0, hl1, hY, fun Z hZ => hl ⟨Z, hZ⟩⟩
  -- (c')
  have partc' : ∀ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) → ∀ Z : Fin n → Ω → ℝ, IsAlloc X Z →
      (∀ i, μ.real {ω | 0 < Z i ω} ≤ γ) →
      IsLamOpt μ wb X lam Z → IsLamOpt μ w X lam Z ∧ VX μ X lam w = VX μ X lam wb := by
    intro lam hlam0 Z hZ hsmall hopt
    have hcontact : Uw ⟨Z, hZ⟩ = Ub ⟨Z, hZ⟩ := funext fun i => rho_eq_env_of_small hγ (hsmall i)
    obtain ⟨hU, heq⟩ := EqUpsEnv.transfer_envelope_optimality Uw Ub hUE lam hlam0 ⟨Z, hZ⟩
      hcontact (fun a => hopt.2 a.1 a.2)
    have hlo : IsLamOpt μ w X lam Z := ⟨hZ, fun T hT => hU ⟨T, hT⟩⟩
    refine ⟨hlo, le_antisymm (hVle lam hlam0) ?_⟩
    have hbw : BddAbove ((fun Y => ∑ i, lam i * rho μ w (Y i)) '' {Y : Fin n → Ω → ℝ | IsAlloc X Y}) :=
      ⟨_, by rintro _ ⟨T, hT, rfl⟩; exact hlo.2 T hT⟩
    calc VX μ X lam wb ≤ ∑ i, lam i * rho μ wb (Z i) :=
          csSup_le ⟨_, Z, hZ, rfl⟩ (by rintro _ ⟨T, hT, rfl⟩; exact hopt.2 T hT)
      _ = ∑ i, lam i * rho μ w (Z i) := heq.symm
      _ ≤ VX μ X lam w := le_csSup hbw ⟨Z, hZ, rfl⟩
  refine ⟨⟨?_, hconvK, hVle⟩, partb, ?_, partc', ?_⟩
  · -- K ⊆ K̄
    rintro v ⟨u, ⟨Y, hY, hu⟩, hle⟩
    exact ⟨fun i => rho μ wb (Y i), ⟨Y, hY, fun i => rfl⟩,
      fun i => (hle i).trans ((hu i).le.trans (hdom Y hY i))⟩
  · -- (c) jackpot form
    rintro lam hlam0 Z hZ ⟨Aset, -, -, -, hZA, hwin⟩ hopt
    refine partc' lam hlam0 Z hZ (fun i => ?_) hopt
    have hset : {ω | 0 < Z i ω} =ᵐ[μ] (Aset i ∩ {ω | 0 < X ω}) := by
      filter_upwards [hZA i] with ω hω
      show (0 < Z i ω) = (ω ∈ Aset i ∩ {ω | 0 < X ω})
      rw [hω]
      by_cases h : ω ∈ Aset i <;> simp [h]
    rw [measureReal_congr hset]
    exact hwin i
  · -- final sentence
    intro Y hPO hnot
    have hex : ∃ Z : Fin n → Ω → ℝ, IsAlloc X Z ∧ ∀ i, rho μ w (Y i) < rho μ wb (Z i) := by
      by_contra hno
      refine hnot (partb Y hPO.1 ?_)
      rintro ⟨v, ⟨Z, hZ, hv⟩, hlt⟩
      exact hno ⟨Z, hZ, fun i => (hlt i).trans_le (hv i).le⟩
    refine ⟨?_, hex, ?_⟩
    · obtain ⟨Z, hZ, hlt⟩ := hex
      have hopen : IsOpen {v : Fin n → ℝ | ∀ i, v i < rho μ wb (Z i)} := by
        rw [show {v : Fin n → ℝ | ∀ i, v i < rho μ wb (Z i)} =
          ⋂ i, {v : Fin n → ℝ | v i < rho μ wb (Z i)} by ext; simp]
        exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
      refine interior_maximal ?_ hopen hlt
      intro v hv
      exact ⟨_, ⟨Z, hZ, fun i => rfl⟩, fun i => (hv i).le⟩
    · intro Z hZ hlt
      by_contra hsmall
      push_neg at hsmall
      apply hPO.2
      refine ⟨Z, hZ, fun i => ?_, ⟨⟨0, hn⟩, ?_⟩⟩
      · rw [rho_eq_env_of_small hγ (hsmall i)]; exact (hlt i).le
      · rw [rho_eq_env_of_small hγ (hsmall _)]; exact hlt _

/-! ### Constant wealth: the Pareto optimum itself has an agent winning with probability above `γ`

For `X ≡ 1` on an atomless space the last sentence of the claim also holds in the stronger reading
"some agent of the Pareto optimum `Y` itself is positive with probability above `γ`". -/

/-- Jensen for the concave envelope: `ρ_{w̄}(Z) ≤ w̄(E Z)` for `0 ≤ Z ≤ 1` -/
lemma rho_le_wb_mean (hwbw : IsWeight wb) (hwbc : ConcaveOn ℝ (Icc 0 1) wb) {Z : Ω → ℝ}
    (hZm : Measurable Z) (h0 : ∀ ω, 0 ≤ Z ω) (h1 : ∀ ω, Z ω ≤ 1) :
    rho μ wb Z ≤ wb (∫ ω, Z ω ∂μ) := by
  rw [rho_eq_interval hwbw.zero zero_le_one h1, integral_eq_surv hZm h0 zero_le_one h1]
  exact jensen_antitone hwbw hwbc (surv_antitone Z) (fun v => surv_mem v)

lemma alloc1_mean {Y : Fin n → Ω → ℝ} (hY : IsAlloc (fun _ => (1:ℝ)) Y) :
    (fun i => ∫ ω, Y i ω ∂μ) ∈ StackCore.simplex n := by
  have hint : ∀ i, Integrable (Y i) μ := fun i =>
    integrable_of_bounded (hY.1 i) (hY.2.1 i) (StackCore.alloc_one hY i)
  refine ⟨fun i => integral_nonneg (hY.2.1 i), ?_⟩
  rw [← integral_finsetSum _ fun i _ => hint i]
  simp [hY.2.2]

theorem po_wins_above_gamma_X1 (ha : EqAtomless.Atomless μ) (hn : 0 < n) {U : Ω → ℝ}
    (hER : ER μ (fun _ => (1:ℝ)) U) (hw : IsWeight w) (hwc : ContinuousOn w (Icc 0 1))
    (hwb : IsConcEnv w wb) {γ : ℝ} (hγ : IsGreatest (gammaSet w wb) γ)
    (Y : Fin n → Ω → ℝ) (hPO : IsPO μ w (fun _ => (1:ℝ)) Y)
    (hnot : ¬ ∃ lam : Fin n → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      IsLamOpt μ w (fun _ => (1:ℝ)) lam Y) :
    ∃ i, γ < μ.real {ω | 0 < Y i ω} := by
  have hwbw : IsWeight wb := wb_weight hw hwc hwb
  have hY := hPO.1
  by_contra hsmall
  push_neg at hsmall
  have partb := (eq_ups_env_full hn measurable_const (fun _ => le_rfl) hER hw hwc hwb hγ).2.1
  apply hnot
  refine partb Y hY ?_
  rintro ⟨v, ⟨Z, hZ, hv⟩, hlt⟩
  set p : Fin n → ℝ := fun i => ∫ ω, Y i ω ∂μ with hp
  have hps : p ∈ StackCore.simplex n := alloc1_mean hY
  have hpγ : ∀ i, p i ≤ γ := by
    intro i
    refine le_trans ?_ (hsmall i)
    have hmeas : MeasurableSet {ω | 0 < Y i ω} := measurableSet_lt measurable_const (hY.1 i)
    rw [← integral_indicator_one hmeas]
    refine integral_mono (integrable_of_bounded (hY.1 i) (hY.2.1 i) (StackCore.alloc_one hY i))
      ((integrable_const (1:ℝ)).indicator hmeas) fun ω => ?_
    by_cases h : 0 < Y i ω
    · simp [h, StackCore.alloc_one hY i ω]
    · simp [h]; linarith [hY.2.1 i ω]
  -- the utilities of `Y` are below the jackpot utilities `w(p_i) = w̄(p_i)`
  have hu_le : ∀ i, rho μ w (Y i) ≤ w (p i) := by
    intro i
    rw [rho_eq_env_of_small hγ (hsmall i), hγ.1.2 (p i) ⟨(hps.1 i), hpγ i⟩]
    exact rho_le_wb_mean hwbw hwb.1 (hY.1 i) (hY.2.1 i) (StackCore.alloc_one hY i)
  obtain ⟨J, hJ, -, hJr⟩ := StackJack.jackpot_exists ha hps
  have hu_eq : ∀ i, rho μ w (Y i) = wb (p i) := by
    intro i
    rw [← hγ.1.2 (p i) ⟨(hps.1 i), hpγ i⟩]
    refine le_antisymm (hu_le i) (not_lt.1 fun hlt' => hPO.2 ⟨J, hJ, fun j => ?_, i, ?_⟩)
    · rw [hJr w hw.zero j]; exact hu_le j
    · rw [hJr w hw.zero i]; exact hlt'
  -- a strictly dominating envelope utility would need `E Z_i > p_i` for every `i`
  set q : Fin n → ℝ := fun i => ∫ ω, Z i ω ∂μ with hq
  have hqs : q ∈ StackCore.simplex n := alloc1_mean hZ
  have hpq : ∀ i, p i < q i := by
    intro i
    by_contra hle
    push_neg at hle
    have h1 : v i ≤ wb (q i) := (hv i).le.trans
      (rho_le_wb_mean hwbw hwb.1 (hZ.1 i) (hZ.2.1 i) (StackCore.alloc_one hZ i))
    have h2 : wb (q i) ≤ wb (p i) :=
      wb_mono hw hwb (StackCore.simplex_mem hqs i) (StackCore.simplex_mem hps i) hle
    have h3 := hlt i
    rw [hu_eq i] at h3
    linarith
  have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
    (fun i _ => hpq i)
  rw [hps.2, hqs.2] at this
  exact lt_irrefl _ this

end EqUpsEnvFull

#print axioms EqUpsEnvFull.eq_ups_env_full
#print axioms EqUpsEnvFull.po_wins_above_gamma_X1
