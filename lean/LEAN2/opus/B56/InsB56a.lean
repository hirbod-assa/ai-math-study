/-
ins:prop:B56 (large pools), part (a).

(a) Claim.  Independent identical losses X_1..X_N on [0,M], capital A = N a with a > 0, f continuous:
if N > M/a then for every contract I_i and any contracts of the others,
  0 ≤ J_i^N - J_i^0 ≤ M ω_f(δ_N),   δ_N = exp(-2 (N a - M)^2 / ((N-1) M^2)),
ω_f a modulus of continuity of f, J^0 the no-default cost; so I_0 (the no-default optimum) is an
ε_N-equilibrium with ε_N = M ω_f(δ_N) → 0.

(b) Lean objects.  (Ω, μ) a probability space; losses `X j : Ω → ℝ` measurable, `iIndepFun X μ`,
values in [0,M].  Contracts `I j : ℝ → ℝ` measurable with 0 ≤ I j x ≤ x on [0,M] (what admissibility
gives).  Premium `prem j = (1+ρ) E[I j (X j)]`, ρ ≥ 0.  Promises T = Σ_j I_j(X_j); the realised fraction
`recov` is min{1, (A + Σ_j P_j)/T}, and 1 if T = 0 (the document's ex-post proportional rule).
`rhoF f M Z = ∫_0^M f(P(Z > s)) ds`: the distortion risk measure ρ_f(Z) = ∫_0^∞ f(P(Z>s)) ds of the
document for Z with values in [0,M] (the integrand vanishes for s ≥ M because f(0) = 0; f(0)=0 is not
even needed here since both costs use the same formula).  `costN` is player i's cost
ρ_f(X_i - R I_i(X_i)) + P_i; `cost0` the no-default cost ρ_f(X_i - I_i(X_i)) + P_i.
The modulus: ω nondecreasing on [0,∞) with f u - f v ≤ ω(u - v) for 0 ≤ v ≤ u ≤ 1 (any modulus of
continuity of f, which exists because f is continuous on [0,1]); f nondecreasing on [0,1].

(c) Differences: identical distribution is not used (independence suffices); losses take values in
[0,M] everywhere rather than a.s.; "N > M/a" is written M < N a.  The ε-equilibrium statement is
`B56a_eps_equilibrium` (for an I_0 minimising the no-default cost of player i among the given
contracts); the limit ε_N → 0 is proved for any modulus continuous at zero with value zero.  Part (b) (comonotone losses, mean-field equilibrium via
a fixed-point theorem) is NOT covered.  Proof: Hoeffding's inequality from Mathlib
(`HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`, `hasSubgaussianMGF_of_mem_Icc`).
-/
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory ProbabilityTheory Set Finset Real Filter Topology
open scoped NNReal

namespace InsB56

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- ρ_f(Z) = ∫_0^M f(P(Z > s)) ds for Z with values in [0,M]. -/
noncomputable def rhoF (f : ℝ → ℝ) (M : ℝ) (Z : Ω → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..M, f (μ.real {ω | s < Z ω})

variable {N : ℕ}

noncomputable def prem (ρ : ℝ) (X : Fin N → Ω → ℝ) (I : Fin N → ℝ → ℝ) (j : Fin N) : ℝ :=
  (1 + ρ) * μ[fun ω => I j (X j ω)]

/-- the realised pro-rata fraction -/
noncomputable def recov (A ρ : ℝ) (X : Fin N → Ω → ℝ) (I : Fin N → ℝ → ℝ) (ω : Ω) : ℝ :=
  if (∑ j, I j (X j ω)) = 0 then 1 else min 1 ((A + ∑ j, prem μ ρ X I j) / ∑ j, I j (X j ω))

noncomputable def costN (f : ℝ → ℝ) (M A ρ : ℝ) (X : Fin N → Ω → ℝ) (I : Fin N → ℝ → ℝ) (i : Fin N) : ℝ :=
  rhoF μ f M (fun ω => X i ω - recov μ A ρ X I ω * I i (X i ω)) + prem μ ρ X I i

noncomputable def cost0 (f : ℝ → ℝ) (M ρ : ℝ) (X : Fin N → Ω → ℝ) (I : Fin N → ℝ → ℝ) (i : Fin N) : ℝ :=
  rhoF μ f M (fun ω => X i ω - I i (X i ω)) + prem μ ρ X I i

lemma rhoF_integrable {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1)) {M : ℝ} (Z : Ω → ℝ) :
    IntervalIntegrable (fun s => f (μ.real {ω | s < Z ω})) volume 0 M := by
  apply AntitoneOn.intervalIntegrable
  intro s _ t _ hst
  apply hf ⟨measureReal_nonneg, measureReal_le_one⟩ ⟨measureReal_nonneg, measureReal_le_one⟩
  exact measureReal_mono (fun ω (h : t < Z ω) => lt_of_le_of_lt hst h)

/-- Comparison of `ρ_f` for `Z ≤ Z'` that agree off `D`. -/
lemma rhoF_compare {f w : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1)) (hw : MonotoneOn w (Ici 0))
    (hmod : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, v ≤ u → f u - f v ≤ w (u - v))
    {M δ : ℝ} (hM : 0 ≤ M) {Z Z' : Ω → ℝ} {D : Set Ω}
    (hle : ∀ ω, Z ω ≤ Z' ω) (heq : ∀ ω ∉ D, Z' ω = Z ω) (hD : μ.real D ≤ δ) :
    0 ≤ rhoF μ f M Z' - rhoF μ f M Z ∧ rhoF μ f M Z' - rhoF μ f M Z ≤ M * w δ := by
  have i1 := rhoF_integrable μ hf (M := M) Z
  have i2 := rhoF_integrable μ hf (M := M) Z'
  have hP : ∀ s, μ.real {ω | s < Z ω} ≤ μ.real {ω | s < Z' ω} := fun s =>
    measureReal_mono (fun ω (h : s < Z ω) => lt_of_lt_of_le h (hle ω))
  have hQ : ∀ s, μ.real {ω | s < Z' ω} ≤ μ.real {ω | s < Z ω} + δ := by
    intro s
    have hsub : {ω | s < Z' ω} ⊆ {ω | s < Z ω} ∪ D := by
      intro ω (h : s < Z' ω)
      by_cases hω : ω ∈ D
      · exact Or.inr hω
      · exact Or.inl (show s < Z ω by rw [← heq ω hω]; exact h)
    calc μ.real {ω | s < Z' ω} ≤ μ.real ({ω | s < Z ω} ∪ D) := measureReal_mono hsub
      _ ≤ μ.real {ω | s < Z ω} + μ.real D := measureReal_union_le _ _
      _ ≤ _ := by linarith
  have mem : ∀ s, μ.real {ω | s < Z ω} ∈ Icc (0:ℝ) 1 := fun s => ⟨measureReal_nonneg, measureReal_le_one⟩
  have mem' : ∀ s, μ.real {ω | s < Z' ω} ∈ Icc (0:ℝ) 1 := fun s => ⟨measureReal_nonneg, measureReal_le_one⟩
  unfold rhoF
  rw [← intervalIntegral.integral_sub i2 i1]
  constructor
  · apply intervalIntegral.integral_nonneg hM
    intro s _
    exact sub_nonneg.2 (hf (mem s) (mem' s) (hP s))
  · have : M * w δ = ∫ s in (0:ℝ)..M, w δ := by simp
    rw [this]
    apply intervalIntegral.integral_mono_on hM (i2.sub i1) intervalIntegrable_const
    intro s _
    refine (hmod _ (mem' s) _ (mem s) (hP s)).trans ?_
    exact hw (sub_nonneg.2 (hP s)) (le_trans (sub_nonneg.2 (hP s)) (by linarith [hQ s]))
      (by linarith [hQ s])

/-- **ins:prop:B56 (a)**. -/
theorem B56a (X : Fin N → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    {M : ℝ} (hM : 0 < M) (hXM : ∀ j ω, X j ω ∈ Icc 0 M)
    (I : Fin N → ℝ → ℝ) (hI : ∀ j, Measurable (I j)) (hIx : ∀ j, ∀ x ∈ Icc 0 M, 0 ≤ I j x ∧ I j x ≤ x)
    {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : M < N * a)
    {f w : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1)) (hw : MonotoneOn w (Ici 0))
    (hmod : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, v ≤ u → f u - f v ≤ w (u - v)) (i : Fin N) :
    0 ≤ costN μ f M (N * a) ρ X I i - cost0 μ f M ρ X I i ∧
      costN μ f M (N * a) ρ X I i - cost0 μ f M ρ X I i
        ≤ M * w (exp (-2 * (N * a - M) ^ 2 / ((N - 1) * M ^ 2))) := by
  -- the variables I_j(X_j) and their means
  set V : Fin N → Ω → ℝ := fun j ω => I j (X j ω) with hV
  have hVm : ∀ j, Measurable (V j) := fun j => (hI j).comp (hX j)
  have hVb : ∀ j ω, V j ω ∈ Icc 0 M := fun j ω =>
    ⟨(hIx j _ (hXM j ω)).1, (hIx j _ (hXM j ω)).2.trans (hXM j ω).2⟩
  set E : Fin N → ℝ := fun j => μ[V j] with hE
  have hE0 : ∀ j, 0 ≤ E j := fun j => integral_nonneg (fun ω => (hVb j ω).1)
  have hP : ∀ j, E j ≤ prem μ ρ X I j := by
    intro j
    show E j ≤ (1 + ρ) * μ[fun ω => I j (X j ω)]
    have : (1 + ρ) * E j = E j + ρ * E j := by ring
    rw [show μ[fun ω => I j (X j ω)] = E j from rfl, this]
    nlinarith [hE0 j]
  -- centred variables, independent and sub-Gaussian
  set Y : Fin N → Ω → ℝ := fun j ω => V j ω - E j with hY
  have hYind : iIndepFun Y μ := by
    have := hind.comp (fun j x => I j x - E j) (fun j => (hI j).sub measurable_const)
    exact this
  have hsub : ∀ j ∈ (univ.erase i), HasSubgaussianMGF (Y j) ((‖M - 0‖₊ / 2) ^ 2) μ := by
    intro j _
    exact hasSubgaussianMGF_of_mem_Icc (hVm j).aemeasurable (Filter.Eventually.of_forall (hVb j))
  set ε := N * a - M with hε
  have hε0 : 0 ≤ ε := by linarith
  have hoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hYind hsub hε0
  -- the default event lies in the Hoeffding event
  set R := recov μ (N * a) ρ X I with hR
  set D : Set Ω := {ω | R ω < 1} with hD
  have hDsub : D ⊆ {ω | ε ≤ ∑ j ∈ univ.erase i, Y j ω} := by
    intro ω (hω : R ω < 1)
    simp only [Set.mem_ofPred_eq]
    have hT : (∑ j, I j (X j ω)) ≠ 0 := by
      intro h0; simp [hR, recov, h0] at hω
    have hTpos : 0 < ∑ j, I j (X j ω) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => (hVb j ω).1) (Ne.symm hT)
    have hlt : (N * a + ∑ j, prem μ ρ X I j) / (∑ j, I j (X j ω)) < 1 := by
      have : R ω = min 1 ((N * a + ∑ j, prem μ ρ X I j) / ∑ j, I j (X j ω)) := by
        simp [hR, recov, hT]
      rw [this] at hω
      exact (min_lt_iff.1 hω).resolve_left (lt_irrefl 1)
    rw [div_lt_one hTpos] at hlt
    have split : (∑ j, I j (X j ω)) = V i ω + ∑ j ∈ univ.erase i, V j ω := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have splitP : (∑ j, prem μ ρ X I j) = prem μ ρ X I i + ∑ j ∈ univ.erase i, prem μ ρ X I j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hPE : ∑ j ∈ univ.erase i, E j ≤ ∑ j ∈ univ.erase i, prem μ ρ X I j :=
      Finset.sum_le_sum fun j _ => hP j
    have hYs : ∑ j ∈ univ.erase i, Y j ω = ∑ j ∈ univ.erase i, V j ω - ∑ j ∈ univ.erase i, E j := by
      rw [← Finset.sum_sub_distrib]
    have hPi : 0 ≤ prem μ ρ X I i := (hE0 i).trans (hP i)
    have hVi := (hVb i ω).2
    rw [hYs]
    linarith
  have hDle : μ.real D ≤ exp (-2 * (N * a - M) ^ 2 / ((N - 1) * M ^ 2)) := by
    refine (measureReal_mono hDsub).trans (le_of_le_of_eq hoeff ?_)
    congr 1
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hN1,
      Nat.cast_one, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, NNReal.coe_ofNat, sub_zero,
      Real.norm_eq_abs, abs_of_pos hM, hε]
    by_cases h1 : (N : ℝ) - 1 = 0
    · rw [h1]; simp
    · field_simp
  -- the comparison of the two retained losses
  have hR01 : ∀ ω, 0 ≤ R ω ∧ R ω ≤ 1 := by
    intro ω
    simp only [hR, recov]
    split_ifs with hT
    · exact ⟨zero_le_one, le_rfl⟩
    · have hTpos : 0 < ∑ j, I j (X j ω) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ => (hVb j ω).1) (Ne.symm hT)
      refine ⟨le_min zero_le_one (div_nonneg ?_ hTpos.le), min_le_left _ _⟩
      have : 0 ≤ ∑ j, prem μ ρ X I j := Finset.sum_nonneg fun j _ => (hE0 j).trans (hP j)
      nlinarith
  have cmp := rhoF_compare μ hf hw hmod hM.le (D := D)
    (Z := fun ω => X i ω - I i (X i ω)) (Z' := fun ω => X i ω - R ω * I i (X i ω))
    (fun ω => by
      have := (hR01 ω).2; have := (hVb i ω).1
      show X i ω - I i (X i ω) ≤ X i ω - R ω * I i (X i ω)
      nlinarith)
    (fun ω hω => by
      have h1 : R ω = 1 := le_antisymm (hR01 ω).2 (not_lt.1 hω)
      show X i ω - R ω * I i (X i ω) = X i ω - I i (X i ω)
      rw [h1, one_mul])
    hDle
  have e : costN μ f M (N * a) ρ X I i - cost0 μ f M ρ X I i =
      rhoF μ f M (fun ω => X i ω - R ω * I i (X i ω)) - rhoF μ f M (fun ω => X i ω - I i (X i ω)) := by
    simp only [costN, cost0, hR]; ring
  rw [e]
  exact cmp

/-- The ε-equilibrium consequence: if `I0` minimises player `i`'s no-default cost against every
alternative contract `I'` (all other players keeping `I0`), then no unilateral deviation `I'` lowers the
cost with default by more than `ε_N = M ω(δ_N)`. -/
theorem B56a_eps_equilibrium (X : Fin N → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    {M : ℝ} (hM : 0 < M) (hXM : ∀ j ω, X j ω ∈ Icc 0 M)
    (I0 : Fin N → ℝ → ℝ) (i : Fin N) (I' : ℝ → ℝ)
    (hI0 : ∀ j, Measurable (I0 j)) (hI0x : ∀ j, ∀ x ∈ Icc 0 M, 0 ≤ I0 j x ∧ I0 j x ≤ x)
    (hI' : Measurable I') (hI'x : ∀ x ∈ Icc 0 M, 0 ≤ I' x ∧ I' x ≤ x)
    {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : M < N * a)
    {f w : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1)) (hw : MonotoneOn w (Ici 0))
    (hmod : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, v ≤ u → f u - f v ≤ w (u - v))
    (hopt : cost0 μ f M ρ X I0 i ≤ cost0 μ f M ρ X (Function.update I0 i I') i) :
    costN μ f M (N * a) ρ X I0 i ≤ costN μ f M (N * a) ρ X (Function.update I0 i I') i
      + M * w (exp (-2 * (N * a - M) ^ 2 / ((N - 1) * M ^ 2))) := by
  have h1 := (B56a μ X hX hind hM hXM I0 hI0 hI0x hρ ha hf hw hmod i).2
  have h2 := (B56a μ X hX hind hM hXM (Function.update I0 i I')
    (fun j => by
      by_cases h : j = i
      · subst h; rw [Function.update_self]; exact hI'
      · rw [Function.update_of_ne h]; exact hI0 j)
    (fun j => by
      by_cases h : j = i
      · subst h; rw [Function.update_self]; exact hI'x
      · rw [Function.update_of_ne h]; exact hI0x j)
    hρ ha hf hw hmod i).1
  linarith

/-- The Hoeffding exponent tends to minus infinity along the pool sizes. -/
theorem B56_exponent {M a : ℝ} (hM : 0 < M) (ha : 0 < a) :
    Tendsto (fun N : ℕ => -2 * ((N : ℝ) * a - M)^2 / (((N : ℝ) - 1) * M^2))
      atTop atBot := by
  refine tendsto_atBot.2 fun b => ?_
  have hlin : Tendsto (fun N : ℕ => (N : ℝ) * (a^2 / (2*M^2))) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by positivity)
  have he := (tendsto_atTop.1 hlin) (-b)
  have hn := (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) (max 2 (2*M/a))
  filter_upwards [he, hn] with N hN hlarge
  have hn2 : (2 : ℝ) ≤ N := (le_max_left _ _).trans hlarge
  have hm : 2*M ≤ (N : ℝ)*a := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hlarge)
  have hd : 0 < ((N : ℝ)-1)*M^2 := mul_pos (by linarith) (by positivity)
  have hs : ((N : ℝ)*a)^2 ≤ 4*((N : ℝ)*a-M)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (N : ℝ)*a-2*M by linarith)
      (show 0 ≤ 3*(N : ℝ)*a-2*M by linarith)]
  have hc : (N : ℝ) * (a^2 / (2*M^2)) ≤
      2*((N : ℝ)*a-M)^2 / (((N : ℝ)-1)*M^2) := by
    apply (le_div_iff₀ hd).mpr
    have hm2 : 2*M^2 ≠ 0 := by positivity
    field_simp [hm2]
    have hna : 0 ≤ (N : ℝ)*a^2 := by positivity
    nlinarith only [hs, hna]
  have hneg : -2 * ((N : ℝ)*a-M)^2 / (((N : ℝ)-1)*M^2) =
      -(2 * ((N : ℝ)*a-M)^2 / (((N : ℝ)-1)*M^2)) := by ring
  rw [hneg]
  linarith

theorem B56a_epsilon_tendsto_zero {M a : ℝ} (hM : 0 < M) (ha : 0 < a)
    {w : ℝ → ℝ} (hw : ContinuousAt w 0) (hw0 : w 0 = 0) :
    Tendsto (fun N : ℕ => M * w (exp (-2 * ((N : ℝ)*a-M)^2 / (((N : ℝ)-1)*M^2))))
      atTop (𝓝 0) := by
  have h := tendsto_const_nhds (x := M) |>.mul
    (hw.tendsto.comp (Real.tendsto_exp_atBot.comp (B56_exponent hM ha)))
  simpa [hw0, Function.comp_def] using h

end InsB56

#print axioms InsB56.B56a
#print axioms InsB56.B56a_eps_equilibrium

#print axioms InsB56.B56a_epsilon_tendsto_zero
