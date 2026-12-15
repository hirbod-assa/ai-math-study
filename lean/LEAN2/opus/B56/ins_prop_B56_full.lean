/-
ins:prop:B56 (large pools), parts (a) and (b), bundled.

(a) [InsB56a.lean = wave5/C/ins_prop_B56.lean, unchanged] independent losses: the default can only
    raise a player's cost, by at most M ω_f(δ_N); I_0 is an ε_N-equilibrium; ε_N → 0.
(b) [B56Base, B56Exist, B56NPlayer, B56Below] comonotone losses X_j = X, capital A = N a:
    * the mean-field recovery φ_I(x) = min{1, (a + P(I))/I(x)} is nonincreasing;
    * uniformly in the contracts, the N-player cost (others at I, own I') is within
      epsN = 4 M² (a + (1+ρ)M) / (a² (N-1)) of the mean-field cost ρ_f(X - φ_I(X) I'(X)) + P(I');
    * a mean-field equilibrium (an admissible I that is a best reply, among all admissible
      contracts, to its own recovery φ_I) exists — for any distortion f (no continuity needed);
    * every mean-field equilibrium is a 2·epsN-equilibrium of the N-player game, 2·epsN ≤ C/N;
    * every mean-field equilibrium lies below I_0: increments I(y) - I(x) ≤ I_0(y) - I_0(x),
      I ≤ I_0 on [0,M], and I' = 0 a.e. on {m_0 > 0}; I_0 (full cession exactly on {m_0 ≤ 0})
      is admissible and minimises the no-default cost.
Modelling: (Ω, μ) probability space, X measurable with values in [0,M] (M > 0), ρ ≥ 0 (loading,
expected-value premium P(I) = (1+ρ) E I(X)), a > 0; contracts are the document's admissible
indemnities (I 0 = 0, I and x - I x nondecreasing on [0,M]); ρ_f(Z) = ∫_0^M f(P(Z>s)) ds;
distortion f: nondecreasing on [0,1], f 0 = 0, f 1 = 1.  The N-player game is part (a)'s game
(`costN`, ex-post proportional recovery with premiums backing claims) with all losses equal to X.
Fixed point: Kakutani in finite dimension (external library, lead-built) on grid games, plus
compactness (Tychonoff) of the admissible contracts; no fixed point is assumed.
-/
import B56Below

open MeasureTheory ProbabilityTheory Set Filter Topology Real

namespace InsB56

universe u

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma phiMF_antiOn {M ρ a : ℝ} (hM : 0 < M) (hρ : 0 ≤ ρ) (ha : 0 < a) {X : Ω → ℝ}
    (hXM : ∀ ω, X ω ∈ Icc 0 M) {I : ℝ → ℝ} (hI : Adm M I) :
    AntitoneOn (phiMF μ ρ a X I) (Icc 0 M) := by
  have e : ∀ x ∈ Icc 0 M, phiMF μ ρ a X I x = phiMF μ ρ a X (nrm M I) x := by
    intro x hx
    unfold phiMF
    rw [← premX_nrm μ ρ hXM I, nrm_of_mem I hx]
  intro x hx y hy hxy
  rw [e x hx, e y hy]
  exact phiMF_anti μ hρ ha (hI.nadm hM.le) hxy

theorem MFE_below_I0 {f : ℝ → ℝ} (hf : IsDist f) {M : ℝ} (hM : 0 < M) {ρ a : ℝ} (hρ : 0 ≤ ρ)
    (ha : 0 < a) {X : Ω → ℝ} (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M) {I : ℝ → ℝ}
    (hI : IsMFE μ f M ρ a X I) :
    (∀ x y, 0 ≤ x → x ≤ y → y ≤ M → I y - I x ≤ I0 μ f M ρ X y - I0 μ f M ρ X x) ∧
    (∀ x ∈ Icc 0 M, I x ≤ I0 μ f M ρ X x) ∧
    (∀ᵐ t, t ∈ Ioc 0 M → 0 < m0 μ f ρ X t → deriv (nrm M I) t = 0) := by
  have hn := hI.1.nadm hM.le
  have hbest : ∀ J, NAdm M J →
      costMF μ f M ρ a X (nrm M I) (nrm M I) ≤ costMF μ f M ρ a X (nrm M I) J := by
    intro J hJ
    have h1 := hI.2 J hJ.adm
    rw [costMF_nrm μ f ρ a hXM I I, costMF_nrm μ f ρ a hXM I J, hJ.nrm_eq] at h1
    exact h1
  obtain ⟨h1, h2⟩ := below_core μ hf hM hρ ha hX hXM hn hbest
  have hv : ∀ x ∈ Icc 0 M, nrm M I x = I x := fun x hx => nrm_of_mem I hx
  refine ⟨fun x y hx hxy hy => ?_, fun x hx => ?_, h2⟩
  · have := h1 x y hx hxy hy
    rwa [hv x ⟨hx, hxy.trans hy⟩, hv y ⟨hx.trans hxy, hy⟩] at this
  · have := h1 0 x le_rfl hx.1 hx.2
    rw [hv x hx, hv 0 ⟨le_rfl, hM.le⟩, hI.1.1, sub_zero] at this
    have h0 : I0 μ f M ρ X 0 = 0 := intervalIntegral.integral_same
    linarith

/-- **ins:prop:B56, parts (a) and (b).** -/
theorem ins_prop_B56_full :
    -- (a) independent losses, capital N a
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
      (X : Fin N → Ω → ℝ), (∀ j, Measurable (X j)) → iIndepFun X μ →
      ∀ {M : ℝ}, 0 < M → (∀ j ω, X j ω ∈ Icc 0 M) →
      ∀ (I : Fin N → ℝ → ℝ), (∀ j, Measurable (I j)) → (∀ j, ∀ x ∈ Icc 0 M, 0 ≤ I j x ∧ I j x ≤ x) →
      ∀ {ρ a : ℝ}, 0 ≤ ρ → M < N * a →
      ∀ {f w : ℝ → ℝ}, MonotoneOn f (Icc 0 1) → MonotoneOn w (Ici 0) →
      (∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, v ≤ u → f u - f v ≤ w (u - v)) → ∀ i : Fin N,
        0 ≤ costN μ f M (N * a) ρ X I i - cost0 μ f M ρ X I i ∧
        costN μ f M (N * a) ρ X I i - cost0 μ f M ρ X I i
          ≤ M * w (exp (-2 * (N * a - M) ^ 2 / ((N - 1) * M ^ 2)))) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
      (X : Fin N → Ω → ℝ), (∀ j, Measurable (X j)) → iIndepFun X μ →
      ∀ {M : ℝ}, 0 < M → (∀ j ω, X j ω ∈ Icc 0 M) →
      ∀ (I0' : Fin N → ℝ → ℝ) (i : Fin N) (I' : ℝ → ℝ), (∀ j, Measurable (I0' j)) →
      (∀ j, ∀ x ∈ Icc 0 M, 0 ≤ I0' j x ∧ I0' j x ≤ x) → Measurable I' →
      (∀ x ∈ Icc 0 M, 0 ≤ I' x ∧ I' x ≤ x) → ∀ {ρ a : ℝ}, 0 ≤ ρ → M < N * a →
      ∀ {f w : ℝ → ℝ}, MonotoneOn f (Icc 0 1) → MonotoneOn w (Ici 0) →
      (∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, v ≤ u → f u - f v ≤ w (u - v)) →
      cost0 μ f M ρ X I0' i ≤ cost0 μ f M ρ X (Function.update I0' i I') i →
      costN μ f M (N * a) ρ X I0' i ≤ costN μ f M (N * a) ρ X (Function.update I0' i I') i
        + M * w (exp (-2 * (N * a - M) ^ 2 / ((N - 1) * M ^ 2)))) ∧
    (∀ {M a : ℝ}, 0 < M → 0 < a → ∀ {w : ℝ → ℝ}, ContinuousAt w 0 → w 0 = 0 →
      Tendsto (fun N : ℕ => M * w (exp (-2 * ((N : ℝ) * a - M) ^ 2 / (((N : ℝ) - 1) * M ^ 2))))
        atTop (𝓝 0)) ∧
    -- (b) comonotone losses X_j = X, capital N a
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
      {M : ℝ} {f : ℝ → ℝ} {ρ a : ℝ}, Measurable X → (∀ ω, X ω ∈ Icc 0 M) → 0 < M → IsDist f →
      0 ≤ ρ → 0 < a →
      -- the mean-field recovery is nonincreasing
      (∀ I, Adm M I → AntitoneOn (phiMF μ ρ a X I) (Icc 0 M)) ∧
      -- the N-player cost is uniformly within epsN of the mean-field cost
      (∀ N : ℕ, 2 ≤ N → 2 * M ≤ N * a → ∀ (i : Fin N) (I I' : ℝ → ℝ), Adm M I → Adm M I' →
        |costN μ f M (N * a) ρ (fun _ => X) (Function.update (fun _ => I) i I') i
          - costMF μ f M ρ a X I I'| ≤ epsN M ρ a N) ∧
      -- a mean-field equilibrium exists
      (∃ I, IsMFE μ f M ρ a X I) ∧
      -- every mean-field equilibrium is an O(1/N)-equilibrium and lies below I_0
      (∀ I, IsMFE μ f M ρ a X I →
        (∀ N : ℕ, 2 ≤ N → 2 * M ≤ N * a → ∀ (i : Fin N) (I' : ℝ → ℝ), Adm M I' →
          costN μ f M (N * a) ρ (fun _ => X) (fun _ => I) i
            ≤ costN μ f M (N * a) ρ (fun _ => X) (Function.update (fun _ => I) i I') i
              + 2 * epsN M ρ a N) ∧
        (∀ x y, 0 ≤ x → x ≤ y → y ≤ M → I y - I x ≤ I0 μ f M ρ X y - I0 μ f M ρ X x) ∧
        (∀ x ∈ Icc 0 M, I x ≤ I0 μ f M ρ X x) ∧
        (∀ᵐ t, t ∈ Ioc 0 M → 0 < m0 μ f ρ X t → deriv (nrm M I) t = 0)) ∧
      -- I_0 is admissible and is the no-default optimum
      (Adm M (I0 μ f M ρ X) ∧
        ∀ J, Adm M J → cost0X μ f M ρ X (I0 μ f M ρ X) ≤ cost0X μ f M ρ X J) ∧
      -- epsN = O(1/N)
      (∀ N : ℕ, 2 ≤ N → 2 * epsN M ρ a N ≤ (16 * M ^ 2 * (a + (1 + ρ) * M) / a ^ 2) / N) ∧
      Tendsto (fun N : ℕ => 2 * epsN M ρ a N) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω _ μ _ N X hX hind M hM hXM I hI hIx ρ a hρ ha f w hf hw hmod i
    exact B56a μ X hX hind hM hXM I hI hIx hρ ha hf hw hmod i
  · intro Ω _ μ _ N X hX hind M hM hXM I0' i I' hI0 hI0x hI' hI'x ρ a hρ ha f w hf hw hmod hopt
    exact B56a_eps_equilibrium μ X hX hind hM hXM I0' i I' hI0 hI0x hI' hI'x hρ ha hf hw hmod hopt
  · intro M a hM ha w hw hw0
    exact B56a_epsilon_tendsto_zero hM ha hw hw0
  intro Ω _ μ _ X M f ρ a hX hXM hM hf hρ ha
  refine ⟨fun I hI => phiMF_antiOn μ hM hρ ha hXM hI,
    fun N hN hNa i I I' hI hI' => costN_approx μ hf hM hρ ha hX hXM hN hNa i hI hI', ?_,
    fun I hI => ⟨fun N hN hNa i I' hI' => MFE_eps_equilibrium μ hf hM hρ ha hX hXM hI hN hNa i hI',
      MFE_below_I0 μ hf hM hρ ha hX hXM hI⟩,
    ⟨(I0_nadm μ hf hM.le ρ X).adm, fun J hJ => I0_optimal μ hf hM hρ hX hXM hJ⟩,
    fun N hN => two_epsN_le hM.le hρ ha hN, epsN_tendsto hM.le hρ ha⟩
  obtain ⟨I, _, hI⟩ := exists_MFE μ hf hM hρ ha hX hXM
  exact ⟨I, hI⟩

end InsB56

#print axioms InsB56.ins_prop_B56_full
