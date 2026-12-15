/-
eq:ups:C1, side remarks (opus/C1 follow-up), bundled; together with the accepted
`eq_ups_C1_full` in `eq_ups_C1_complete`.

(A) "By Proposition eq:ups:slice the same holds for every n ≥ 2" (for (i), (iii), and also (ii)):
    `slice` (identical agents; φ a.e.-invariant, φ(0) = 0, φ(V) = 0 ⇒ V = 0 a.e.), with
    `rho_eq_zero_ae` (w > 0 on (0,1] suffices; true for w_C, w2, w3, wg10, wg20) gives, for every
    n = m + 2, the two points extended by zeros in UPS_n and the midpoint / open segment not, so UPS_n
    is not convex. "After scaling this is the H-RDU case X ≤ x0" for (iii): RDU agents with
    u(y) = min(y,2) (x0 = 2 ≥ X, a = u(x0)/x0 = 1) have the same UPS as the distortion agents, and
    w3 = w̄3 on [0,1/n] for every n ≥ 2; (i): w_C = w̄_C on [0,1/n] for every n ≥ 2.
(B) w_g interpolants at k/10 and k/20 (node values w_g(k/N) rounded to 10^-6, certified against
    Real.rpow): cavex (p0 = 1/2), γ = 1/10 resp. 3/20, H-RDU iff n ≥ 10 resp. n ≥ 7; with X ∈ {1,2},
    P(X=2) = 4/5 and v1 = (1/2,1,0), v2 = (1,1/4,0) resp. (1,3/16,0): F(v1), F(v2) ∈ UPS (ER), the
    open segment misses UPS, the closed segment lies in K (lower side, ER), and the dent persists
    for every n ≥ 2.
-/
import eq_ups_C1_full
import WgNodes
import DentWg

open MeasureTheory Set EqBase ProbabilityTheory

namespace EqUpsC1

universe u

theorem eq_ups_C1_remarks :
    -- (A) the slice proposition for identical agents
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ) (φ : (Ω → ℝ) → ℝ) (X : Ω → ℝ),
      (∀ V V' : Ω → ℝ, V =ᵐ[μ] V' → φ V = φ V') → φ (fun _ => 0) = 0 →
      (∀ V : Ω → ℝ, Measurable V → (∀ ω, 0 ≤ V ω) → (∀ ω, V ω ≤ X ω) → φ V = 0 → V =ᵐ[μ] 0) →
      {u ∈ gUPS (m + 2) φ X | ∀ i : Fin (m + 2), 2 ≤ i.val → u i = 0} = ext2 m '' gUPS 2 φ X) ∧
    -- (A) (i), (ii), (iii) for every n = m + 2 ≥ 2, and the H-RDU form of (i), (iii)
    (∀ n : ℕ, 2 ≤ n → (∀ s ∈ Icc (0:ℝ) (1 / n), wC s = wbC s) ∧ (∀ s ∈ Icc (0:ℝ) (1 / n), w3 s = wb3 s)) ∧
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ),
      (∀ E : Set Ω, MeasurableSet E → μ.real E = 1/5 →
        ext2 m ![36/125, 93/125] ∈ upsUn μ (m + 2) wC ∧ ext2 m ![1, 0] ∈ upsUn μ (m + 2) wC ∧
        (1/2 : ℝ) • ext2 m ![36/125, 93/125] + (1 - 1/2 : ℝ) • ext2 m ![1, 0] ∉ upsUn μ (m + 2) wC ∧
        ¬ Convex ℝ (upsUn μ (m + 2) wC)) ∧
      (ext2 m ![1, 0] ∈ upsUn μ (m + 2) w2 ∧ ext2 m ![0, 1] ∈ upsUn μ (m + 2) w2 ∧
        (1/2 : ℝ) • ext2 m ![1, 0] + (1 - 1/2 : ℝ) • ext2 m ![0, 1] ∉ upsUn μ (m + 2) w2 ∧
        ¬ Convex ℝ (upsUn μ (m + 2) w2)) ∧
      (∀ X : Ω → ℝ, Measurable X → (∀ ω, X ω = 1 ∨ X ω = 2) → μ.real {ω | X ω = 2} = 4/5 →
        ∀ E : Set Ω, MeasurableSet E → E ⊆ {ω | X ω = 1} → μ.real E = 1/10 →
        (ext2 m P1 ∈ UPS (n := m + 2) μ w3 X ∧ ext2 m P2 ∈ UPS (n := m + 2) μ w3 X ∧
          (∀ θ : ℝ, 0 < θ → θ < 1 →
            θ • ext2 m P1 + (1 - θ) • ext2 m P2 ∉ UPS (n := m + 2) μ w3 X) ∧
          ¬ Convex ℝ (UPS (n := m + 2) μ w3 X)) ∧
        ¬ Convex ℝ (gUPS (m + 2) (fun V => rho μ w3 (fun ω => min (V ω) 2)) X))) ∧
    -- (B) the w_g interpolants: nodes, shape, H-RDU range
    (∀ k : ℕ, k ≤ 10 → |wg10 ((k:ℝ) / 10) - wgf ((k:ℝ) / 10)| < 1/2000000) ∧
    (∀ k : ℕ, k ≤ 20 → |wg20 ((k:ℝ) / 20) - wgf ((k:ℝ) / 20)| < 1/2000000) ∧
    (IsWeight wg10 ∧ IsCavex wg10 ∧ IsConcEnv wg10 wg10b ∧ IsGreatest (gammaSet wg10 wg10b) (1/10)) ∧
    (IsWeight wg20 ∧ IsCavex wg20 ∧ IsConcEnv wg20 wg20b ∧ IsGreatest (gammaSet wg20 wg20b) (3/20)) ∧
    (∀ n : ℕ, 1 ≤ n → ((∀ s ∈ Icc (0:ℝ) (1 / n), wg10 s = wg10b s) ↔ 10 ≤ n)) ∧
    (∀ n : ℕ, 1 ≤ n → ((∀ s ∈ Icc (0:ℝ) (1 / n), wg20 s = wg20b s) ↔ 7 ≤ n)) ∧
    -- (B) the dents
    (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X U : Ω → ℝ),
      Measurable X → (∀ ω, X ω = 1 ∨ X ω = 2) → μ.real {ω | X ω = 2} = 4/5 →
      Measurable U → (∀ t ∈ Icc (0:ℝ) 1, μ.real {ω | U ω ≤ t} = t) → IndepFun U X μ →
      (Q1 wg10 ∈ UPS (n := 2) μ wg10 X ∧ Q2 wg10 (1/5) ∈ UPS (n := 2) μ wg10 X ∧
        (∀ θ : ℝ, 0 < θ → θ < 1 → θ • Q1 wg10 + (1 - θ) • Q2 wg10 (1/5) ∉ UPS (n := 2) μ wg10 X) ∧
        (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → θ • Q1 wg10 + (1 - θ) • Q2 wg10 (1/5) ∈ Kset (n := 2) μ wg10 X) ∧
        ∀ m : ℕ, ¬ Convex ℝ (UPS (n := m + 2) μ wg10 X)) ∧
      (Q1 wg20 ∈ UPS (n := 2) μ wg20 X ∧ Q2 wg20 (3/20) ∈ UPS (n := 2) μ wg20 X ∧
        (∀ θ : ℝ, 0 < θ → θ < 1 → θ • Q1 wg20 + (1 - θ) • Q2 wg20 (3/20) ∉ UPS (n := 2) μ wg20 X) ∧
        (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → θ • Q1 wg20 + (1 - θ) • Q2 wg20 (3/20) ∈ Kset (n := 2) μ wg20 X) ∧
        ∀ m : ℕ, ¬ Convex ℝ (UPS (n := m + 2) μ wg20 X))) := by
  refine ⟨fun Ω _ μ m φ X h1 h2 h3 => slice φ X h1 h2 h3, fun n hn => ⟨wC_hrdu n hn, w3_hrdu n hn⟩,
    fun Ω _ μ _ m => ⟨fun E hE hPE => C1_i_n m hE hPE, C1_ii_n m,
      fun X hX hX12 hP2 E hE hE1 hPE => ⟨C1_iii_n m hX hX12 hP2 hE hE1 hPE,
        (C1_iii_hrdu_n m hX hX12 hP2 hE hE1 hPE).2⟩⟩,
    wg10_nodes, wg20_nodes, ⟨wg10_weight, wg10_cavex, wg10_env, wg10_gamma⟩,
    ⟨wg20_weight, wg20_cavex, wg20_env, wg20_gamma⟩, wg10_hrdu, wg20_hrdu,
    fun Ω _ μ _ X U hX hX12 hP2 hU hunif hind => ⟨?_, ?_⟩⟩
  · obtain ⟨m1, m2⟩ := wg10_ends_mem hX hX12 hP2 hU hunif hind
    exact ⟨m1, m2, fun θ h0 h1 => wg10_seg_not_mem hX hX12 hP2 h0 h1,
      fun θ h0 h1 => wg10_seg_mem_K hX hX12 hP2 hU hunif hind h0 h1,
      fun m => (wg10_dent_n m hX hX12 hP2 hU hunif hind).2.2.2⟩
  · obtain ⟨m1, m2⟩ := wg20_ends_mem hX hX12 hP2 hU hunif hind
    exact ⟨m1, m2, fun θ h0 h1 => wg20_seg_not_mem hX hX12 hP2 h0 h1,
      fun θ h0 h1 => wg20_seg_mem_K hX hX12 hP2 hU hunif hind h0 h1,
      fun m => (wg20_dent_n m hX hX12 hP2 hU hunif hind).2.2.2⟩

/-- Example eq:ups:C1: the accepted parts (i)-(iii) and the side remarks. -/
theorem eq_ups_C1_complete : type_of% @eq_ups_C1_full.{u} ∧ type_of% @eq_ups_C1_remarks.{u} :=
  ⟨eq_ups_C1_full, eq_ups_C1_remarks⟩

end EqUpsC1

#print axioms EqUpsC1.eq_ups_C1_remarks
#print axioms EqUpsC1.eq_ups_C1_complete
