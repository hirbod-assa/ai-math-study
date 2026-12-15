/-
eq:ups:O1 (Theorem "convexity and λ-optimality for constant wealth, γ ≥ 1/3"),
APPROACH/claims/eq.tex l.257; proof APPROACH/proofs/eq.tex, eqP:ups.  opus/jn worker, 12 Dec 2026.
Main theorem: `EqUpsO1Full.eq_ups_O1_full`.

Claim: ER, X ≡ x ∈ (0, x0], the utility of H-RDU, a common continuous cavex w with γ(w) ≥ 1/3
(n ≥ 2 arbitrary).  Then K(x) = a x conv ŵ(Δ_n) - ℝ^n_+ with a = u(x0)/x0.  Hence K(x) is convex
and every Pareto optimal allocation is λ-optimal for some λ ∈ Δ_n.  For n = 3 the hypothesis on w is
exactly H-RDU: under H-RDU with three agents and constant X ≤ x0, K(X) is convex and every Pareto
optimum is λ-optimal.

Lean (objects of opus/red, copied unchanged):
* ER = `EqUpsRedOpus.ER μ` (uniform U on [0,1]); for constant X equivalent to atomless
  (`JnBridge.ER_iff_atomless`);
* utility of H-RDU: `HRDUu u x0` (u concave, nondecreasing on [0,∞), u(0) = 0 < u(x0), affine on
  [0,x0]); RDU utility `Urdu μ w u Y = ρ_w(u(Y))`; `Kr μ w u x` = UPS(x) - ℝ^n_+ for these agents;
  `IsPOr`, `IsLamOptr` = Pareto optimal / λ-optimal allocations of x;
* `IsWeight w`, `IsCavex w`; γ(w) ≥ 1/3 as `IsConcEnv w wb`, `IsGreatest (gammaSet w wb) γ`, `1/3 ≤ γ`;
* H-RDU weighting part for n agents: `HRDUw w n` (opus/red).
Proof: J_n is PROVED here (EqUpsJnFull / JnCore.Jn_third: stacking + transfer, from atomlessness,
which follows from ER), then `EqUpsRedOpus.part1` (opus/red, lead-checked: J_n ⇒ the set identity
via `hull_attain` + `ups_sub_of_Jn`, convexity, and the supporting-hyperplane argument `support`).
J_n is not a hypothesis.
-/
import eq_ups_Jn_full

open MeasureTheory Set EqBase EqUpsRedOpus

namespace EqUpsO1Full

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- the concave envelope is unique on `[0,1]` -/
lemma env_unique {w wb wb' : ℝ → ℝ} (h : IsConcEnv w wb) (h' : IsConcEnv w wb') {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : wb s = wb' s :=
  le_antisymm (h.2.2 wb' h'.1 h'.2.1 s hs) (h'.2.2 wb h.1 h.2.1 s hs)

/-- for a continuous cavex weighting function with envelope `w̄` and `γ = max gammaSet`,
`γ(w) ≥ 1/3` is exactly the weighting part of H-RDU for three agents -/
theorem gamma_third_iff_HRDU3 {w wb : ℝ → ℝ} {γ : ℝ} (hw : IsWeight w) (hcav : IsCavex w)
    (hwb : IsConcEnv w wb) (hγ : IsGreatest (gammaSet w wb) γ) :
    1 / 3 ≤ γ ↔ HRDUw w 3 := by
  have hiff := JnCore.gamma_ge_iff hγ (1/3) ⟨by norm_num, by norm_num⟩
  constructor
  · intro h
    refine ⟨hw, hcav, wb, hwb, fun s hs => hiff.1 h s ⟨hs.1, ?_⟩⟩
    have := hs.2; norm_num at this ⊢; linarith
  · rintro ⟨-, -, wb', hwb', h3⟩
    refine hiff.2 fun s hs => ?_
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
    rw [h3 s ⟨hs.1, by have := hs.2; norm_num at this ⊢; linarith⟩, env_unique hwb' hwb hs']

/-- the conclusion of eq:ups:O1 for `n` agents -/
def O1concl (μ : Measure Ω) (n : ℕ) (w u : ℝ → ℝ) (x0 x : ℝ) : Prop :=
  Kr (n := n) μ w u x = {v | ∃ c ∈ convexHull ℝ ((what w) '' Dn n), v ≤ (u x0 / x0 * x) • c} ∧
    Convex ℝ (Kr (n := n) μ w u x) ∧
    ∀ Y : Fin n → Ω → ℝ, IsPOr μ w u x Y → ∃ lam ∈ Dn n, IsLamOptr μ w u x lam Y

theorem O1_third (hER : ER μ) {n : ℕ} (hn : 2 ≤ n) {w wb : ℝ → ℝ} (hw : IsWeight w)
    (hcav : IsCavex w) (hwb : IsConcEnv w wb) (h3 : ∀ s ∈ Icc (0:ℝ) (1/3), w s = wb s)
    {u : ℝ → ℝ} {x0 x : ℝ} (hu : HRDUu u x0) (hx : 0 < x) (hxx : x ≤ x0) :
    O1concl μ n w u x0 x :=
  part1 hER hn hw hcav hu hx hxx
    (JnCore.Jn_third (JnBridge.atomless_of_ER hER) hn hw hcav.1 hwb h3).1

/-- **eq:ups:O1, full statement.** -/
theorem eq_ups_O1_full (hER : ER μ) :
    -- any n ≥ 2, continuous cavex w with γ(w) ≥ 1/3, H-RDU utility, x ∈ (0, x0]
    (∀ (n : ℕ), 2 ≤ n → ∀ (w wb : ℝ → ℝ) (γ : ℝ), IsWeight w → IsCavex w → IsConcEnv w wb →
      IsGreatest (gammaSet w wb) γ → 1 / 3 ≤ γ →
      ∀ (u : ℝ → ℝ) (x0 x : ℝ), HRDUu u x0 → 0 < x → x ≤ x0 →
        Kr (n := n) μ w u x =
            {v | ∃ c ∈ convexHull ℝ ((what w) '' Dn n), v ≤ (u x0 / x0 * x) • c} ∧
          Convex ℝ (Kr (n := n) μ w u x) ∧
          ∀ Y : Fin n → Ω → ℝ, IsPOr μ w u x Y → ∃ lam ∈ Dn n, IsLamOptr μ w u x lam Y) ∧
    -- for n = 3 the hypothesis on w is exactly H-RDU
    (∀ (w wb : ℝ → ℝ) (γ : ℝ), IsWeight w → IsCavex w → IsConcEnv w wb →
      IsGreatest (gammaSet w wb) γ → (1 / 3 ≤ γ ↔ HRDUw w 3)) ∧
    -- under H-RDU with three agents and constant X = x ≤ x0
    (∀ w : ℝ → ℝ, HRDUw w 3 → ∀ (u : ℝ → ℝ) (x0 x : ℝ), HRDUu u x0 → 0 < x → x ≤ x0 →
      Kr (n := 3) μ w u x =
          {v | ∃ c ∈ convexHull ℝ ((what w) '' Dn 3), v ≤ (u x0 / x0 * x) • c} ∧
        Convex ℝ (Kr (n := 3) μ w u x) ∧
        ∀ Y : Fin 3 → Ω → ℝ, IsPOr μ w u x Y → ∃ lam ∈ Dn 3, IsLamOptr μ w u x lam Y) := by
  refine ⟨fun n hn w wb γ hw hcav hwb hγ hγ3 u x0 x hu hx hxx => ?_,
    fun w wb γ hw hcav hwb hγ => gamma_third_iff_HRDU3 hw hcav hwb hγ,
    fun w hH u x0 x hu hx hxx => ?_⟩
  · exact O1_third hER hn hw hcav hwb
      ((JnCore.gamma_ge_iff hγ (1/3) ⟨by norm_num, by norm_num⟩).1 hγ3) hu hx hxx
  · obtain ⟨hw, hcav, wb, hwb, h3'⟩ := hH
    exact O1_third hER (by norm_num) hw hcav hwb (fun s hs =>
      h3' s ⟨hs.1, by have := hs.2; norm_num at this ⊢; linarith⟩) hu hx hxx

end EqUpsO1Full

#print axioms EqUpsO1Full.eq_ups_O1_full
