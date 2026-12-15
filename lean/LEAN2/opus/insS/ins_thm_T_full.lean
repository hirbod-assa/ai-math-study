/-
ins:thm:T, both parts, with part (i) now unconditional.
(i)  `InsSF.T_i_full` (ins_S_kkt.lean): existence/uniqueness of the optimum and the
     deductible/threefold form for every budget 0 < Δ < E X, no KKT hypothesis.
(ii) `InsB.T_ii` (case c > 0, hypothesis: A_T < α m on (c,a), which is the defining property of c)
     and `InsB.T_ii_zero` (case c = 0, c = sInf Cset), both from haiku/insT0 (copied unchanged;
     ins_thm_T0.lean here is a verbatim copy, built into lib/).
-/
import ins_S_kkt
import ins_thm_T0

open MeasureTheory Set intervalIntegral Filter Topology

namespace InsSF
open InsB InsS

variable {S : Setup}

theorem ins_thm_T_full (R : Std S) {α : ℝ} (hα : 0 < α)
    (hu' : ∀ y, S.u' y = α * Real.exp (-α * y))
    (hTppc : ContinuousOn R.Tpp (Ioo 0 1))
    (hmc : ContinuousOn S.m (Ioc 0 R.a))
    (hm : ∀ z ∈ Ioc (0:ℝ) R.a, 0 < S.m z)
    (hmono : AntitoneOn (fun z => (-R.Tpp z / S.Tp z) / S.m z) (Ioc 0 R.a)) :
    -- (i)
    (α ≤ (-R.Tpp R.a / S.Tp R.a) / S.m R.a →
      ∀ Δ, 0 < Δ → Δ < ∫ z in (0:ℝ)..1, Q S z →
      ∃ K : KKT S, K.Δ = Δ ∧
      (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S K.G) ∧
      (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S K.G ≤ Uf S H →
        ∀ z ∈ Icc (0:ℝ) 1, H z = K.G z) ∧
      ∃ s0 z1 : ℝ, ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 →
        deriv K.G z = if s0 < z ∧ z < z1 then S.m z else 0) ∧
    -- (ii), c > 0
    (∀ c, 0 < c → c < R.a → (∀ z ∈ Ioo c R.a, -(R.Tpp z) / S.Tp z < α * S.m z) →
      let L : ℝ → ℝ := fun z => Real.log (S.Tp z)
      StrictAntiOn (budget α R.a L) (Icc c R.a) ∧ ContinuousOn (budget α R.a L) (Icc c R.a) ∧
      budget α R.a L R.a = 0 ∧
      ∀ Δ ∈ Ioc 0 (budget α R.a L c),
        (∃! s0, s0 ∈ Ico c R.a ∧ budget α R.a L s0 = Δ) ∧
        ∀ s0 ∈ Ico c R.a, budget α R.a L s0 = Δ →
          ∃ F : Fam S, F.s0 = s0 ∧ F.a = R.a ∧
            (∀ z ∈ Icc s0 R.a, F.Gh z = (1/α) * (Real.log (S.Tp s0) - Real.log (S.Tp z))) ∧
            (∫ z in (0:ℝ)..1, F.Gs z) = Δ ∧
            (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S F.Gs) ∧
            (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S F.Gs ≤ Uf S H →
              ∀ z ∈ Icc (0:ℝ) 1, H z = F.Gs z) ∧
            ¬ ∃ z1 z2 : ℝ, ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 →
              deriv F.Gs z = if z1 < z ∧ z < z2 then S.m z else 0) ∧
    -- (ii), c = 0
    ((-(R.Tpp R.a) / S.Tp R.a) / S.m R.a < α → sInf (Cset S α R.a R.Tpp) = 0 →
      ∃ T0 : ℝ, 0 < T0 ∧ Tendsto S.Tp (𝓝[>] 0) (𝓝 T0) ∧
        Tendsto (budget α R.a (fun z => Real.log (S.Tp z))) (𝓝[>] 0)
          (𝓝 ((∫ z in (0:ℝ)..R.a, (1/α) * Real.log (T0 / S.Tp z))
            + (1-R.a) * ((1/α) * Real.log (T0 / S.Tp R.a)))) ∧
        ∀ Δ ∈ Ioc (0:ℝ) ((∫ z in (0:ℝ)..R.a, (1/α) * Real.log (T0 / S.Tp z))
            + (1-R.a) * ((1/α) * Real.log (T0 / S.Tp R.a))),
          ∃ s0 ∈ Ico (0:ℝ) R.a, budget α R.a (fun z => Real.log (Te S T0 z)) s0 = Δ ∧
          ∃ Gs : ℝ → ℝ, Adm S Gs ∧
            (∀ z ∈ Icc s0 R.a, Gs z = (1/α) * (Real.log (Te S T0 s0) - Real.log (Te S T0 z))) ∧
            (∫ z in (0:ℝ)..1, Gs z = Δ) ∧
            (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S Gs) ∧
            (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S Gs ≤ Uf S H →
              ∀ z ∈ Icc (0:ℝ) 1, H z = Gs z) ∧
            ¬ ∃ z1 z2 : ℝ, ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 →
              deriv Gs z = if z1 < z ∧ z < z2 then S.m z else 0) := by
  refine ⟨fun hαa Δ hΔ0 hΔ1 => T_i_full R hα hu' hm hmono hαa hΔ0 hΔ1,
    fun c hc0 hca hcH => T_ii S hα hu' R.Tpp R.hTpp hTppc hc0 hca R.hab R.ha hcH,
    fun hαa hc0 => T_ii_zero S hα hu' R.Tpp R.hTpp hTppc R.ha0 R.hab R.ha hmc
      (hm R.a ⟨R.ha0, le_rfl⟩) hαa hc0⟩

end InsSF

#print axioms InsSF.ins_thm_T_full
