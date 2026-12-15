/-
ins:thm:T, part (ii), assembled (case c > 0).

(a) Claim (ins:thm:T (ii)).  u(x) = 1 - e^{-αx}, standing assumptions, α > α_a; c = inf{z : αm > A_T on
(z,a)} < a.  For every Δ ∈ (0, Δ(c)], with Δ(s0) = α⁻¹[∫_{s0}^a ln(T'(s0)/T'(z)) dz + (1-a) ln(T'(s0)/T'(a))]
(continuous, strictly decreasing, Δ(a-) = 0), the unique optimum is the contract of Proposition B with
G* = α⁻¹ ln(T'(s0)/T'(z)) on [s0,a], so "deductible or threefold" fails.

(b) Lean objects: `Setup`, `Fam`, `Adm`, `Uf`, `budget`, `T_ii_core`, `budget_bijection`, `propB_shape`
from ins_thm_T.lean (module, namespace InsB; see its docstring).  `budget α a L s` with L = log ∘ T' is
Δ(s) (lemma `budget_eq`).  `A_T = -T''/T'` is written `-(Tpp z)/S.Tp z`.  The property defining c is
used in the form it has for the infimum: A_T < α m on (c,a) (true for c = inf{...} because the set of
such z is an up-set).  The problem is (eqP) as in Proposition B: maximise Uf over admissible H with
∫H ≥ Δ.

(c) Differences: only c > 0 (the c = 0 limit, where s0 could be 0, is NOT covered); α > α_a and the
monotonicity of A_T/m are not used (they only serve to make c < a and are replaced by the hypothesis
c < a with the property on (c,a)); the translation Δ ↔ premium (reduction of the contract problem to
(eqP)) is not formalised, as in Proposition B; "not a deductible or threefold contract" is the
G-form statement of `propB_shape`.  Wealth positivity of the arc, a hypothesis of `T_ii_core`, is
DERIVED here from (H) and M < w (FTC for log T').  Part (i) of the theorem is not covered.
-/
import ins_thm_T

open Set MeasureTheory
namespace InsB

variable (S : Setup)

/-- The arc stays below `M < w`: `α⁻¹ (ln T'(s0) - ln T'(z)) ≤ ∫_{s0}^z m ≤ M`. -/
lemma arc_le_M {α : ℝ} (hα : 0 < α) (Tpp : ℝ → ℝ)
    (hTpp : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt S.Tp (Tpp z) z) (hTppc : ContinuousOn Tpp (Ioo 0 1))
    {s0 z : ℝ} (hs0 : 0 < s0) (hz : s0 ≤ z) (hz1 : z < 1)
    (hH : ∀ t ∈ Ioo s0 z, -(Tpp t) / S.Tp t ≤ α * S.m t) :
    (1/α) * (Real.log (S.Tp s0) - Real.log (S.Tp z)) ≤ S.M := by
  have hI : Icc s0 z ⊆ Ioo (0:ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos : ∀ t ∈ Icc s0 z, 0 < S.Tp t := fun t ht => S.Tp_pos t (hI ht)
  have hder : ∀ t ∈ uIcc s0 z, HasDerivAt (fun x => Real.log (S.Tp x)) (Tpp t / S.Tp t) t := by
    intro t ht
    rw [uIcc_of_le hz] at ht
    exact (hTpp t (hI ht)).log (hpos t ht).ne'
  have hc : ContinuousOn (fun t => Tpp t / S.Tp t) (Icc s0 z) :=
    (hTppc.mono hI).div (S.Tp_cont.mono hI) (fun t ht => (hpos t ht).ne')
  have hint : IntervalIntegrable (fun t => Tpp t / S.Tp t) volume s0 z :=
    hc.intervalIntegrable_of_Icc hz
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  -- ln T'(s0) - ln T'(z) = ∫ (-T''/T')
  have e : Real.log (S.Tp s0) - Real.log (S.Tp z) = ∫ t in s0..z, -(Tpp t) / S.Tp t := by
    have : ∫ t in s0..z, -(Tpp t) / S.Tp t = -∫ t in s0..z, Tpp t / S.Tp t := by
      rw [← intervalIntegral.integral_neg]; congr 1; funext t; ring
    rw [this, ftc]; ring
  have mi : IntervalIntegrable S.m volume s0 z :=
    S.m_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le hz]; exact Icc_subset_Icc hs0.le hz1.le)
  have step1 : (∫ t in s0..z, -(Tpp t) / S.Tp t) ≤ ∫ t in s0..z, α * S.m t :=
    intervalIntegral.integral_mono_on_of_le_Ioo hz
      (by have := hint.neg; simp only [Pi.neg_def, ← neg_div] at this; exact this)
      (mi.const_mul α) hH
  have step2 : (∫ t in s0..z, S.m t) ≤ ∫ t in (0:ℝ)..1, S.m t := by
    apply intervalIntegral.integral_mono_interval hs0.le hz hz1.le _ S.m_int
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun x hx => S.m_nonneg x hx)
  rw [intervalIntegral.integral_const_mul] at step1
  rw [e, ← S.M_eq]
  rw [one_div, inv_mul_le_iff₀ hα]
  nlinarith

/-- **ins:thm:T (ii)**, case `c > 0`.  For every budget `Δ ∈ (0, Δ(c)]` there is exactly one `s0 ∈ [c,a)`
with `Δ(s0) = Δ`; the Proposition-B contract with that `s0` has the arc `α⁻¹ ln(T'(s0)/T'(z))`,
budget `Δ`, is the unique optimum of (eqP) with budget `Δ`, and is not of the deductible/threefold
form `G' = m·1_{(z1,z2)}`. -/
theorem T_ii {α : ℝ} (hα : 0 < α) (hu' : ∀ y, S.u' y = α * Real.exp (-α * y))
    (Tpp : ℝ → ℝ) (hTpp : ∀ z ∈ Ioo (0:ℝ) 1, HasDerivAt S.Tp (Tpp z) z)
    (hTppc : ContinuousOn Tpp (Ioo 0 1))
    {a c : ℝ} (hc0 : 0 < c) (hca : c < a) (hab : a < S.b) (ha : S.Tp a * (1 - a) = 1 - S.T a)
    (hcH : ∀ z ∈ Ioo c a, -(Tpp z) / S.Tp z < α * S.m z) :
    let L : ℝ → ℝ := fun z => Real.log (S.Tp z)
    StrictAntiOn (budget α a L) (Icc c a) ∧ ContinuousOn (budget α a L) (Icc c a) ∧
    budget α a L a = 0 ∧
    ∀ Δ ∈ Ioc 0 (budget α a L c),
      (∃! s0, s0 ∈ Ico c a ∧ budget α a L s0 = Δ) ∧
      ∀ s0 ∈ Ico c a, budget α a L s0 = Δ →
        ∃ F : Fam S, F.s0 = s0 ∧ F.a = a ∧
          (∀ z ∈ Icc s0 a, F.Gh z = (1/α) * (Real.log (S.Tp s0) - Real.log (S.Tp z))) ∧
          (∫ z in (0:ℝ)..1, F.Gs z) = Δ ∧
          (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S F.Gs) ∧
          (∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S F.Gs ≤ Uf S H →
            ∀ z ∈ Icc (0:ℝ) 1, H z = F.Gs z) ∧
          ¬ ∃ z1 z2 : ℝ, ∀ᵐ z, z ∈ Ioc (0:ℝ) 1 →
            deriv F.Gs z = if z1 < z ∧ z < z2 then S.m z else 0 := by
  intro L
  have ha1 : a < 1 := hab.trans S.hb1
  have hIca : Icc c a ⊆ Ioo (0:ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hLc : ContinuousOn L (Icc c a) := by
    refine ContinuousOn.log (S.Tp_cont.mono hIca) (fun t ht => (S.Tp_pos t (hIca ht)).ne')
  have hLa : StrictAntiOn L (Icc c a) := by
    intro x hx y hy hxy
    have hxb : x ∈ Ioo (0:ℝ) S.b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hyb : y ∈ Ioo (0:ℝ) S.b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact Real.log_lt_log (S.Tp_pos y (hIca hy)) (S.Tp_anti hxb hyb hxy)
  have hbij := budget_bijection hα hca ha1 hLc hLa
  refine ⟨budget_strictAnti hα ha1 hLc hLa, budget_continuous hca.le hLc, budget_end α a L,
    fun Δ hΔ => ⟨?_, ?_⟩⟩
  · obtain ⟨s, hs, hse⟩ := hbij.2.2 hΔ
    exact ⟨s, ⟨hs, hse⟩, fun t ht => hbij.2.1 ht.1 hs (ht.2.trans hse.symm)⟩
  intro s0 hs0 hb
  have hs0p : 0 < s0 := lt_of_lt_of_le hc0 hs0.1
  have hH : ∀ z ∈ Ioo s0 a, -(Tpp z) / S.Tp z ≤ α * S.m z := fun z hz =>
    (hcH z ⟨lt_of_le_of_lt hs0.1 hz.1, hz.2⟩).le
  have hdom : ∀ z ∈ Icc s0 a, 0 < S.w - (1/α) * (Real.log (S.Tp s0) - Real.log (S.Tp z)) := by
    intro z hz
    have := arc_le_M S hα Tpp hTpp hTppc hs0p hz.1 (lt_of_le_of_lt hz.2 ha1)
      (fun t ht => hH t ⟨ht.1, lt_of_lt_of_le ht.2 hz.2⟩)
    linarith [S.wM]
  obtain ⟨F, hFs, hFa, hGh, hint, hopt, huniq⟩ :=
    T_ii_core S hα hu' Tpp hTpp hTppc hs0p hs0.2 hab ha hdom hH
  have hiL : IntervalIntegrable L volume s0 a :=
    (hLc.mono (Icc_subset_Icc hs0.1 le_rfl)).intervalIntegrable_of_Icc hs0.2.le
  have hbud : (∫ z in (0:ℝ)..1, F.Gs z) = Δ := by
    rw [hint, ← hb, budget_eq hiL]
  refine ⟨F, hFs, hFa, hGh, hbud, fun H hH' hI => hopt H hH' (hbud ▸ hI),
    fun H hH' hI hU => huniq H hH' (hbud ▸ hI) hU, ?_⟩
  -- strict (H) on (s0,a): the arc's slope A_T/α is < m there
  apply propB_shape F
  have hsub : Ioo s0 a ⊆ {z : ℝ | z ∈ Ioo F.s0 F.a ∧ deriv F.Gh z < S.m z} := by
    intro z hz
    refine ⟨by rw [hFs, hFa]; exact hz, ?_⟩
    have hzI : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hp := S.Tp_pos z hzI
    have hev : F.Gh =ᶠ[nhds z] fun x => (1/α) * (Real.log (S.Tp s0) - Real.log (S.Tp x)) :=
      Filter.eventually_of_mem (Icc_mem_nhds hz.1 hz.2) (fun x hx => hGh x hx)
    have hd : HasDerivAt (fun x => (1/α) * (Real.log (S.Tp s0) - Real.log (S.Tp x)))
        ((1/α) * (0 - Tpp z / S.Tp z)) z :=
      ((hasDerivAt_const z _).sub ((hTpp z hzI).log hp.ne')).const_mul (1/α)
    rw [hev.deriv_eq, hd.deriv]
    have h := hcH z ⟨lt_of_le_of_lt hs0.1 hz.1, hz.2⟩
    have : (1/α) * (0 - Tpp z / S.Tp z) = (-(Tpp z) / S.Tp z) / α := by field_simp; ring
    rw [this, div_lt_iff₀ hα]; linarith
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (by linarith [hs0.2])

end InsB

#print axioms InsB.arc_le_M
#print axioms InsB.T_ii
