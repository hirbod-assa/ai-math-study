/-
eq:ups:C1 (iii), "the missing part is on the lower side": under ER (a uniform U independent of X)
the whole closed segment between P1 = (1213/1504,1213/1504) and P2 = (105/376,253/188) lies in
K(X) = UPS(X) - R^2_+ (EqBase `Kset`).

Allocations used: for 0 ≤ tc ≤ tb ≤ 1 and ta ∈ [0,1], agent 1 gets
  Z = 1{U ≤ ta}         on {X = 1},
  Z = 1{U ≤ tb} + 1{U ≤ tc} on {X = 2},
agent 2 gets X - Z (`path_mem`; this is the constant path (a,b,c) = (ta,tb,tc) of the proof).
Two of them dominate the segment: (ta,tb,tc) = (1/20,11/20,1/20) gives (907, 4097/2)/1504 and covers
θ ≤ 61/100; (9/20,11/20,11/20) gives (1697,1531)/1504 and covers θ ≥ 61/100.
-/
import C1iii
import Mathlib.Probability.Independence.Basic

open MeasureTheory Set EqBase ProbabilityTheory

namespace EqUpsC1

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X U : Ω → ℝ}

lemma ind_event (hunif : ∀ t ∈ Icc (0:ℝ) 1, μ.real {ω | U ω ≤ t} = t)
    (hind : IndepFun U X μ) (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    μ.real ({ω | U ω ≤ t} ∩ {ω | X ω = x}) = t * μ.real {ω | X ω = x} := by
  have hm := hind.measure_inter_preimage_eq_mul (Iic t) {x} measurableSet_Iic
    (measurableSet_singleton x)
  have e : μ.real ({ω | U ω ≤ t} ∩ {ω | X ω = x}) =
      μ.real {ω | U ω ≤ t} * μ.real {ω | X ω = x} := by
    unfold Measure.real
    rw [← ENNReal.toReal_mul]; exact congrArg ENNReal.toReal hm
  rw [e, hunif t ht]

/-- agent 1's share on the constant path `(ta, tb, tc)` -/
noncomputable def zP (X U : Ω → ℝ) (ta tb tc : ℝ) (ω : Ω) : ℝ :=
  if X ω = 1 then (if U ω ≤ ta then 1 else 0)
  else (if U ω ≤ tb then 1 else 0) + (if U ω ≤ tc then 1 else 0)

lemma union_real {S T : Set Ω} (hT : MeasurableSet T) (hX : Measurable X) :
    μ.real ((S ∩ {ω | X ω = 1}) ∪ (T ∩ {ω | X ω = 2})) =
      μ.real (S ∩ {ω | X ω = 1}) + μ.real (T ∩ {ω | X ω = 2}) :=
  measureReal_union (Set.disjoint_left.mpr (fun ω h1 h2 =>
    Set.disjoint_left.mp (dE12 (X := X)) h1.2 h2.2)) (hT.inter (mE2 hX))

theorem path_mem (hX : Measurable X) (hX12 : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP2 : μ.real {ω | X ω = 2} = 4/5) (hU : Measurable U)
    (hunif : ∀ t ∈ Icc (0:ℝ) 1, μ.real {ω | U ω ≤ t} = t) (hind : IndepFun U X μ)
    {ta tb tc : ℝ} (hta : ta ∈ Icc (0:ℝ) 1) (htb : tb ∈ Icc (0:ℝ) 1) (htc : tc ∈ Icc (0:ℝ) 1)
    (hcb : tc ≤ tb) :
    (![w3 (ta * (1/5) + tb * (4/5)) + w3 (tc * (4/5)),
      w3 ((1/5 - ta * (1/5)) + (4/5 - tc * (4/5))) + w3 (4/5 - tb * (4/5))] : Fin 2 → ℝ)
      ∈ UPS (n := 2) μ w3 X := by
  have hp1 := probE1 hX hX12 hP2
  have mU : ∀ t : ℝ, MeasurableSet {ω | U ω ≤ t} := fun t => measurableSet_le hU measurable_const
  have hZm : Measurable (zP X U ta tb tc) := by
    unfold zP
    exact Measurable.ite (mE1 hX) (Measurable.ite (mU ta) measurable_const measurable_const)
      ((Measurable.ite (mU tb) measurable_const measurable_const).add
        (Measurable.ite (mU tc) measurable_const measurable_const))
  -- case facts about zP
  have z1 : ∀ ω, X ω = 1 → zP X U ta tb tc ω = if U ω ≤ ta then 1 else 0 := fun ω h => by
    unfold zP; rw [if_pos h]
  have z2 : ∀ ω, X ω = 2 → zP X U ta tb tc ω =
      (if U ω ≤ tb then 1 else 0) + (if U ω ≤ tc then 1 else 0) := fun ω h => by
    unfold zP; rw [if_neg (by rw [h]; norm_num)]
  refine ⟨![zP X U ta tb tc, fun ω => X ω - zP X U ta tb tc ω],
    ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩, fun i => ?_⟩
  · fin_cases i
    · exact hZm
    · exact hX.sub hZm
  · fin_cases i
    · show 0 ≤ zP X U ta tb tc ω
      rcases hX12 ω with h | h
      · rw [z1 ω h]; split_ifs <;> norm_num
      · rw [z2 ω h]; split_ifs <;> norm_num
    · show 0 ≤ X ω - zP X U ta tb tc ω
      rcases hX12 ω with h | h
      · rw [z1 ω h, h]; split_ifs <;> norm_num
      · rw [z2 ω h, h]; split_ifs <;> norm_num
  · simp [Fin.sum_univ_two]
  · fin_cases i
    · show w3 (ta * (1/5) + tb * (4/5)) + w3 (tc * (4/5)) = rho μ w3 (zP X U ta tb tc)
      rw [rho_two_level (μ := μ) w3_weight
        (E1 := ({ω | U ω ≤ ta} ∩ {ω | X ω = 1}) ∪ ({ω | U ω ≤ tb} ∩ {ω | X ω = 2}))
        (E2 := {ω | U ω ≤ tc} ∩ {ω | X ω = 2}) (d1 := 1) (d2 := 1) zero_le_one zero_le_one]
      · rw [union_real (mU tb) hX, ind_event hunif hind 1 hta, ind_event hunif hind 2 htb,
          ind_event hunif hind 2 htc, hp1, hP2]
        ring
      · rintro ω ⟨h1, h2⟩
        simp only [mem_setOf_eq] at h1 h2
        rw [z2 ω h2, if_pos (le_trans h1 hcb), if_pos h1]
      · rintro ω h1 h2
        simp only [mem_union, mem_inter_iff, mem_setOf_eq, not_and] at h1 h2
        rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · rw [z1 ω a2, if_pos a1]
        · rw [z2 ω a2, if_pos a1, if_neg (fun h => h2 h a2)]; norm_num
      · intro ω h
        simp only [mem_union, mem_inter_iff, mem_setOf_eq, not_or, not_and] at h
        rcases hX12 ω with hx | hx
        · rw [z1 ω hx, if_neg (fun a => h.1 a hx)]
        · rw [z2 ω hx, if_neg (fun a => h.2 a hx),
            if_neg (fun a => h.2 (le_trans a hcb) hx)]; norm_num
      · rintro ω ⟨h1, h2⟩
        exact Or.inr ⟨le_trans h1 hcb, h2⟩
    · show w3 ((1/5 - ta * (1/5)) + (4/5 - tc * (4/5))) + w3 (4/5 - tb * (4/5)) =
        rho μ w3 (fun ω => X ω - zP X U ta tb tc ω)
      rw [rho_two_level (μ := μ) w3_weight
        (E1 := ({ω | U ω ≤ ta}ᶜ ∩ {ω | X ω = 1}) ∪ ({ω | U ω ≤ tc}ᶜ ∩ {ω | X ω = 2}))
        (E2 := {ω | U ω ≤ tb}ᶜ ∩ {ω | X ω = 2}) (d1 := 1) (d2 := 1) zero_le_one zero_le_one]
      · rw [union_real (mU tc).compl hX, real_compl_inter (mU ta) (mE1 hX),
          real_compl_inter (mU tc) (mE2 hX), real_compl_inter (mU tb) (mE2 hX),
          ind_event hunif hind 1 hta, ind_event hunif hind 2 htb,
          ind_event hunif hind 2 htc, hp1, hP2]
        ring
      · rintro ω ⟨h1, h2⟩
        simp only [mem_compl_iff, mem_setOf_eq, not_le] at h1 h2
        show X ω - zP X U ta tb tc ω = 1 + 1
        rw [z2 ω h2, h2, if_neg (by linarith), if_neg (by linarith)]; norm_num
      · rintro ω h1 h2
        simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq, not_le, not_and,
          not_lt] at h1 h2
        show X ω - zP X U ta tb tc ω = 1
        rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · rw [z1 ω a2, a2, if_neg (by linarith)]; norm_num
        · rw [z2 ω a2, a2, if_pos (not_lt.mp (fun hc => h2 hc a2)), if_neg (by linarith)]; norm_num
      · intro ω h
        simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq, not_le, not_or,
          not_and, not_lt] at h
        show X ω - zP X U ta tb tc ω = 0
        rcases hX12 ω with hx | hx
        · rw [z1 ω hx, hx, if_pos (not_lt.mp (fun hc => h.1 hc hx))]; norm_num
        · have hu : U ω ≤ tc := not_lt.mp (fun hc => h.2 hc hx)
          rw [z2 ω hx, hx, if_pos (le_trans hu hcb), if_pos hu]; norm_num
      · rintro ω ⟨h1, h2⟩
        simp only [mem_compl_iff, mem_setOf_eq, not_le] at h1 h2
        refine Or.inr ⟨?_, h2⟩
        simp only [mem_compl_iff, mem_setOf_eq, not_le]
        linarith

/-- (iii), lower side: under ER the closed segment `[P2, P1]` lies in `K(X) = UPS(X) - R^2_+` -/
theorem seg_mem_K (hX : Measurable X) (hX12 : ∀ ω, X ω = 1 ∨ X ω = 2)
    (hP2 : μ.real {ω | X ω = 2} = 4/5) (hU : Measurable U)
    (hunif : ∀ t ∈ Icc (0:ℝ) 1, μ.real {ω | U ω ≤ t} = t) (hind : IndepFun U X μ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ • P1 + (1 - θ) • P2 ∈ Kset (n := 2) μ w3 X := by
  by_cases hθ : θ ≤ 61/100
  · refine ⟨_, path_mem hX hX12 hP2 hU hunif hind (ta := 1/20) (tb := 11/20) (tc := 1/20)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num), fun i => ?_⟩
    fin_cases i
    · simp only [P1, P2, Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul]
      norm_num [w3]; linarith
    · simp only [P1, P2, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val_one, smul_eq_mul]
      norm_num [w3]; linarith
  · push_neg at hθ
    refine ⟨_, path_mem hX hX12 hP2 hU hunif hind (ta := 9/20) (tb := 11/20) (tc := 11/20)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      le_rfl, fun i => ?_⟩
    fin_cases i
    · simp only [P1, P2, Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul]
      norm_num [w3]; linarith
    · simp only [P1, P2, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply,
        Matrix.cons_val_one, smul_eq_mul]
      norm_num [w3]; linarith

end

end EqUpsC1

#print axioms EqUpsC1.path_mem
#print axioms EqUpsC1.seg_mem_K
