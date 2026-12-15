/-
J05-H1, role L1 (Lean checker), target T7 (5 Dec 2026).

The ordinal-sum copula with density 10 on [0,1/10]^2 and 10/9 on (1/10,1]^2.
We define its law `μ` on ℝ × ℝ as Lebesgue measure with that density and prove in Lean:

* `mu_univ`          : μ is a probability measure (total mass 1);
* `mu_fst_le`, `mu_snd_le` : both margins are uniform on [0,1] (μ{u₁ ≤ x} = x, μ{u₂ ≤ x} = x
                        for 0 ≤ x ≤ 1), so μ is a copula and V_i = 1/U_i are Pareto(1);
* `dens_TP2`         : the density is TP2 (totally positive of order 2);
* `inclusion_block2` : on the second block, (1/u₁)/2 + (1/u₂)/2 > 99/10 forces u₁, u₂ < 5/49;
* `T7_bound`         : μ{ (1/u₁)/2 + (1/u₂)/2 > 99/10 } ≤ 2161/21609;
* `T7_main`          : μ{ ... } < 10/99 = 1/t at t = 99/10, i.e. (W) fails at (θ,t) = ((1/2,1/2), 99/10).

Lean convention: 1/0 = 0.  The event is taken over all of ℝ², so the bound covers the
null set where a coordinate is 0 as well (it is an upper bound for the event restricted
to (0,1]² too).
-/
import Mathlib

open MeasureTheory Set

noncomputable section

namespace J05T7

/-- First block [0,1/10]². -/
def Q1 : Set (ℝ × ℝ) := Icc (0:ℝ) (1/10) ×ˢ Icc (0:ℝ) (1/10)
/-- Second block (1/10,1]². -/
def Q2 : Set (ℝ × ℝ) := Ioc (1/10:ℝ) 1 ×ˢ Ioc (1/10:ℝ) 1

lemma mQ1 : MeasurableSet Q1 := measurableSet_Icc.prod measurableSet_Icc
lemma mQ2 : MeasurableSet Q2 := measurableSet_Ioc.prod measurableSet_Ioc

/-- The density (real-valued): 10 on Q1, 10/9 on Q2, 0 elsewhere. -/
def dens (p : ℝ × ℝ) : ℝ := Q1.indicator (fun _ => (10:ℝ)) p + Q2.indicator (fun _ => (10/9:ℝ)) p

/-- The copula law: Lebesgue measure on ℝ² with density `dens`. -/
def μ : Measure (ℝ × ℝ) := volume.withDensity (fun p => ENNReal.ofReal (dens p))

lemma Q1_Q2_disj : Disjoint Q1 Q2 := by
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨⟨_, hx⟩, _⟩ ⟨⟨hx', _⟩, _⟩
  simp only at hx hx'
  linarith

lemma ofReal_dens (p : ℝ × ℝ) :
    ENNReal.ofReal (dens p) =
      Q1.indicator (fun _ => ENNReal.ofReal 10) p + Q2.indicator (fun _ => ENNReal.ofReal (10/9)) p := by
  unfold dens
  by_cases h1 : p ∈ Q1 <;> by_cases h2 : p ∈ Q2
  · exact absurd h2 (Set.disjoint_left.mp Q1_Q2_disj h1)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Explicit form of μ on any set: μ A = 10·vol(A∩Q1) + (10/9)·vol(A∩Q2). -/
lemma mu_apply (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    μ A = ENNReal.ofReal 10 * volume (A ∩ Q1) + ENNReal.ofReal (10/9) * volume (A ∩ Q2) := by
  unfold μ
  rw [withDensity_apply _ hA]
  simp_rw [ofReal_dens]
  rw [lintegral_add_left]
  · rw [lintegral_indicator mQ1, lintegral_indicator mQ2, setLIntegral_const, setLIntegral_const,
      Measure.restrict_apply mQ1, Measure.restrict_apply mQ2, inter_comm Q1, inter_comm Q2]
  · exact (measurable_const.indicator mQ1)

lemma vol_rect (a b c d : ℝ) (hab : a ≤ b) (_hcd : c ≤ d) :
    volume (Icc a b ×ˢ Icc c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]

lemma vol_rect_Ioc (a b c d : ℝ) (hab : a ≤ b) (_hcd : c ≤ d) :
    volume (Ioc a b ×ˢ Ioc c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (by linarith)]

lemma vol_rect_Ioo (a b c d : ℝ) (hab : a ≤ b) (_hcd : c ≤ d) :
    volume (Ioo a b ×ˢ Ioo c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith)]

/-- μ is a probability measure: 10·(1/10)² + (10/9)·(9/10)² = 1. -/
theorem mu_univ : μ univ = 1 := by
  rw [mu_apply _ MeasurableSet.univ, univ_inter, univ_inter, Q1, Q2,
    vol_rect _ _ _ _ (by norm_num) (by norm_num), vol_rect_Ioc _ _ _ _ (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- First margin uniform on [0,1]. -/
theorem mu_fst_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    μ {p | p.1 ≤ x} = ENNReal.ofReal x := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≤ x} := measurableSet_le measurable_fst measurable_const
  rw [mu_apply _ hm]
  rcases le_or_gt x (1/10) with h | h
  · have e1 : {p : ℝ × ℝ | p.1 ≤ x} ∩ Q1 = Icc 0 x ×ˢ Icc 0 (1/10) := by
      ext ⟨a, b⟩; simp only [Q1, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc]
      constructor
      · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨⟨h2, h1⟩, h4⟩
      · rintro ⟨⟨h2, h1⟩, h4⟩; exact ⟨h1, ⟨h2, by linarith⟩, h4⟩
    have e2 : {p : ℝ × ℝ | p.1 ≤ x} ∩ Q2 = ∅ := by
      ext ⟨a, b⟩; simp only [Q2, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioc,
        mem_empty_iff_false, iff_false]
      rintro ⟨h1, ⟨h2, _⟩, _⟩; linarith
    rw [e1, e2, measure_empty, mul_zero, add_zero, vol_rect _ _ _ _ hx0 (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  · have e1 : {p : ℝ × ℝ | p.1 ≤ x} ∩ Q1 = Q1 := by
      ext ⟨a, b⟩; simp only [Q1, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨⟨h2, h1⟩, h4⟩; exact ⟨by linarith, ⟨h2, h1⟩, h4⟩
    have e2 : {p : ℝ × ℝ | p.1 ≤ x} ∩ Q2 = Ioc (1/10) x ×ˢ Ioc (1/10) 1 := by
      ext ⟨a, b⟩; simp only [Q2, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioc]
      constructor
      · rintro ⟨h1, ⟨h2, _⟩, h4⟩; exact ⟨⟨h2, h1⟩, h4⟩
      · rintro ⟨⟨h2, h1⟩, h4⟩; exact ⟨h1, ⟨h2, by linarith⟩, h4⟩
    rw [e1, e2, Q1, vol_rect _ _ _ _ (by norm_num) (by norm_num),
      vol_rect_Ioc _ _ _ _ h.le (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by nlinarith)]
    congr 1; ring

/-- The density is symmetric, hence so is μ; second margin uniform too. -/
lemma dens_swap (p : ℝ × ℝ) : dens p.swap = dens p := by
  obtain ⟨a, b⟩ := p
  simp only [dens, Prod.swap_prod_mk, Set.indicator, Q1, Q2, mem_prod, mem_Icc, mem_Ioc]
  congr 1
  · by_cases h : (0 ≤ b ∧ b ≤ 1/10) ∧ 0 ≤ a ∧ a ≤ 1/10
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
  · by_cases h : (1/10 < b ∧ b ≤ 1) ∧ 1/10 < a ∧ a ≤ 1
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]

theorem mu_snd_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    μ {p | p.2 ≤ x} = ENNReal.ofReal x := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ≤ x} := measurableSet_le measurable_snd measurable_const
  rw [mu_apply _ hm]
  rcases le_or_gt x (1/10) with h | h
  · have e1 : {p : ℝ × ℝ | p.2 ≤ x} ∩ Q1 = Icc 0 (1/10) ×ˢ Icc 0 x := by
      ext ⟨a, b⟩; simp only [Q1, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc]
      constructor
      · rintro ⟨h1, h4, ⟨h2, h3⟩⟩; exact ⟨h4, ⟨h2, h1⟩⟩
      · rintro ⟨h4, ⟨h2, h1⟩⟩; exact ⟨h1, h4, ⟨h2, by linarith⟩⟩
    have e2 : {p : ℝ × ℝ | p.2 ≤ x} ∩ Q2 = ∅ := by
      ext ⟨a, b⟩; simp only [Q2, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioc,
        mem_empty_iff_false, iff_false]
      rintro ⟨h1, _, ⟨h2, _⟩⟩; linarith
    rw [e1, e2, measure_empty, mul_zero, add_zero, vol_rect _ _ _ _ (by norm_num) hx0,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  · have e1 : {p : ℝ × ℝ | p.2 ≤ x} ∩ Q1 = Q1 := by
      ext ⟨a, b⟩; simp only [Q1, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨h4, ⟨h2, h1⟩⟩; exact ⟨by linarith, h4, ⟨h2, h1⟩⟩
    have e2 : {p : ℝ × ℝ | p.2 ≤ x} ∩ Q2 = Ioc (1/10) 1 ×ˢ Ioc (1/10) x := by
      ext ⟨a, b⟩; simp only [Q2, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioc]
      constructor
      · rintro ⟨h1, h4, ⟨h2, _⟩⟩; exact ⟨h4, ⟨h2, h1⟩⟩
      · rintro ⟨h4, ⟨h2, h1⟩⟩; exact ⟨h1, h4, ⟨h2, by linarith⟩⟩
    rw [e1, e2, Q1, vol_rect _ _ _ _ (by norm_num) (by norm_num),
      vol_rect_Ioc _ _ _ _ (by norm_num) h.le,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by nlinarith)]
    congr 1; ring

lemma dens_Q1 {p : ℝ × ℝ} (h : p ∈ Q1) : dens p = 10 := by
  have h2 : p ∉ Q2 := Set.disjoint_left.mp Q1_Q2_disj h
  simp [dens, h, h2]

lemma dens_Q2 {p : ℝ × ℝ} (h : p ∈ Q2) : dens p = 10/9 := by
  have h1 : p ∉ Q1 := fun h1 => Set.disjoint_left.mp Q1_Q2_disj h1 h
  simp [dens, h, h1]

lemma dens_out {p : ℝ × ℝ} (h1 : p ∉ Q1) (h2 : p ∉ Q2) : dens p = 0 := by
  simp [dens, h1, h2]

lemma dens_nonneg (p : ℝ × ℝ) : 0 ≤ dens p := by
  unfold dens
  have := Set.indicator_nonneg (s := Q1) (f := fun _ => (10:ℝ)) (fun _ _ => by norm_num) p
  have := Set.indicator_nonneg (s := Q2) (f := fun _ => (10/9:ℝ)) (fun _ _ => by norm_num) p
  linarith

/-- TP2: for x₁ ≤ x₂, y₁ ≤ y₂, dens(x₁,y₂)·dens(x₂,y₁) ≤ dens(x₁,y₁)·dens(x₂,y₂). -/
theorem dens_TP2 (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    dens (x₁, y₂) * dens (x₂, y₁) ≤ dens (x₁, y₁) * dens (x₂, y₂) := by
  have hR := mul_nonneg (dens_nonneg (x₁, y₁)) (dens_nonneg (x₂, y₂))
  by_cases a1 : (x₁, y₂) ∈ Q1
  · by_cases b1 : (x₂, y₁) ∈ Q1
    · obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := a1
      obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := b1
      simp only at *
      rw [dens_Q1 ⟨⟨by assumption, by assumption⟩, ⟨by assumption, by linarith⟩⟩,
        dens_Q1 ⟨⟨by assumption, by linarith⟩, ⟨by assumption, by assumption⟩⟩,
        dens_Q1 ⟨⟨by assumption, by linarith⟩, ⟨by assumption, by assumption⟩⟩,
        dens_Q1 ⟨⟨by linarith, by assumption⟩, ⟨by linarith, by assumption⟩⟩]
    · by_cases b2 : (x₂, y₁) ∈ Q2
      · exfalso
        obtain ⟨_, ⟨_, _⟩⟩ := a1
        obtain ⟨_, ⟨_, _⟩⟩ := b2
        simp only at *
        linarith
      · rw [dens_out b1 b2, mul_zero]; exact hR
  · by_cases a2 : (x₁, y₂) ∈ Q2
    · by_cases b2 : (x₂, y₁) ∈ Q2
      · obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := a2
        obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := b2
        simp only at *
        rw [dens_Q2 ⟨⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩⟩,
          dens_Q2 ⟨⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩⟩,
          dens_Q2 ⟨⟨by assumption, by linarith⟩, ⟨by assumption, by linarith⟩⟩,
          dens_Q2 ⟨⟨by linarith, by assumption⟩, ⟨by linarith, by assumption⟩⟩]
      · by_cases b1 : (x₂, y₁) ∈ Q1
        · exfalso
          obtain ⟨⟨_, _⟩, _⟩ := a2
          obtain ⟨⟨_, _⟩, _⟩ := b1
          simp only at *
          linarith
        · rw [dens_out b1 b2, mul_zero]; exact hR
    · rw [dens_out a1 a2, zero_mul]; exact hR

/-- Pointwise inclusion on the second block. -/
theorem inclusion_block2 (u₁ u₂ : ℝ) (h₁ : 1/10 < u₁) (h₂ : 1/10 < u₂)
    (hE : 99/10 < (1/u₁)/2 + (1/u₂)/2) : u₁ < 5/49 ∧ u₂ < 5/49 := by
  have p₁ : 0 < u₁ := by linarith
  have p₂ : 0 < u₂ := by linarith
  have a₁ : 1/u₁ < 10 := by rw [div_lt_iff₀ p₁]; linarith
  have a₂ : 1/u₂ < 10 := by rw [div_lt_iff₀ p₂]; linarith
  have b₁ : 49/5 < 1/u₁ := by linarith
  have b₂ : 49/5 < 1/u₂ := by linarith
  rw [lt_div_iff₀ p₁] at b₁
  rw [lt_div_iff₀ p₂] at b₂
  constructor <;> linarith

/-- The event {(1/U₁)/2 + (1/U₂)/2 > 99/10}. -/
def E : Set (ℝ × ℝ) := {p | 99/10 < (1/p.1)/2 + (1/p.2)/2}

lemma mE : MeasurableSet E := by
  unfold E
  exact measurableSet_lt measurable_const (by fun_prop)

lemma E_inter_Q2 : E ∩ Q2 ⊆ Ioo (1/10) (5/49) ×ˢ Ioo (1/10) (5/49) := by
  rintro ⟨a, b⟩ ⟨hE, ⟨ha, _⟩, ⟨hb, _⟩⟩
  simp only at ha hb
  have := inclusion_block2 a b ha hb hE
  exact ⟨⟨ha, this.1⟩, ⟨hb, this.2⟩⟩

/-- Rational arithmetic: 10·(1/10)² + (10/9)·(5/49 − 1/10)² = 2161/21609. -/
lemma arith_value : (10:ℝ) * ((1/10 - 0) * (1/10 - 0)) + 10/9 * ((5/49 - 1/10) * (5/49 - 1/10))
    = 2161/21609 := by norm_num

lemma arith_lt : (2161:ℝ)/21609 < 10/99 := by norm_num

/-- T7, upper bound: P((V₁+V₂)/2 > 99/10) ≤ 2161/21609 under μ, with V_i = 1/U_i. -/
theorem T7_bound : μ E ≤ ENNReal.ofReal (2161/21609) := by
  rw [mu_apply _ mE]
  have h1 : volume (E ∩ Q1) ≤ volume Q1 := measure_mono inter_subset_right
  have h2 : volume (E ∩ Q2) ≤ volume (Ioo (1/10:ℝ) (5/49) ×ˢ Ioo (1/10:ℝ) (5/49)) :=
    measure_mono E_inter_Q2
  have hQ1 : volume Q1 = ENNReal.ofReal ((1/10 - 0) * (1/10 - 0)) :=
    vol_rect _ _ _ _ (by norm_num) (by norm_num)
  rw [hQ1] at h1
  rw [vol_rect_Ioo _ _ _ _ (by norm_num) (by norm_num)] at h2
  calc ENNReal.ofReal 10 * volume (E ∩ Q1) + ENNReal.ofReal (10/9) * volume (E ∩ Q2)
      ≤ ENNReal.ofReal 10 * ENNReal.ofReal ((1/10 - 0) * (1/10 - 0))
        + ENNReal.ofReal (10/9) * ENNReal.ofReal ((5/49 - 1/10) * (5/49 - 1/10)) := by
        gcongr
    _ = ENNReal.ofReal (2161/21609) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num), arith_value]

/-- T7, conclusion: P((V₁+V₂)/2 > t) < 1/t at t = 99/10, so (W) fails for this TP2 copula. -/
theorem T7_main : μ E < ENNReal.ofReal (1 / (99/10)) := by
  calc μ E ≤ ENNReal.ofReal (2161/21609) := T7_bound
    _ < ENNReal.ofReal (1 / (99/10)) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num

/-- T7 for a random vector: if U : Ω → ℝ² has law μ under a measure P, then
P((1/U₁)/2 + (1/U₂)/2 > 99/10) < 10/99 = 1/t. -/
theorem T7_random {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Ω → ℝ × ℝ)
    (hU : Measurable U) (hlaw : P.map U = μ) :
    P {ω | 99/10 < (1/(U ω).1)/2 + (1/(U ω).2)/2} < ENNReal.ofReal (1 / (99/10)) := by
  have : {ω | 99/10 < (1/(U ω).1)/2 + (1/(U ω).2)/2} = U ⁻¹' E := rfl
  rw [this, ← Measure.map_apply hU mE, hlaw]
  exact T7_main

end J05T7

#print axioms J05T7.mu_univ
#print axioms J05T7.mu_fst_le
#print axioms J05T7.mu_snd_le
#print axioms J05T7.dens_TP2
#print axioms J05T7.inclusion_block2
#print axioms J05T7.T7_bound
#print axioms J05T7.T7_main
#print axioms J05T7.T7_random
