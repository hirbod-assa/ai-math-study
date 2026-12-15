/-
eq:ups:L. With weights (L,1,...,1), L>=1, and initial contact through
1/n, a jackpot maximises the unit-wealth objective.
The parameter m counts the n-1 equally weighted agents. simplex(g,p)
expresses the simplex with first coordinate g and remaining coordinates p.
The weighted utilities of an allocation are represented by feasible scores.
This is conditional on the centre bound and realisation of jackpot scores.
The finite optimisation, including the contact cutoff, is proved here.
-/
import Mathlib
open Set BigOperators
namespace EqUpsL

def simplex {m : ℕ} (g : ℝ) (p : Fin m → ℝ) : Prop :=
  g ∈ Icc 0 1 ∧ (∀ i, p i ∈ Icc 0 1) ∧ g + (∑ i, p i) = 1

private theorem secant {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    {a b c d : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hd : d ∈ Icc 0 1) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    (f d-f c)/(d-c) ≤ (f b-f a)/(b-a) := by
  rcases hbc.eq_or_lt with rfl | hbc
  · exact hf.slope_anti_adjacent ha hd hab hcd
  · exact (hf.slope_anti_adjacent hb hd hbc hcd).trans
      (hf.slope_anti_adjacent ha ⟨hb.1.trans hbc.le,hcd.le.trans hd.2⟩ hab hbc)

theorem improve_mixed {m : ℕ} (hm : 0 < m)
    (w envelope : ℝ → ℝ) (L γ : ℝ)
    (hL : 1 ≤ L) (hg : 1 / ((m : ℝ)+1) ≤ γ)
    (hc : ConcaveOn ℝ (Icc 0 1) envelope) (hw : Monotone w)
    (hcontact : ∀ s ∈ Icc 0 γ, w s = envelope s)
    {g : ℝ} {p : Fin m → ℝ} (hp : simplex g p) :
    ∃ g' : ℝ, simplex g' (fun _ : Fin m => (1-g')/m) ∧
      L * w g + (∑ i, envelope (p i)) ≤ L * w g' + (m : ℝ) * w ((1-g')/m) := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hg0 : 0 ≤ γ := (by positivity : 0 ≤ 1 / ((m : ℝ)+1)).trans hg
  let r (a : ℝ) := (1-a)/m
  have hr {a : ℝ} (ha : a ∈ Icc 0 1) : r a ∈ Icc 0 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr ha.2) hm0.le,
      (div_le_iff₀ hm0).mpr (by linarith [ha.1])⟩
  have hj : (∑ i, envelope (p i)) ≤ (m : ℝ) * envelope (r g) := by
    have hh := hc.le_map_centerMass (t := (Finset.univ : Finset (Fin m)))
      (w := fun _ => (1 : ℝ)) (p := p) (by simp) (by simpa using hm0)
      (fun i _ => hp.2.1 i)
    simp only [Finset.centerMass, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Function.comp_apply,
      smul_eq_mul, one_mul] at hh
    rw [show (∑ i, p i) = 1-g by linarith [hp.2.2],
      ← div_eq_inv_mul] at hh
    rw [mul_comm (m : ℝ)]
    exact (div_le_iff₀ hm0).mp (by simpa only [r,div_eq_inv_mul,mul_comm (∑ i, envelope (p i))] using hh)
  let a := max g (1-(m : ℝ)*γ)
  have ha : a ∈ Icc 0 1 := ⟨hp.1.1.trans (le_max_left _ _),
    max_le hp.1.2 (by linarith [mul_nonneg hm0.le hg0])⟩
  have hra : r a ≤ γ := (div_le_iff₀ hm0).mpr (by
    have hh : 1 - (m : ℝ) * γ ≤ a := le_max_right _ _
    linarith)
  have hinc : L * w g + (m : ℝ) * envelope (r g) ≤
      L * w a + (m : ℝ) * envelope (r a) := by
    rcases (le_max_left g (1-(m : ℝ)*γ)).eq_or_lt with hga | hga
    · change g = a at hga
      rw [← hga]
    · have hcut : a = 1-(m : ℝ)*γ := by
        dsimp [a] at hga ⊢
        exact max_eq_right (by by_contra! h; simp [max_eq_left h.le] at hga)
      have hd : 1 ≤ γ * ((m : ℝ)+1) := (div_le_iff₀ (by positivity)).mp hg
      have haγ : a ≤ γ := by rw [hcut]; nlinarith
      have hrg : r a < r g := (div_lt_div_iff_of_pos_right hm0).mpr (by linarith)
      have hra' : r a = γ := by dsimp [r]; rw [hcut]; field_simp; ring
      have hh := secant hc hp.1 ha (hr hp.1) hga (by rwa [hra']) hrg
      have hh' : (m : ℝ) * (envelope (r g) - envelope (r a)) ≤
          envelope a - envelope g := by
        rw [show r g-r a = (a-g)/m by dsimp [r]; ring,
          div_div_eq_mul_div, mul_comm (envelope (r g) - envelope (r a))] at hh
        exact (div_le_div_iff_of_pos_right (sub_pos.mpr hga)).mp hh
      rw [← hcontact a ⟨ha.1,haγ⟩, ← hcontact g ⟨hp.1.1,hga.le.trans haγ⟩] at hh'
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr (hw hga.le))]
  refine ⟨a,⟨ha,fun _ => hr ha,?_⟩,?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · change _ ≤ L * w a + (m : ℝ) * w (r a)
    rw [hcontact (r a) ⟨(hr ha).1,hra⟩]
    linarith

theorem jackpot_optimal {m : ℕ} (hm : 0 < m)
    (w envelope : ℝ → ℝ) (L γ : ℝ) (V : Set ℝ)
    (hL : 1 ≤ L) (hg : 1 / ((m : ℝ)+1) ≤ γ)
    (hc : ConcaveOn ℝ (Icc 0 1) envelope) (hw : Monotone w)
    (hcont : Continuous w)
    (hcontact : ∀ s ∈ Icc 0 γ, w s = envelope s)
    (centre_bound : ∀ v ∈ V, ∃ (g : ℝ) (p : Fin m → ℝ), simplex g p ∧
      v ≤ L * w g + ∑ i, envelope (p i))
    (realise : ∀ g p, simplex (m := m) g p → L * w g + (∑ i, w (p i)) ∈ V) :
    ∃ a ∈ Icc (0 : ℝ) 1, IsGreatest V (L * w a + (m : ℝ) * w ((1-a)/m)) := by
  let f (a : ℝ) := L * w a + (m : ℝ) * w ((1-a)/m)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hf.continuousOn
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hp : simplex a (fun _ : Fin m => (1-a)/m) := by
    refine ⟨ha,fun _ => ⟨div_nonneg (sub_nonneg.mpr ha.2) hm0.le,
      (div_le_iff₀ hm0).mpr (by linarith [ha.1])⟩,?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  refine ⟨a,ha,?_,?_⟩
  · simpa using realise _ _ hp
  · intro v hv
    obtain ⟨g,p,hp',hv'⟩ := centre_bound v hv
    obtain ⟨b,hb,hb'⟩ := improve_mixed hm w envelope L γ hL hg hc hw hcontact hp'
    exact hv'.trans (hb'.trans (hmax hb.1))

#print axioms improve_mixed
#print axioms jackpot_optimal
end EqUpsL
