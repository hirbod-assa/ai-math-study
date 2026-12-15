import amb_thm_band
set_option linter.all false
open Finset MeasureTheory Filter Topology
open scoped Matrix
namespace AmbDim
open Amb

variable {S : Type*} [Fintype S] [DecidableEq S] {I : (S → ℝ) → ℝ}

noncomputable def dl (d : S → ℝ) : (S → ℝ) →ₗ[ℝ] ℝ := ∑ i, d i • LinearMap.proj i

lemma dl_apply (d φ : S → ℝ) : dl d φ = d ⬝ᵥ φ := by
  simp [dl, dotProduct, LinearMap.sum_apply]

lemma ae_dot_ne (d : S → ℝ) (hd : d ≠ 0) : ∀ᵐ φ : S → ℝ, d ⬝ᵥ φ ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, d x ≠ 0 := by
    by_contra c; push Not at c; exact hd (funext c)
  set V : Submodule ℝ (S → ℝ) := LinearMap.ker (dl d) with hV
  have ne : V ≠ ⊤ := by
    intro c
    have : (Pi.single x 1 : S → ℝ) ∈ V := c ▸ Submodule.mem_top
    simp [hV, LinearMap.mem_ker, dl_apply, dotProduct_single, hx] at this
  have := Measure.addHaar_submodule volume V ne
  refine ae_iff.mpr (measure_mono_null (fun φ hφ => ?_) this)
  have e : d ⬝ᵥ φ = 0 := not_not.mp hφ
  simp [hV, LinearMap.mem_ker, dl_apply, e]

lemma supp_seg (p0 p1 φ : S → ℝ) :
    supp (segment ℝ p0 p1) φ = max (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ) := by
  have cpt : IsCompact (segment ℝ p0 p1) := by
    rw [← convexHull_pair]; exact (Set.toFinite {p0, p1}).isCompact_convexHull ℝ
  refine le_antisymm (supp_le ⟨p0, left_mem_segment ℝ p0 p1⟩ (fun p hp => ?_)) (max_le ?_ ?_)
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have h1 := le_max_left (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ)
    have h2 := le_max_right (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ)
    have hc : a * max (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ) + b * max (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ) =
      max (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ) := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · exact le_supp cpt (left_mem_segment ℝ p0 p1) φ
  · exact le_supp cpt (right_mem_segment ℝ p0 p1) φ

lemma mx_up (a D x : ℝ) (h : x ≤ max a (a + D)) : x - a ≤ max 0 D := by
  rcases le_total 0 D with c | c
  · rw [max_eq_right (by linarith)] at h; rw [max_eq_right c]; linarith
  · rw [max_eq_left (by linarith)] at h; rw [max_eq_left c]; linarith

lemma mx_lo (a D x : ℝ) (h : -max (-a) (-a + -D) ≤ x) : min 0 D ≤ x - a := by
  rcases le_total 0 D with c | c
  · rw [max_eq_left (by linarith)] at h; rw [min_eq_left c]; linarith
  · rw [max_eq_right (by linarith)] at h; rw [min_eq_right c]; linarith

theorem dim_segment (h : IB I) (p0 p1 : S → ℝ) (hne : p0 ≠ p1)
    (hC : Cset I = segment ℝ p0 p1) :
    (∀ φ, I φ = min (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ)) ∨ (∀ φ, I φ = max (p0 ⬝ᵥ φ) (p1 ⬝ᵥ φ)) := by
  have hp0 : p0 ∈ Cset I := hC ▸ left_mem_segment ℝ p0 p1
  have hp1 : p1 ∈ Cset I := hC ▸ right_mem_segment ℝ p0 p1
  have s0 := h.C_sub hp0
  have s1 := h.C_sub hp1
  set d := p1 - p0 with hd
  have dne : d ≠ 0 := fun e => hne (sub_eq_zero.1 e).symm
  have dsum : ∀ t : ℝ, d ⬝ᵥ (fun _ => t) = 0 := by
    intro t
    rw [hd, sub_dotProduct, dot_const p1 s1 t, dot_const p0 s0 t]; ring
  have p1d : ∀ ξ, p1 ⬝ᵥ ξ = p0 ⬝ᵥ ξ + d ⬝ᵥ ξ := fun ξ => by
    rw [hd, sub_dotProduct]; ring
  have sc : ∀ ξ, supp (Cset I) ξ = max (p0 ⬝ᵥ ξ) (p1 ⬝ᵥ ξ) := fun ξ => by rw [hC, supp_seg]
  set J : (S → ℝ) → ℝ := fun φ => I φ - p0 ⬝ᵥ φ with hJ
  have mvu : ∀ φ ψ, J φ - J ψ ≤ max 0 (d ⬝ᵥ (φ - ψ)) := by
    intro φ ψ
    have := h.mv_upper φ ψ
    rw [sc, p1d] at this
    have := mx_up _ _ _ this
    simp only [hJ, dotProduct_sub] at this ⊢
    linarith
  have mvl : ∀ φ ψ, min 0 (d ⬝ᵥ (φ - ψ)) ≤ J φ - J ψ := by
    intro φ ψ
    have := h.mv_lower φ ψ
    rw [sc, p1d] at this
    have e1 : d ⬝ᵥ (ψ - φ) = -(d ⬝ᵥ (φ - ψ)) := by rw [← dotProduct_neg]; congr 1; abel
    have e2 : p0 ⬝ᵥ (ψ - φ) = -(p0 ⬝ᵥ (φ - ψ)) := by rw [← dotProduct_neg]; congr 1; abel
    rw [e1, e2] at this
    have := mx_lo (p0 ⬝ᵥ (φ - ψ)) (d ⬝ᵥ (φ - ψ)) _ this
    simp only [hJ, dotProduct_sub] at this ⊢
    linarith
  have Jconst : ∀ t : ℝ, J (fun _ => t) = 0 := by
    intro t; simp only [hJ]; rw [h.const, dot_const p0 s0]; ring
  have Jeq : ∀ φ ψ, d ⬝ᵥ φ = d ⬝ᵥ ψ → J φ = J ψ := by
    intro φ ψ e
    have a := mvu φ ψ
    have b := mvl φ ψ
    rw [dotProduct_sub, e, sub_self] at a b
    simp at a b
    linarith
  have Jhom : ∀ t : ℝ, 0 ≤ t → ∀ φ, J (t • φ) = t * J φ := by
    intro t ht φ
    simp only [hJ]
    rw [h.hom t ht, dotProduct_smul, smul_eq_mul]; ring
  have dd : d ⬝ᵥ d ≠ 0 := fun e => dne (dotProduct_self_eq_zero.1 e)
  set φ0 : S → ℝ := (1 / (d ⬝ᵥ d)) • d with hφ0
  have dφ0 : d ⬝ᵥ φ0 = 1 := by
    rw [hφ0, dotProduct_smul, smul_eq_mul]; field_simp
  set γ := J φ0 with hγ
  set c := -J (-φ0) with hc
  have J0 : J 0 = 0 := by
    have := Jconst 0
    have e : (fun _ : S => (0:ℝ)) = 0 := rfl
    rwa [e] at this
  have γ0 : 0 ≤ γ := by
    have := mvl φ0 0
    rw [J0, sub_zero, dφ0] at this
    simpa using this
  have γ1 : γ ≤ 1 := by
    have := mvu φ0 0
    rw [J0, sub_zero, sub_zero, dφ0] at this
    simpa using this
  have c0 : 0 ≤ c := by
    have := mvu (-φ0) 0
    rw [J0, sub_zero, sub_zero, dotProduct_neg, dφ0] at this
    simp at this; rw [hc]; linarith
  have c1 : c ≤ 1 := by
    have := mvl (-φ0) 0
    rw [J0, sub_zero, sub_zero, dotProduct_neg, dφ0] at this
    simp at this; rw [hc]; linarith
  have Jpos : ∀ φ, 0 ≤ d ⬝ᵥ φ → J φ = γ * (d ⬝ᵥ φ) := by
    intro φ hφ
    have e : J φ = J ((d ⬝ᵥ φ) • φ0) := by
      refine Jeq _ _ ?_
      rw [dotProduct_smul, dφ0, smul_eq_mul, mul_one]
    rw [e, Jhom _ hφ]; ring
  have Jneg : ∀ φ, d ⬝ᵥ φ ≤ 0 → J φ = c * (d ⬝ᵥ φ) := by
    intro φ hφ
    have e : J φ = J ((-(d ⬝ᵥ φ)) • (-φ0)) := by
      refine Jeq _ _ ?_
      rw [dotProduct_smul, dotProduct_neg, dφ0, smul_eq_mul]; ring
    rw [e, Jhom _ (by linarith), hc]; ring
  have Iform : ∀ φ, I φ = p0 ⬝ᵥ φ + (if 0 ≤ d ⬝ᵥ φ then γ else c) * (d ⬝ᵥ φ) := by
    intro φ
    by_cases hφ : 0 ≤ d ⬝ᵥ φ
    · rw [if_pos hφ]; have := Jpos φ hφ; simp only [hJ] at this; linarith
    · rw [if_neg hφ]; have := Jneg φ (by linarith); simp only [hJ] at this; linarith
  set g1 : S → ℝ := p0 + γ • d with hg1
  set g2 : S → ℝ := p0 + c • d with hg2
  have dg1 : ∀ y, g1 ⬝ᵥ y = p0 ⬝ᵥ y + γ * (d ⬝ᵥ y) := fun y => by
    rw [hg1, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have dg2 : ∀ y, g2 ⬝ᵥ y = p0 ⬝ᵥ y + c * (d ⬝ᵥ y) := fun y => by
    rw [hg2, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have segc : IsCompact (segment ℝ g1 g2) := by
    rw [← convexHull_pair]; exact (Set.toFinite {g1, g2}).isCompact_convexHull ℝ
  have hae : ∀ᵐ x : S → ℝ, DifferentiableAt ℝ I x → grad I x ∈ segment ℝ g1 g2 := by
    filter_upwards [ae_dot_ne d dne] with x hx hdx
    rcases lt_or_gt_of_ne hx with neg | pos
    · have ev : ∀ᶠ y in 𝓝 x, I y = g2 ⬝ᵥ y + 0 := by
        have := (cont_dot' d).continuousAt (x := x) |>.eventually_lt continuousAt_const neg
        filter_upwards [this] with y hy
        rw [Iform y, if_neg (by linarith), dg2]; ring
      rw [(grad_of_eventually_dot g2 x 0 ev).2]
      exact right_mem_segment ℝ g1 g2
    · have ev : ∀ᶠ y in 𝓝 x, I y = g1 ⬝ᵥ y + 0 := by
        have := continuousAt_const.eventually_lt ((cont_dot' d).continuousAt (x := x)) pos
        filter_upwards [this] with y hy
        rw [Iform y, if_pos hy.le, dg1]; ring
      rw [(grad_of_eventually_dot g1 x 0 ev).2]
      exact left_mem_segment ℝ g1 g2
  have sub : Cset I ⊆ segment ℝ g1 g2 :=
    h.C_subset (convex_segment g1 g2) segc ⟨g1, left_mem_segment ℝ g1 g2⟩ hae
  obtain ⟨a, b, ha, hb, hab, e0⟩ := sub hp0
  obtain ⟨a', b', ha', hb', hab', e1⟩ := sub hp1
  have q0 : a * γ + b * c = 0 := by
    have := congrArg (fun p => p ⬝ᵥ φ0) e0
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dg1, dg2, dφ0] at this
    have hP : a * (p0 ⬝ᵥ φ0) + b * (p0 ⬝ᵥ φ0) = p0 ⬝ᵥ φ0 := by rw [← add_mul, hab, one_mul]
    linarith
  have q1 : a' * γ + b' * c = 1 := by
    have := congrArg (fun p => p ⬝ᵥ φ0) e1
    have h1 := p1d φ0
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dg1, dg2, dφ0] at this
    rw [dφ0] at h1
    have hP : a' * (p0 ⬝ᵥ φ0) + b' * (p0 ⬝ᵥ φ0) = p0 ⬝ᵥ φ0 := by rw [← add_mul, hab', one_mul]
    linarith
  have cases : (γ = 0 ∧ c = 1) ∨ (γ = 1 ∧ c = 0) := by
    have A1 : γ = 0 ∨ c = 0 := by
      by_cases ha0 : a = 0
      · have : b = 1 := by linarith
        subst this; right; nlinarith [mul_nonneg hb c0]
      · left
        have : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [mul_nonneg hb c0, mul_nonneg ha γ0]
    have A2 : γ = 1 ∨ c = 1 := by
      by_cases ha0 : a' = 0
      · have : b' = 1 := by linarith
        subst this; right; nlinarith
      · left
        have : 0 < a' := lt_of_le_of_ne ha' (Ne.symm ha0)
        nlinarith [mul_nonneg hb' (sub_nonneg.2 c1), mul_nonneg ha' (sub_nonneg.2 γ1)]
    rcases A1 with h1 | h1 <;> rcases A2 with h2 | h2
    · rw [h1] at h2; norm_num at h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · rw [h1] at h2; norm_num at h2
  rcases cases with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left
    intro φ
    rw [Iform, e1, e2, p1d]
    rcases le_total 0 (d ⬝ᵥ φ) with k | k
    · rw [if_pos k, min_eq_left (by linarith)]; ring
    · by_cases k0 : 0 ≤ d ⬝ᵥ φ
      · have : d ⬝ᵥ φ = 0 := le_antisymm k k0
        rw [if_pos k0, min_eq_left (by linarith)]; ring
      · rw [if_neg k0, min_eq_right (by linarith)]; ring
  · right
    intro φ
    rw [Iform, e1, e2, p1d]
    rcases le_total 0 (d ⬝ᵥ φ) with k | k
    · rw [if_pos k, max_eq_right (by linarith)]; ring
    · by_cases k0 : 0 ≤ d ⬝ᵥ φ
      · have : d ⬝ᵥ φ = 0 := le_antisymm k k0
        rw [if_pos k0, max_eq_right (by linarith)]; ring
      · rw [if_neg k0, max_eq_left (by linarith)]; ring

end AmbDim

#print axioms AmbDim.dim_segment
