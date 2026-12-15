/-
K1 (H12 team), 7 Dec 2026.  Item B3 (first half): X1's piecewise-linear dent instance (H12/X1/g4_lowside_C1.py).
w = piecewise-linear through (0,0),(1/4,2/5),(1/2,3/5),(3/4,13/20),(1,1)  (slopes 8/5, 4/5, 1/5, 7/5).
n = 2, X = 2, u(z) = min(z,1).  X1's hand reduction (NOT in Lean):
   UPS = {(a,b) in [0,1]^2 : exists c in [0,1] with w(c) <= a and w(1-c) <= b}.
Lean checks: w strictly increasing; concave on [0,1/2], convex on [1/2,1]; the concave envelope is the PL function
through (0,0),(1/4,2/5),(1,1) (concave, majorant, least concave majorant), equal to w on [0,1/2] (H-RDU for n = 2),
w < wbar on (1/2,1); the two boundary points (0,1), (1,0) (c = 0, c = 1) lie in the set above and the midpoint (1/2,1/2)
does not: w(c) <= 1/2 iff c <= 3/8, and w(1-c) <= 1/2 iff c >= 5/8.
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

namespace K1B3a

noncomputable def w (x : ℝ) : ℝ :=
  if x ≤ 1/4 then 8/5 * x
  else if x ≤ 1/2 then 2/5 + 4/5 * (x - 1/4)
  else if x ≤ 3/4 then 3/5 + 1/5 * (x - 1/2)
  else 13/20 + 7/5 * (x - 3/4)

noncomputable def wbar (x : ℝ) : ℝ := if x ≤ 1/4 then 8/5 * x else 2/5 + 4/5 * (x - 1/4)

theorem w_nodes : w 0 = 0 ∧ w (1/4) = 2/5 ∧ w (1/2) = 3/5 ∧ w (3/4) = 13/20 ∧ w 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [w]

theorem pieces_agree :
    (8/5 : ℝ) * (1/4) = 2/5 ∧ (2/5 : ℝ) + 4/5 * (1/2 - 1/4) = 3/5 ∧
    (3/5 : ℝ) + 1/5 * (3/4 - 1/2) = 13/20 ∧ (13/20 : ℝ) + 7/5 * (1 - 3/4) = 1 := by norm_num

theorem w_strictMono : StrictMono w := by
  intro x y hxy; unfold w; split_ifs <;> linarith

theorem concaveOn_min_affine {S : Set ℝ} (hS : Convex ℝ S) (f : ℝ → ℝ) (a1 b1 a2 b2 : ℝ)
    (h : ∀ x ∈ S, f x = min (a1 * x + b1) (a2 * x + b2)) : ConcaveOn ℝ S f := by
  refine ⟨hS, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := hS hx hy ha hb hab
  rw [h x hx, h y hy, h _ hz]
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  apply le_min
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (a1 * x + b1) (a2 * x + b2)) ha,
      mul_le_mul_of_nonneg_left (min_le_left (a1 * y + b1) (a2 * y + b2)) hb]
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_right (a1 * x + b1) (a2 * x + b2)) ha,
      mul_le_mul_of_nonneg_left (min_le_right (a1 * y + b1) (a2 * y + b2)) hb]

theorem convexOn_max_affine {S : Set ℝ} (hS : Convex ℝ S) (f : ℝ → ℝ) (a1 b1 a2 b2 : ℝ)
    (h : ∀ x ∈ S, f x = max (a1 * x + b1) (a2 * x + b2)) : ConvexOn ℝ S f := by
  refine ⟨hS, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := hS hx hy ha hb hab
  rw [h x hx, h y hy, h _ hz]
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  apply max_le
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_left (a1 * x + b1) (a2 * x + b2)) ha,
      mul_le_mul_of_nonneg_left (le_max_left (a1 * y + b1) (a2 * y + b2)) hb]
  · nlinarith [mul_le_mul_of_nonneg_left (le_max_right (a1 * x + b1) (a2 * x + b2)) ha,
      mul_le_mul_of_nonneg_left (le_max_right (a1 * y + b1) (a2 * y + b2)) hb]

theorem w_concave : ConcaveOn ℝ (Set.Icc (0:ℝ) (1/2)) w := by
  refine concaveOn_min_affine (convex_Icc _ _) w (8/5) 0 (4/5) (1/5) ?_
  intro x hx; obtain ⟨h0, h1⟩ := hx; unfold w; rw [min_def]; split_ifs <;> linarith

theorem w_convex : ConvexOn ℝ (Set.Icc (1/2:ℝ) 1) w := by
  refine convexOn_max_affine (convex_Icc _ _) w (1/5) (1/2) (7/5) (-2/5) ?_
  intro x hx; obtain ⟨h0, h1⟩ := hx; unfold w; rw [max_def]; split_ifs <;> linarith

theorem wbar_concave : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) wbar := by
  refine concaveOn_min_affine (convex_Icc _ _) wbar (8/5) 0 (4/5) (1/5) ?_
  intro x _; unfold wbar; rw [min_def]; split_ifs <;> linarith

theorem w_eq_wbar (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1/2) : w x = wbar x := by
  unfold w wbar; split_ifs <;> linarith

theorem w_lt_wbar (x : ℝ) (h0 : 1/2 < x) (h1 : x < 1) : w x < wbar x := by
  unfold w wbar; split_ifs <;> linarith

theorem w_le_wbar (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : w x ≤ wbar x := by
  unfold w wbar; split_ifs <;> linarith

theorem wbar_least (h : ℝ → ℝ) (hc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) h)
    (hw : ∀ x ∈ Set.Icc (0:ℝ) 1, w x ≤ h x) : ∀ x ∈ Set.Icc (0:ℝ) 1, wbar x ≤ h x := by
  intro x hx
  obtain ⟨hx0, hx1⟩ := hx
  have h0 : (0:ℝ) ≤ h 0 := by
    have := hw 0 ⟨le_refl _, by norm_num⟩; norm_num [w] at this; linarith
  have h14 : (2/5:ℝ) ≤ h (1/4) := by
    have := hw (1/4) ⟨by norm_num, by norm_num⟩; norm_num [w] at this; linarith
  have h1 : (1:ℝ) ≤ h 1 := by
    have := hw 1 ⟨by norm_num, le_refl _⟩; norm_num [w] at this; linarith
  unfold wbar
  split_ifs with hle
  · have key := hc.2 (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_refl _, by norm_num⟩)
      (show (1/4:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (show (0:ℝ) ≤ 1 - 4*x by linarith) (show (0:ℝ) ≤ 4*x by linarith) (show 1 - 4*x + 4*x = (1:ℝ) by ring)
    simp only [smul_eq_mul] at key
    have e : (1 - 4*x) * 0 + 4*x * (1/4:ℝ) = x := by ring
    rw [e] at key
    nlinarith [mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℝ) ≤ 1 - 4*x),
      mul_le_mul_of_nonneg_left h14 (by linarith : (0:ℝ) ≤ 4*x)]
  · have key := hc.2 (show (1/4:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by norm_num, le_refl _⟩)
      (show (0:ℝ) ≤ 1 - (x - 1/4)*(4/3) by linarith) (show (0:ℝ) ≤ (x - 1/4)*(4/3) by linarith)
      (show 1 - (x - 1/4)*(4/3) + (x - 1/4)*(4/3) = (1:ℝ) by ring)
    simp only [smul_eq_mul] at key
    have e : (1 - (x - 1/4)*(4/3)) * (1/4) + (x - 1/4)*(4/3) * (1:ℝ) = x := by ring
    rw [e] at key
    nlinarith [mul_le_mul_of_nonneg_left h14 (by linarith : (0:ℝ) ≤ 1 - (x - 1/4)*(4/3)),
      mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ (x - 1/4)*(4/3))]

/-- the set of X1's reduction -/
def UPSset (a b : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ w c ≤ a ∧ w (1 - c) ≤ b

theorem endpoints_in : UPSset 0 1 ∧ UPSset 1 0 := by
  refine ⟨⟨le_refl _, by norm_num, by norm_num, le_refl _, 0, le_refl _, by norm_num, ?_, ?_⟩,
          ⟨by norm_num, le_refl _, le_refl _, by norm_num, 1, by norm_num, le_refl _, ?_, ?_⟩⟩ <;> norm_num [w]

theorem w_le_half_iff (c : ℝ) : w c ≤ 1/2 ↔ c ≤ 3/8 := by
  unfold w; constructor <;> intro h <;> split_ifs at * <;> linarith

theorem midpoint_not_in : ¬ UPSset (1/2) (1/2) := by
  rintro ⟨-, -, -, -, c, -, -, h1, h2⟩
  rw [w_le_half_iff] at h1 h2
  linarith

end K1B3a

#print axioms K1B3a.midpoint_not_in
#print axioms K1B3a.endpoints_in
#print axioms K1B3a.wbar_least
#print axioms K1B3a.w_concave
#print axioms K1B3a.w_convex
#print axioms K1B3a.w_eq_wbar
