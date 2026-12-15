/-
K1 (H12 team), 7 Dec 2026.  Item B1: the finite facts of H12/X1/X1_T3_W3_note.tex.
w  = piecewise-linear through (0,0),(2/5,7/10),(3/5,4/5),(4/5,17/20),(1,1);
wbar = piecewise-linear through (0,0),(2/5,7/10),(1,1).
Checked: node values, slopes 7/4,1/2,1/4,3/4, strict monotonicity, concavity of w on [0,3/5], convexity on [3/5,1],
wbar is the least concave majorant of w on [0,1] (= concave envelope), w = wbar on [0,3/5], w < wbar on (3/5,1),
w not affine on [0,3/5], and the arithmetic of the equilibrium: rho(Y1) = 9/10 = wbar(4/5), rho(Y2) = 7/20 = wbar(1/5),
E Y1 = 4/5, E Y2 = 1/5, t = 2/3, p* = 3/5.
Hand step NOT in Lean: rho_w(c + d 1_E) = c w(1) + d w(P(E)) (Choquet integral of a two-level law); measure theory not used.
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

namespace K1B1

noncomputable def w (x : ℝ) : ℝ :=
  if x ≤ 2/5 then 7/4 * x
  else if x ≤ 3/5 then 7/10 + 1/2 * (x - 2/5)
  else if x ≤ 4/5 then 4/5 + 1/4 * (x - 3/5)
  else 17/20 + 3/4 * (x - 4/5)

noncomputable def wbar (x : ℝ) : ℝ :=
  if x ≤ 2/5 then 7/4 * x else 7/10 + 1/2 * (x - 2/5)

theorem w_nodes : w 0 = 0 ∧ w (2/5) = 7/10 ∧ w (3/5) = 4/5 ∧ w (4/5) = 17/20 ∧ w 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [w]

/-- adjacent pieces agree at the nodes (w is continuous) -/
theorem pieces_agree :
    (7/4 : ℝ) * (2/5) = 7/10 + 1/2 * (2/5 - 2/5) ∧
    (7/10 : ℝ) + 1/2 * (3/5 - 2/5) = 4/5 + 1/4 * (3/5 - 3/5) ∧
    (4/5 : ℝ) + 1/4 * (4/5 - 3/5) = 17/20 + 3/4 * (4/5 - 4/5) ∧
    (17/20 : ℝ) + 3/4 * (1 - 4/5) = 1 := by norm_num

theorem slopes :
    ((7/10 : ℝ) - 0) / (2/5 - 0) = 7/4 ∧ ((4/5 : ℝ) - 7/10) / (3/5 - 2/5) = 1/2 ∧
    ((17/20 : ℝ) - 4/5) / (4/5 - 3/5) = 1/4 ∧ ((1 : ℝ) - 17/20) / (1 - 4/5) = 3/4 := by norm_num

theorem w_strictMono : StrictMono w := by
  intro x y hxy
  unfold w
  split_ifs <;> linarith

/-- on [0,3/5], w is the minimum of two affine functions -/
theorem w_eq_min (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (3/5)) : w x = min (7/4 * x + 0) (1/2 * x + 1/2) := by
  obtain ⟨h0, h1⟩ := hx
  unfold w
  rw [min_def]
  split_ifs <;> linarith

/-- on [3/5,1], w is the maximum of two affine functions -/
theorem w_eq_max (x : ℝ) (hx : x ∈ Set.Icc (3/5 : ℝ) 1) : w x = max (1/4 * x + 13/20) (3/4 * x + 1/4) := by
  obtain ⟨h0, h1⟩ := hx
  unfold w
  rw [max_def]
  split_ifs <;> linarith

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

theorem w_concave : ConcaveOn ℝ (Set.Icc (0:ℝ) (3/5)) w :=
  concaveOn_min_affine (convex_Icc _ _) w _ _ _ _ w_eq_min

theorem w_convex : ConvexOn ℝ (Set.Icc (3/5:ℝ) 1) w :=
  convexOn_max_affine (convex_Icc _ _) w _ _ _ _ w_eq_max

theorem wbar_eq_min (x : ℝ) : wbar x = min (7/4 * x + 0) (1/2 * x + 1/2) := by
  unfold wbar
  rw [min_def]
  split_ifs <;> linarith

theorem wbar_concave : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) wbar :=
  concaveOn_min_affine (convex_Icc _ _) wbar _ _ _ _ (fun x _ => wbar_eq_min x)

theorem w_eq_wbar (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (3/5)) : w x = wbar x := by
  rw [w_eq_min x hx, wbar_eq_min]

theorem w_lt_wbar (x : ℝ) (h0 : 3/5 < x) (h1 : x < 1) : w x < wbar x := by
  unfold w wbar
  split_ifs <;> linarith

theorem w_le_wbar (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : w x ≤ wbar x := by
  by_cases h : x ≤ 3/5
  · exact le_of_eq (w_eq_wbar x ⟨hx.1, h⟩)
  · rcases lt_or_eq_of_le hx.2 with h1 | h1
    · exact le_of_lt (w_lt_wbar x (by linarith) h1)
    · subst h1; norm_num [w, wbar]

/-- wbar is below every concave majorant of w on [0,1]: with the two facts above, wbar is the concave envelope. -/
theorem wbar_least (h : ℝ → ℝ) (hc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) h)
    (hw : ∀ x ∈ Set.Icc (0:ℝ) 1, w x ≤ h x) : ∀ x ∈ Set.Icc (0:ℝ) 1, wbar x ≤ h x := by
  intro x hx
  obtain ⟨hx0, hx1⟩ := hx
  have h0 : (0:ℝ) ≤ h 0 := by
    have := hw 0 ⟨le_refl _, by norm_num⟩; norm_num [w] at this; linarith
  have h25 : (7/10:ℝ) ≤ h (2/5) := by
    have := hw (2/5) ⟨by norm_num, by norm_num⟩; norm_num [w] at this; linarith
  have h1 : (1:ℝ) ≤ h 1 := by have := hw 1 ⟨by norm_num, le_refl _⟩; norm_num [w] at this; linarith
  unfold wbar
  split_ifs with hle
  · -- x = (1-θ)*0 + θ*(2/5), θ = 5x/2
    have key := hc.2 (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_refl _, by norm_num⟩)
      (show (2/5:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (show (0:ℝ) ≤ 1 - 5/2*x by linarith) (show (0:ℝ) ≤ 5/2*x by linarith) (show 1 - 5/2*x + 5/2*x = (1:ℝ) by ring)
    simp only [smul_eq_mul] at key
    have e : (1 - 5/2*x) * 0 + 5/2*x * (2/5:ℝ) = x := by ring
    rw [e] at key
    nlinarith [mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℝ) ≤ 1 - 5/2*x),
      mul_le_mul_of_nonneg_left h25 (by linarith : (0:ℝ) ≤ 5/2*x)]
  · -- x = (1-θ)*(2/5) + θ*1, θ = (x-2/5)*5/3
    have key := hc.2 (show (2/5:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by norm_num, le_refl _⟩)
      (show (0:ℝ) ≤ 1 - (x - 2/5)*(5/3) by linarith) (show (0:ℝ) ≤ (x - 2/5)*(5/3) by linarith)
      (show 1 - (x - 2/5)*(5/3) + (x - 2/5)*(5/3) = (1:ℝ) by ring)
    simp only [smul_eq_mul] at key
    have e : (1 - (x - 2/5)*(5/3)) * (2/5) + (x - 2/5)*(5/3) * (1:ℝ) = x := by ring
    rw [e] at key
    nlinarith [mul_le_mul_of_nonneg_left h25 (by linarith : (0:ℝ) ≤ 1 - (x - 2/5)*(5/3)),
      mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ (x - 2/5)*(5/3))]

theorem w_not_affine : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Icc (0:ℝ) (3/5), w x = a * x + b := by
  rintro ⟨a, b, hab⟩
  have e0 := hab 0 ⟨le_refl _, by norm_num⟩
  have e1 := hab (2/5) ⟨by norm_num, by norm_num⟩
  have e2 := hab (3/5) ⟨by norm_num, le_refl _⟩
  norm_num [w] at e0 e1 e2
  linarith

/-- Choquet value of the two-level law c + d 1_E with P(E) = pE (hand formula, see header) -/
noncomputable def rho2 (c d pE : ℝ) : ℝ := c * w 1 + d * w pE
/-- its mean -/
def mean2 (c d pE : ℝ) : ℝ := c + d * pE

theorem equilibrium_numbers :
    rho2 (1/2) (1/2) (3/5) = 9/10 ∧ wbar (4/5) = 9/10 ∧
    rho2 0 (1/2) (2/5) = 7/20 ∧ wbar (1/5) = 7/20 ∧
    mean2 (1/2) (1/2) (3/5) = 4/5 ∧ mean2 0 (1/2) (2/5) = 1/5 ∧
    (3/5 : ℝ) + 2/5 = 1 ∧
    ((4/5 : ℝ) - 2/5) / (1 - 2/5) = 2/3 ∧ (1/5 : ℝ) / (1 - 2/3) = 3/5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [rho2, mean2, w, wbar]

end K1B1

#print axioms K1B1.w_concave
#print axioms K1B1.w_convex
#print axioms K1B1.wbar_concave
#print axioms K1B1.wbar_least
#print axioms K1B1.w_le_wbar
#print axioms K1B1.w_eq_wbar
#print axioms K1B1.w_lt_wbar
#print axioms K1B1.w_not_affine
#print axioms K1B1.w_strictMono
#print axioms K1B1.equilibrium_numbers
