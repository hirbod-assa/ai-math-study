/-
amb:thm:summand — the exact example hexagon.

Acts have three real coordinates. permMax is the support function
of the convex hull of the six coordinate permutations, since a
linear functional takes the same maximum on a finite set and its
convex hull. hexSupport is h_C for the specified hexagon, tilt is
the document's h_κ, with convexity on all acts checked by direct three-coordinate
algebra. Nonnegativity of the representing priors and the upper
endpoint of the prior interval are outside this first theorem. The theorem for general polytopes and the identification
of the example's individual edges of C-C are not included.
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

noncomputable section

open Set
namespace AmbSummand

def form (a b c x y z : ℝ) : ℝ := a*x + b*y + c*z

def permMax (a b c x y z : ℝ) : ℝ :=
  max (max (form a b c x y z) (form a b c y x z))
    (max (max (form a b c y z x) (form a b c x z y))
      (max (form a b c z x y) (form a b c z y x)))

def top (x y z : ℝ) : ℝ := max x (max y z)
def bot (x y z : ℝ) : ℝ := min x (min y z)

lemma permMax_sorted {a b c x y z : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hxy : y ≤ x) (hyz : z ≤ y) :
    permMax a b c x y z = form a b c x y z := by
  apply le_antisymm
  · simp only [permMax,max_le_iff]
    have h1 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy)
    have h2 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (hyz.trans hxy))
    have h3 := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hyz)
    have h4 := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr (hyz.trans hxy))
    have h5 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hyz)
    have h6 := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hxy)
    unfold form
    exact ⟨⟨le_rfl,by nlinarith only [h1]⟩,
      ⟨⟨by nlinarith only [h1,h4],by nlinarith only [h3]⟩,
        ⟨by nlinarith only [h2,h3],by nlinarith only [h2,h4]⟩⟩⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)

lemma permMax_formula {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (x y z : ℝ) :
    permMax a b c x y z = b*(x+y+z)+(a-b)*top x y z-(b-c)*bot x y z := by
  have swap₁ (x y z : ℝ) : permMax a b c x y z = permMax a b c y x z := by
    simp only [permMax,max_comm,max_left_comm,max_assoc]
  have swap₂ (x y z : ℝ) : permMax a b c x y z = permMax a b c x z y := by
    simp only [permMax,max_comm,max_left_comm,max_assoc]
  have sorted (x y z : ℝ) (hxy : y ≤ x) (hyz : z ≤ y) :
      permMax a b c x y z = b*(x+y+z)+(a-b)*top x y z-(b-c)*bot x y z := by
    rw [permMax_sorted hab hbc hxy hyz]
    simp [top,bot,max_eq_left hyz,max_eq_left hxy,min_eq_right hyz,min_eq_right (hyz.trans hxy),form]
    <;> ring
  rcases le_total y x with hxy | hyx
  · rcases le_total z y with hyz | hzy
    · exact sorted x y z hxy hyz
    · rcases le_total z x with hxz | hzx
      · rw [swap₂ x y z,sorted x z y hxz hzy]
        simp only [top,bot,max_comm y z,min_comm y z]
        ring
      · rw [swap₂ x y z,swap₁ x z y,sorted z x y hzx hxy]
        simp only [top,bot,max_comm,max_left_comm,max_assoc,min_comm,min_left_comm,min_assoc]
        ring
  · rcases le_total z x with hzx | hxz
    · rw [swap₁ x y z,sorted y x z hyx hzx]
      simp only [top,bot,max_comm,max_left_comm,max_assoc,min_comm,min_left_comm,min_assoc]
      ring
    · rcases le_total z y with hzy | hyz
      · rw [swap₁ x y z,swap₂ y x z,sorted y z x hzy hxz]
        simp only [top,bot,max_comm,max_left_comm,max_assoc,min_comm,min_left_comm,min_assoc]
        ring
      · rw [swap₁ x y z,swap₂ y x z,swap₁ y z x,sorted z y x hyz hyx]
        simp only [top,bot,max_comm,max_left_comm,max_assoc,min_comm,min_left_comm,min_assoc]
        ring

abbrev Act := Fin 3 → ℝ

def hexSupport (X : Act) : ℝ := permMax (13/24) (7/24) (1/6) (X 0) (X 1) (X 2)

def tilt (κ : ℝ) (X : Act) : ℝ := ((1+κ)/2)*hexSupport X + ((κ-1)/2)*hexSupport (-X)

def high (κ : ℝ) : ℝ := (17+9*κ)/48
def low (κ : ℝ) : ℝ := (17-9*κ)/48

lemma top_neg (x y z : ℝ) : top (-x) (-y) (-z) = -bot x y z := by simp [top,bot,neg_min]
lemma bot_neg (x y z : ℝ) : bot (-x) (-y) (-z) = -top x y z := by simp [top,bot,neg_max]

lemma tilt_formula (κ : ℝ) (X : Act) :
    tilt κ X = (7/24)*(X 0+X 1+X 2)+(high κ-7/24)*top (X 0) (X 1) (X 2)
      -(7/24-low κ)*bot (X 0) (X 1) (X 2) := by
  unfold tilt hexSupport
  rw [permMax_formula (by norm_num) (by norm_num),permMax_formula (by norm_num) (by norm_num)]
  simp only [Pi.neg_apply,top_neg,bot_neg,high,low]
  ring

lemma tilt_as_permMax {κ : ℝ} (hκ : 1/3 ≤ κ) (X : Act) :
    tilt κ X = permMax (high κ) (7/24) (low κ) (X 0) (X 1) (X 2) := by
  rw [tilt_formula,permMax_formula (by unfold high; linarith) (by unfold low; linarith)]

theorem convex_tilt_iff (κ : ℝ) : ConvexOn ℝ univ (tilt κ) ↔ 1/3 ≤ κ := by
  constructor
  · intro h
    let X : Act := ![0,1,2]
    let Y : Act := ![1,0,2]
    have hmid := h.2 (x := X) (y := Y) (mem_univ _) (mem_univ _)
      (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid
    rw [tilt_formula,tilt_formula κ X,tilt_formula κ Y] at hmid
    norm_num [X,Y,top,bot,high,low,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hmid
    linarith
  · intro hκ
    refine ⟨convex_univ,?_⟩
    intro X _ Y _ r s hr hs _
    simp only [tilt_as_permMax hκ,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    unfold permMax
    simp only [max_le_iff]
    generalize X 0 = x₀, X 1 = x₁, X 2 = x₂
    generalize Y 0 = y₀, Y 1 = y₁, Y 2 = y₂
    have mix (x y z u v w : ℝ) :
        form (high κ) (7/24) (low κ) (r*x+s*u) (r*y+s*v) (r*z+s*w) =
        r * form (high κ) (7/24) (low κ) x y z +
        s * form (high κ) (7/24) (low κ) u v w := by unfold form; ring
    simp only [mix]
    have bounds (x y z : ℝ) :
        form (high κ) (7/24) (low κ) x y z ≤ permMax (high κ) (7/24) (low κ) x y z :=
      (le_max_left _ _).trans (le_max_left _ _)
    repeat' constructor
    all_goals
      apply add_le_add (mul_le_mul_of_nonneg_left ?_ hr) (mul_le_mul_of_nonneg_left ?_ hs)
      · convert bounds _ _ _ using 1 <;> simp only [permMax,max_comm,max_left_comm,max_assoc]
      · convert bounds _ _ _ using 1 <;> simp only [permMax,max_comm,max_left_comm,max_assoc]

end AmbSummand

#print axioms AmbSummand.convex_tilt_iff
