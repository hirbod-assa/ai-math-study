/-
ins:thm:no (b), the utility of the reworded statement (claims/ins.tex l.62, text of 11 Dec):
"with u(y) = -y^{-7}/7 + K (power utility, relative risk aversion 8) for y >= 0.46, with a constant
K large enough for the extension below to stay nonnegative (...), extended below 0.46 to a C^2
strictly concave, strictly decreasing-risk-aversion function R_+ -> R_+".

The wave-4 refutation (codex2/C/ins_thm_no.lean: no map into [0,inf) equals -y^{-7}/7 on
[0.46,inf)) concerned the OLD wording without "+ K"; it does not apply to this text.
This file checks that the reworded hypothesis is satisfiable: `extension_exists` gives
u, u', u'' : R -> R and K with
  * u y = -1/(7 y^7) + K for y >= 23/50 (= 0.46), u' = 1/y^8, u'' = -8/y^9 there;
  * HasDerivAt u (u' y) y and HasDerivAt u' (u'' y) y for every y > -23/50 (an open set
    containing R_+), u'' continuous there: u is C^2 on a neighbourhood of [0,inf);
  * u' > 0 and u'' < 0 there (strictly increasing, strictly concave);
  * A = -u''/u' strictly decreasing on [0,inf) (strictly decreasing absolute risk aversion);
  * u >= 0 on [0,inf).
Construction (different from the proof's ODE with A linear below y0, simpler to verify):
below y0 = 23/50, u'(y) = C (y+y0)^{-16} with C = 2^16 y0^8, so A = 16/(y+y0); values and
first two derivatives match at y0.
Differences: only the utility part of (b) is checked; the optimality claims of (a) and (b)
(the numerics of T_{4/5}, the arcs, z_s, k) are NOT checked.
-/
import Mathlib

open Set Filter Topology

namespace InsNoB

/-- a function defined by two pieces glued at `c`, differentiable at `x` when the pieces match
to first order at `c` -/
lemma hasDerivAt_piece {f g f' g' : ℝ → ℝ} {c x : ℝ}
    (hf : HasDerivAt f (f' x) x) (hg : HasDerivAt g (g' x) x)
    (hval : f c = g c) (hder : f' c = g' c) :
    HasDerivAt (fun y => if c ≤ y then f y else g y) (if c ≤ x then f' x else g' x) x := by
  rcases lt_trichotomy x c with h | h | h
  · have hev : (fun y => if c ≤ y then f y else g y) =ᶠ[𝓝 x] g := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp only [mem_Iio] at hy
      simp [not_le.2 hy]
    rw [if_neg (not_le.2 h)]
    exact hg.congr_of_eventuallyEq hev
  · subst h
    rw [if_pos le_rfl]
    have h1 : HasDerivWithinAt (fun y => if x ≤ y then f y else g y) (f' x) (Ici x) x :=
      hf.hasDerivWithinAt.congr (fun y hy => by simp only [mem_Ici] at hy; simp [hy]) (by simp)
    have h2 : HasDerivWithinAt (fun y => if x ≤ y then f y else g y) (f' x) (Iic x) x := by
      rw [hder]
      refine hg.hasDerivWithinAt.congr (fun y hy => ?_) (by simp [hval])
      simp only [mem_Iic] at hy
      rcases hy.lt_or_eq with h | h
      · simp [not_le.2 h]
      · subst h; simp [hval]
    have := h1.union h2
    rw [Ici_union_Iic, hasDerivWithinAt_univ] at this
    exact this
  · have hev : (fun y => if c ≤ y then f y else g y) =ᶠ[𝓝 x] f := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp only [mem_Ioi] at hy
      simp [hy.le]
    rw [if_pos h.le]
    exact hf.congr_of_eventuallyEq hev

noncomputable section

def y0 : ℝ := 23/50
def C : ℝ := 2^16 * y0^8
def K : ℝ := 1/(7*y0^7) + C/(15*y0^15)
def K1 : ℝ := K - 1/(7*y0^7) + C/(15*(2*y0)^15)

def uR (y : ℝ) : ℝ := K - 1/(7*y^7)
def uL (y : ℝ) : ℝ := K1 - C/(15*(y+y0)^15)
def u1R (y : ℝ) : ℝ := 1/y^8
def u1L (y : ℝ) : ℝ := C/(y+y0)^16
def u2R (y : ℝ) : ℝ := -8/y^9
def u2L (y : ℝ) : ℝ := -16*C/(y+y0)^17

def u (y : ℝ) : ℝ := if y0 ≤ y then uR y else uL y
def u1 (y : ℝ) : ℝ := if y0 ≤ y then u1R y else u1L y
def u2 (y : ℝ) : ℝ := if y0 ≤ y then u2R y else u2L y

lemma y0_pos : 0 < y0 := by norm_num [y0]
lemma C_pos : 0 < C := by unfold C; have := y0_pos; positivity

lemma dR {y : ℝ} (hy : y ≠ 0) : HasDerivAt uR (u1R y) y := by
  have h := ((hasDerivAt_pow 7 y).const_mul 7).inv (by positivity)
  have h2 := (hasDerivAt_const y K).sub (h.const_mul 1)
  unfold uR u1R
  convert h2 using 1
  · funext z; simp [div_eq_mul_inv]
  · field_simp; ring

lemma dL {y : ℝ} (hy : y + y0 ≠ 0) : HasDerivAt uL (u1L y) y := by
  have hb : HasDerivAt (fun z => z + y0) 1 y := (hasDerivAt_id y).add_const y0
  have hp : HasDerivAt (fun z => (z + y0)^15) ((15:ℕ) * (y + y0)^(15-1) * 1) y := hb.pow 15
  have h := (hp.const_mul 15).inv (by simp; exact hy)
  have h2 := (hasDerivAt_const y K1).sub (h.const_mul C)
  unfold uL u1L
  convert h2 using 1
  · funext z; simp [div_eq_mul_inv]
  · field_simp; ring

lemma d1R {y : ℝ} (hy : y ≠ 0) : HasDerivAt u1R (u2R y) y := by
  have h := (hasDerivAt_pow 8 y).inv (by positivity)
  unfold u1R u2R
  convert h.const_mul 1 using 1
  · funext z; simp
  · field_simp; ring

lemma d1L {y : ℝ} (hy : y + y0 ≠ 0) : HasDerivAt u1L (u2L y) y := by
  have hb : HasDerivAt (fun z => z + y0) 1 y := (hasDerivAt_id y).add_const y0
  have hp : HasDerivAt (fun z => (z + y0)^16) ((16:ℕ) * (y + y0)^(16-1) * 1) y := hb.pow 16
  have h := hp.inv (by simp; exact hy)
  unfold u1L u2L
  convert h.const_mul C using 1
  · funext z; simp [div_eq_mul_inv]
  · field_simp; ring

lemma match0 : uR y0 = uL y0 := by
  unfold uR uL K1; have : y0 + y0 = 2*y0 := by ring
  rw [this]; ring
lemma match1 : u1R y0 = u1L y0 := by unfold u1R u1L C y0; norm_num
lemma match2 : u2R y0 = u2L y0 := by unfold u2R u2L C y0; norm_num

lemma hu {y : ℝ} (hy : -y0 < y) : HasDerivAt u (u1 y) y := by
  have hy' : y + y0 ≠ 0 := by linarith
  rcases lt_or_ge y y0 with h | h
  · have hg := dL hy'
    by_cases h0 : y = 0
    · -- uR is not differentiable at 0, but u = uL near y < y0
      have hev : u =ᶠ[𝓝 y] uL := by
        filter_upwards [Iio_mem_nhds h] with z hz
        simp only [mem_Iio] at hz
        simp [u, not_le.2 hz]
      have : u1 y = u1L y := by simp [u1, not_le.2 h]
      rw [this]; exact hg.congr_of_eventuallyEq hev
    · exact hasDerivAt_piece (dR h0) hg match0 match1
  · exact hasDerivAt_piece (dR (by linarith [y0_pos])) (dL hy') match0 match1

lemma hu1 {y : ℝ} (hy : -y0 < y) : HasDerivAt u1 (u2 y) y := by
  have hy' : y + y0 ≠ 0 := by linarith
  rcases lt_or_ge y y0 with h | h
  · have hg := d1L hy'
    by_cases h0 : y = 0
    · have hev : u1 =ᶠ[𝓝 y] u1L := by
        filter_upwards [Iio_mem_nhds h] with z hz
        simp only [mem_Iio] at hz
        simp [u1, not_le.2 hz]
      have : u2 y = u2L y := by simp [u2, not_le.2 h]
      rw [this]; exact hg.congr_of_eventuallyEq hev
    · exact hasDerivAt_piece (d1R h0) hg match1 match2
  · exact hasDerivAt_piece (d1R (by linarith [y0_pos])) (d1L hy') match1 match2

lemma u2_cont : ContinuousOn u2 (Ioi (-y0)) := by
  intro y hy
  simp only [mem_Ioi] at hy
  have hy' : y + y0 ≠ 0 := by linarith
  have hL : ContinuousAt u2L y := by
    unfold u2L; exact continuousAt_const.div (by fun_prop) (pow_ne_zero _ hy')
  rcases lt_trichotomy y y0 with h | h | h
  · have hev : u2 =ᶠ[𝓝 y] u2L := by
      filter_upwards [Iio_mem_nhds h] with z hz
      simp only [mem_Iio] at hz; simp [u2, not_le.2 hz]
    exact (hL.congr hev.symm).continuousWithinAt
  · subst h
    have hR : ContinuousAt u2R y0 := by
      unfold u2R; exact continuousAt_const.div (by fun_prop) (pow_ne_zero _ y0_pos.ne')
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousWithinAt u2 (Ici y0) y0 :=
      hR.continuousWithinAt.congr (fun z hz => by simp only [mem_Ici] at hz; simp [u2, hz])
        (by simp [u2])
    have h2 : ContinuousWithinAt u2 (Iic y0) y0 := by
      refine hL.continuousWithinAt.congr (fun z hz => ?_) (by simp [u2, match2])
      simp only [mem_Iic] at hz
      rcases hz.lt_or_eq with h | h
      · simp [u2, not_le.2 h]
      · subst h; simp [u2, match2]
    have := h1.union h2
    rwa [Ici_union_Iic, continuousWithinAt_univ] at this
  · have hR : ContinuousAt u2R y := by
      unfold u2R; exact continuousAt_const.div (by fun_prop) (pow_ne_zero _ (by linarith [y0_pos]))
    have hev : u2 =ᶠ[𝓝 y] u2R := by
      filter_upwards [Ioi_mem_nhds h] with z hz
      simp only [mem_Ioi] at hz; simp [u2, hz.le]
    exact (hR.congr hev.symm).continuousWithinAt

lemma u1_pos {y : ℝ} (hy : -y0 < y) : 0 < u1 y := by
  have := C_pos
  unfold u1 u1R u1L
  split_ifs with h
  · have : 0 < y := lt_of_lt_of_le y0_pos h; positivity
  · have : 0 < y + y0 := by linarith
    positivity

lemma u2_neg {y : ℝ} (hy : -y0 < y) : u2 y < 0 := by
  have := C_pos
  unfold u2 u2R u2L
  split_ifs with h
  · have : 0 < y := lt_of_lt_of_le y0_pos h
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  · have : 0 < y + y0 := by linarith
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

lemma A_eq {y : ℝ} (hy : -y0 < y) : -u2 y / u1 y = if y0 ≤ y then 8/y else 16/(y+y0) := by
  have := C_pos
  unfold u2 u1 u2R u2L u1R u1L
  split_ifs with h
  · have : 0 < y := lt_of_lt_of_le y0_pos h
    field_simp
  · have : 0 < y + y0 := by linarith
    field_simp

lemma A_strictAnti : StrictAntiOn (fun y => -u2 y / u1 y) (Ici 0) := by
  have hy0 := y0_pos
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  simp only
  rw [A_eq (by linarith), A_eq (by linarith)]
  split_ifs with h1 h2 h2
  · exact div_lt_div_of_pos_left (by norm_num) (by linarith) hxy
  · -- x < y0 ≤ y : 8/y ≤ 8/y0 < 16/(x+y0)
    have e1 : 8 / y ≤ 8 / y0 := div_le_div_of_nonneg_left (by norm_num) hy0 h1
    have e2 : 8 / y0 < 16 / (x + y0) := by
      rw [div_lt_div_iff₀ hy0 (by linarith)]; push Not at h2; nlinarith
    linarith
  · exact absurd (h2.trans hxy.le) h1
  · exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

lemma u_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ u y := by
  have hy0 := y0_pos
  have hmono : MonotoneOn u (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z hz => (hu (show -y0 < z by simp only [mem_Ici] at hz; linarith)).continuousAt.continuousWithinAt)
      (fun z hz => (hu (show -y0 < z by rw [interior_Ici] at hz; simp only [mem_Ioi] at hz; linarith)).differentiableAt.differentiableWithinAt)
      (fun z hz => ?_)
    rw [interior_Ici] at hz; simp only [mem_Ioi] at hz
    rw [(hu (show -y0 < z by linarith)).deriv]
    exact (u1_pos (by linarith)).le
  have h0 : u 0 = C/(15*(2*y0)^15) := by
    have : ¬ y0 ≤ 0 := not_le.2 hy0
    simp only [u, this, if_false, uL, K1, K, zero_add]
    ring
  have : 0 < u 0 := by rw [h0]; have := C_pos; positivity
  linarith [hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy]

/-- the reworded hypothesis of ins:thm:no (b) is satisfiable -/
theorem extension_exists :
    ∃ (v v1 v2 : ℝ → ℝ) (Kc : ℝ),
      (∀ y, 23/50 ≤ y → v y = -1/(7*y^7) + Kc ∧ v1 y = 1/y^8 ∧ v2 y = -8/y^9) ∧
      (∀ y, -(23/50) < y → HasDerivAt v (v1 y) y ∧ HasDerivAt v1 (v2 y) y ∧
        0 < v1 y ∧ v2 y < 0) ∧
      ContinuousOn v2 (Ioi (-(23/50))) ∧
      StrictAntiOn (fun y => -v2 y / v1 y) (Ici 0) ∧
      (∀ y, 0 ≤ y → 0 ≤ v y) := by
  refine ⟨u, u1, u2, K, fun y hy => ?_, fun y hy => ?_, ?_, A_strictAnti, fun y hy => u_nonneg hy⟩
  · have h : y0 ≤ y := by unfold y0; exact hy
    simp only [u, u1, u2, h, if_true, uR, u1R, u2R]
    refine ⟨?_, ?_, ?_⟩ <;> first | ring | rfl | trivial
  · have h : -y0 < y := by unfold y0; exact hy
    exact ⟨hu h, hu1 h, u1_pos h, u2_neg h⟩
  · have : Ioi (-(23/50:ℝ)) = Ioi (-y0) := by unfold y0; rfl
    rw [this]; exact u2_cont

end

end InsNoB

#print axioms InsNoB.extension_exists
