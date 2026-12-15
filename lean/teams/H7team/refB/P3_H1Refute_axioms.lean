/-
H7team / P3 : refutation of the strong form of J07-H1 (WRA <-> h <= phi_u) by an explicit 3-outcome lottery.

Setting (frozen statement, J07/hard-conjectures.md H1):
  * I = [0, 6];  u : ℝ → ℝ continuous, strictly increasing; here u is piecewise linear with nodes 0, 1, 5, 6,
    u(0)=0, u(1)=1, u(5)=13, u(6)=19 (slopes 1, 3, 6), written as the max of its three lines.
  * h : [0,1] → [0,1] increasing, h 0 = 0, h 1 = 1.
  * binary bound: h p ≤ phi_u(p) for all p, where phi_u(p) = inf_{y<x in I} (u(y+p(x-y)) - u y)/(u x - u y);
    equivalently h p ≤ (u(y+p(x-y)) - u y)/(u x - u y) for every pair y < x in I (for p in (0,1); p = 0, 1 trivial).
  * RDU (survival convention): V(X) = Σ_i [h(P(X ≥ x_i)) - h(P(X > x_i))] u(x_i).
We exhibit h (a step function) satisfying the binary bound, and X = 0 w.p. 4/5, 4 w.p. 1/10, 6 w.p. 1/10
(so E X = 1), with V(X) > u(E X).  Hence "binary WRA (h ≤ phi_u)" does not imply WRA.
-/
import Mathlib

noncomputable section

namespace H1Refute

/-- the utility: piecewise linear, nodes 0,1,5,6, slopes 1,3,6 -/
def u (t : ℝ) : ℝ := max (max t (3 * t - 2)) (6 * t - 17)

lemma u_ge (t : ℝ) : t ≤ u t ∧ 3 * t - 2 ≤ u t ∧ 6 * t - 17 ≤ u t := by
  unfold u
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_max_right _ _

lemma u_cases (t : ℝ) :
    (u t = t ∧ t ≤ 1) ∨ (u t = 3 * t - 2 ∧ 1 ≤ t ∧ t ≤ 5) ∨ (u t = 6 * t - 17 ∧ 5 ≤ t) := by
  unfold u
  rcases le_total t 1 with h1 | h1
  · have e1 : max t (3 * t - 2) = t := max_eq_left (by linarith)
    left
    refine ⟨?_, h1⟩
    rw [e1, max_eq_left (by linarith)]
  · have e1 : max t (3 * t - 2) = 3 * t - 2 := max_eq_right (by linarith)
    rcases le_total t 5 with h5 | h5
    · right; left
      refine ⟨?_, h1, h5⟩
      rw [e1, max_eq_left (by linarith)]
    · right; right
      refine ⟨?_, h5⟩
      rw [e1, max_eq_right (by linarith)]

lemma u_strictMono : StrictMono u := by
  intro a b hab
  rcases u_cases a with ⟨ha, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _⟩ <;>
  rcases u_cases b with ⟨hb, _⟩ | ⟨hb, _, _⟩ | ⟨hb, _⟩ <;>
  · have := u_ge a; have := u_ge b; linarith

lemma u_mono : Monotone u := u_strictMono.monotone

/-- binary bound at level 1/5 with value 1/13 (attained by the pair (0,5)) -/
lemma bin_fifth (y x : ℝ) (_hy : 0 ≤ y) (_hyx : y ≤ x) (_hx : x ≤ 6) :
    (1 / 13) * (u x - u y) ≤ u (y + (1 / 5) * (x - y)) - u y := by
  have hm := u_ge (y + (1 / 5) * (x - y))
  rcases u_cases y with ⟨ha, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _⟩ <;>
  rcases u_cases x with ⟨hb, _⟩ | ⟨hb, _, _⟩ | ⟨hb, _⟩ <;>
  · rw [ha, hb]; linarith [hm.1, hm.2.1, hm.2.2]

/-- binary bound at level 1/10 with value 5/167 (attained by the pair (4/9, 6)) -/
lemma bin_tenth (y x : ℝ) (_hy : 0 ≤ y) (_hyx : y ≤ x) (_hx : x ≤ 6) :
    (5 / 167) * (u x - u y) ≤ u (y + (1 / 10) * (x - y)) - u y := by
  have hm := u_ge (y + (1 / 10) * (x - y))
  rcases u_cases y with ⟨ha, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _⟩ <;>
  rcases u_cases x with ⟨hb, _⟩ | ⟨hb, _, _⟩ | ⟨hb, _⟩ <;>
  · rw [ha, hb]; linarith [hm.1, hm.2.1, hm.2.2]

/-- the probability weighting: a step function below phi_u -/
def h (p : ℝ) : ℝ :=
  if p < 1 / 10 then 0 else if p < 1 / 5 then 5 / 167 else if p < 1 then 1 / 13 else 1

lemma h_mono_on : MonotoneOn h (Set.Icc 0 1) := by
  intro a _ b _ hab
  unfold h
  split_ifs <;> linarith

lemma h_zero : h 0 = 0 := by unfold h; norm_num
lemma h_one : h 1 = 1 := by unfold h; norm_num

/-- the binary bound h p ≤ (u(y+p(x-y)) - u y)/(u x - u y) for every pair y < x in [0,6], p in [0,1] -/
theorem binary_bound (y x p : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 6) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    h p ≤ (u (y + p * (x - y)) - u y) / (u x - u y) := by
  have hd : 0 < u x - u y := sub_pos.mpr (u_strictMono hyx)
  rw [le_div_iff₀ hd]
  have hxy : 0 ≤ x - y := by linarith
  unfold h
  split_ifs with h1 h2 h3
  · -- p < 1/10 : h = 0
    have : u y ≤ u (y + p * (x - y)) := u_mono (by nlinarith)
    linarith
  · -- 1/10 ≤ p < 1/5
    have hb := bin_tenth y x hy hyx.le hx
    have : u (y + (1 / 10) * (x - y)) ≤ u (y + p * (x - y)) := u_mono (by nlinarith)
    linarith
  · -- 1/5 ≤ p < 1
    have hb := bin_fifth y x hy hyx.le hx
    have : u (y + (1 / 5) * (x - y)) ≤ u (y + p * (x - y)) := u_mono (by nlinarith)
    linarith
  · -- p = 1
    have hp : p = 1 := le_antisymm hp1 (not_lt.mp h3)
    subst hp
    ring_nf
    linarith

/-- the lottery X = 0 w.p. 4/5, 4 w.p. 1/10, 6 w.p. 1/10; survival levels P(X ≥ 0)=1, P(X ≥ 4)=1/5,
P(X ≥ 6)=1/10, P(X > 6)=0.  RDU value by the frozen formula. -/
def V : ℝ := (h 1 - h (1 / 5)) * u 0 + (h (1 / 5) - h (1 / 10)) * u 4 + (h (1 / 10) - h 0) * u 6

def EX : ℝ := (4 / 5) * 0 + (1 / 10) * 4 + (1 / 10) * 6

theorem EX_eq : EX = 1 := by unfold EX; norm_num

theorem V_eq : V = 2255 / 2171 := by
  unfold V h u
  norm_num

/-- MAIN: binary WRA holds for h (h ≤ phi_u) but V(X) > u(E X): the strong form of H1 fails. -/
theorem strong_form_fails :
    MonotoneOn h (Set.Icc 0 1) ∧ h 0 = 0 ∧ h 1 = 1 ∧
    (∀ y x p : ℝ, 0 ≤ y → y < x → x ≤ 6 → 0 ≤ p → p ≤ 1 →
        h p ≤ (u (y + p * (x - y)) - u y) / (u x - u y)) ∧
    V > u EX := by
  refine ⟨h_mono_on, h_zero, h_one, binary_bound, ?_⟩
  rw [V_eq, EX_eq]
  unfold u
  norm_num

end H1Refute

#print axioms H1Refute.strong_form_fails
#print axioms H1Refute.binary_bound
#print axioms H1Refute.V_eq
