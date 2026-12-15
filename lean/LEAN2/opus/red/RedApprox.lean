/-
eq:ups:red (opus/red): uniform approximation of a continuous cavex weighting function by strictly
increasing, strictly cavex ones, without derivatives:
  `wEps w p0 ε = (1-ε) w + ε v`,  `v(s) = (s + (s-p0)^3 + p0^3) / (1 + (1-p0)^3 + p0^3)`.
`v` is a strictly increasing weighting function, strictly concave on `[0,p0]` and strictly convex
on `[p0,1]`; hence so is `wEps` for `0 < ε < 1`, and `|wEps - w| ≤ ε` on `[0,1]`.
(This replaces the smoothing lemma of the proofs file: the nested realisation in RedMax needs no
derivatives.)
-/
import RedBase

open Set

namespace EqUpsRedOpus
open EqBase

noncomputable def vZ (p0 : ℝ) : ℝ := 1 + (1 - p0) ^ 3 + p0 ^ 3

noncomputable def vfun (p0 s : ℝ) : ℝ := (s + (s - p0) ^ 3 + p0 ^ 3) / vZ p0

noncomputable def wEps (w : ℝ → ℝ) (p0 ε : ℝ) (s : ℝ) : ℝ := (1 - ε) * w s + ε * vfun p0 s

section
variable {p0 : ℝ}

lemma vZ_pos (hp0 : p0 ∈ Icc (0:ℝ) 1) : 0 < vZ p0 := by
  unfold vZ
  have h1 : 0 ≤ (1 - p0) ^ 3 := pow_nonneg (by linarith [hp0.2]) 3
  have h2 : 0 ≤ p0 ^ 3 := pow_nonneg hp0.1 3
  linarith

lemma vfun_zero (hp0 : p0 ∈ Icc (0:ℝ) 1) : vfun p0 0 = 0 := by
  unfold vfun; rw [div_eq_zero_iff]; left; ring

lemma vfun_one (hp0 : p0 ∈ Icc (0:ℝ) 1) : vfun p0 1 = 1 := by
  unfold vfun
  rw [div_eq_one_iff_eq (vZ_pos hp0).ne']
  unfold vZ; ring

lemma vfun_strictMono (hp0 : p0 ∈ Icc (0:ℝ) 1) : StrictMono (vfun p0) := by
  intro x y hxy
  unfold vfun
  refine (div_lt_div_iff_of_pos_right (vZ_pos hp0)).2 ?_
  have h3 : (x - p0) ^ 3 < (y - p0) ^ 3 :=
    (Odd.strictMono_pow (by decide : Odd 3)) (by linarith : x - p0 < y - p0)
  linarith

lemma vfun_mem (hp0 : p0 ∈ Icc (0:ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    vfun p0 s ∈ Icc (0:ℝ) 1 := by
  constructor
  · rw [← vfun_zero hp0]; exact (vfun_strictMono hp0).monotone hs.1
  · rw [← vfun_one hp0]; exact (vfun_strictMono hp0).monotone hs.2

lemma cube_concave {x y a b : ℝ} (hx : x ≤ p0) (hy : y ≤ p0) (hxy : x ≠ y) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) :
    a * (x - p0) ^ 3 + b * (y - p0) ^ 3 < (a * x + b * y - p0) ^ 3 := by
  have h := (strictConvexOn_pow (n := 3) (by norm_num)).2 (show p0 - x ∈ Ici (0:ℝ) from by
      simp only [mem_Ici]; linarith) (show p0 - y ∈ Ici (0:ℝ) from by simp only [mem_Ici]; linarith)
    (by intro h; apply hxy; linarith) ha hb hab
  simp only [smul_eq_mul] at h
  have e : a * (p0 - x) + b * (p0 - y) = p0 - (a * x + b * y) := by linear_combination p0 * hab
  rw [e] at h
  calc a * (x - p0) ^ 3 + b * (y - p0) ^ 3 = -(a * (p0 - x) ^ 3 + b * (p0 - y) ^ 3) := by ring
    _ < -(p0 - (a * x + b * y)) ^ 3 := by linarith
    _ = (a * x + b * y - p0) ^ 3 := by ring

lemma cube_convex {x y a b : ℝ} (hx : p0 ≤ x) (hy : p0 ≤ y) (hxy : x ≠ y) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) :
    (a * x + b * y - p0) ^ 3 < a * (x - p0) ^ 3 + b * (y - p0) ^ 3 := by
  have h := (strictConvexOn_pow (n := 3) (by norm_num)).2 (show x - p0 ∈ Ici (0:ℝ) from by
      simp only [mem_Ici]; linarith) (show y - p0 ∈ Ici (0:ℝ) from by simp only [mem_Ici]; linarith)
    (by intro h; apply hxy; linarith) ha hb hab
  simp only [smul_eq_mul] at h
  have e : a * (x - p0) + b * (y - p0) = a * x + b * y - p0 := by linear_combination (-p0) * hab
  rw [e] at h
  exact h

lemma vfun_comb (a b x y : ℝ) (hab : a + b = 1) :
    a * vfun p0 x + b * vfun p0 y =
      (a * x + b * y + (a * (x - p0) ^ 3 + b * (y - p0) ^ 3) + p0 ^ 3) / vZ p0 := by
  unfold vfun
  obtain rfl : b = 1 - a := by linarith
  ring

lemma vfun_strictConcave (hp0 : p0 ∈ Icc (0:ℝ) 1) : StrictConcaveOn ℝ (Icc 0 p0) (vfun p0) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [vfun_comb a b x y hab]
  unfold vfun
  refine (div_lt_div_iff_of_pos_right (vZ_pos hp0)).2 ?_
  have := cube_concave hx.2 hy.2 hxy ha hb hab
  linarith

lemma vfun_strictConvex (hp0 : p0 ∈ Icc (0:ℝ) 1) : StrictConvexOn ℝ (Icc p0 1) (vfun p0) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [vfun_comb a b x y hab]
  unfold vfun
  refine (div_lt_div_iff_of_pos_right (vZ_pos hp0)).2 ?_
  have := cube_convex hx.1 hy.1 hxy ha hb hab
  linarith

end

section
variable {w : ℝ → ℝ} {p0 ε : ℝ}

lemma wEps_strictMono (hw : IsWeight w) (hp0 : p0 ∈ Icc (0:ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) :
    StrictMonoOn (wEps w p0 ε) (Icc 0 1) := by
  intro x hx y hy hxy
  unfold wEps
  have h1 : w x ≤ w y := hw.mono hx hy hxy.le
  have h2 := vfun_strictMono hp0 hxy
  nlinarith

lemma wEps_strictConcave (hp0 : p0 ∈ Icc (0:ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hc : ConcaveOn ℝ (Icc 0 p0) w) : StrictConcaveOn ℝ (Icc 0 p0) (wEps w p0 ε) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 := hc.2 hx hy ha.le hb.le hab
  have h2 := (vfun_strictConcave hp0).2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h1 h2
  unfold wEps
  nlinarith

lemma wEps_strictConvex (hp0 : p0 ∈ Icc (0:ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hc : ConvexOn ℝ (Icc p0 1) w) : StrictConvexOn ℝ (Icc p0 1) (wEps w p0 ε) := by
  refine ⟨convex_Icc _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 := hc.2 hx hy ha.le hb.le hab
  have h2 := (vfun_strictConvex hp0).2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h1 h2
  unfold wEps
  nlinarith

lemma wEps_cont (hp0 : p0 ∈ Icc (0:ℝ) 1) (hc : ContinuousOn w (Icc 0 1)) :
    ContinuousOn (wEps w p0 ε) (Icc 0 1) := by
  unfold wEps vfun
  refine (continuousOn_const.mul hc).add (continuousOn_const.mul ?_)
  refine ContinuousOn.div_const ?_ _
  fun_prop

lemma wEps_weight (hw : IsWeight w) (hp0 : p0 ∈ Icc (0:ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) :
    IsWeight (wEps w p0 ε) :=
  ⟨(wEps_strictMono hw hp0 hε hε1).monotoneOn,
    by unfold wEps; rw [hw.zero, vfun_zero hp0]; ring,
    by unfold wEps; rw [hw.one, vfun_one hp0]; ring⟩

lemma wEps_close (hw : IsWeight w) (hp0 : p0 ∈ Icc (0:ℝ) 1) (hε : 0 ≤ ε) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : w s - ε ≤ wEps w p0 ε s ∧ wEps w p0 ε s ≤ w s + ε := by
  have hv := vfun_mem hp0 hs
  have hws := weight_mem hw hs
  unfold wEps
  constructor <;> nlinarith [hv.1, hv.2, hws.1, hws.2]

end

end EqUpsRedOpus
