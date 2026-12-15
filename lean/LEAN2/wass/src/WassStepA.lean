/-
# WassStepA — Lemma rmP:wass:A (Step A of part (c)): reduction to `ε = 1`

(a) Statement (APPROACH/proofs/rm.tex, Lemma rmP:wass:A): `f_ε'(p) = k(εp)/p` with
`k(z) = 1 + zW'(z) = w/(1-e^{-w})` (`w = W(z)`); `𝖾(z) = z k'(z)/k(z)` is strictly increasing;
consequently for `ε ≥ 1`, `φ_ε = f_ε ∘ f_1^{-1}` is increasing and convex on the range of `f_1`.
Checked:
* `hasDerivAt_W`: `W'(z) = 1/(1-e^{-W(z)})` (`z > 0`); `one_add_zW`: `1 + zW'(z) = κ(W z)`,
  `κ(w) = w/(1-e^{-w})` (`kap`); `hasDerivAt_fe`: `f_ε'(p) = κ(W(εp))/p`.
* `Nfun_pos`: `N(w) = (e^w-1)^3 - 3w²e^w(e^w-1) + w³e^w(1+e^w) > 0` for `w > 0`.
* `Ef_strictMonoOn`: `E(w) = AB/(wC²)` (the document's `𝖾` written in `w`) is strictly increasing,
  via `d log E/dw = N/(wABC)`.
* `lam_convex`: `x ↦ log κ(W(e^x))` is convex (this is "𝖾 increasing" in integrated form);
  `Rf_mono`: `p ↦ κ(W(εp))/κ(W(p)) = φ_ε'(f_1(p))` is non-decreasing for `ε ≥ 1`.
* `phi_convex`, `phi_mono`: `φ_ε` is convex and non-decreasing on `f_1((0,∞))`.
* `convex_fe_comp`: if `z ↦ f_1(P z)` is convex (`P > 0`), so is `z ↦ f_ε(P z)` for `ε ≥ 1`
  (this is what Step B uses: `Ψ_ε = φ_ε ∘ ψ`).

(b) Lean definitions: `fe ε p = log p + W(εp)` is the document's `f_ε`; `phi ε u =
fe ε (f_1^{-1} u)` with `f_1^{-1}` = `Function.invFunOn (fe 1) (Ioi 0)` is `φ_ε`.

(c) Differences. The positivity of `N` is proved differently: the document expands `N` in a power
series with coefficients `a_n ≥ 0`; here `N(2x) = 8e^{3x} n(x)` with
`n(x) = sinh³x − 3x² sinh x + 2x³ cosh x`, and `n' ≥ 2x³ sinh x > 0`, `n(0) = 0` (`Nfun_eq`,
`nfun_pos`). (The coefficient arithmetic of the document's series is checked separately in
codex2/B/rm_wass_parts.lean, `stepA_coeff_small`, `stepA_coeff_pos`.) The convexity of `φ_ε` is derived
with the Cauchy mean value theorem (`curve_slope`) instead of second derivatives; the content
(`φ_ε'∘f_1 = k(εp)/k(p)` non-decreasing because `𝖾` increases) is the document's.
-/
import WassExp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Real Set Filter
open scoped Topology

namespace WassStepA

open WassExp

lemma W_pos {z : ℝ} (hz : 0 < z) : 0 < W z := by
  rcases (W_nonneg z).lt_or_eq with h | h
  · exact h
  · have := gW_W hz.le; rw [← h, gW_zero] at this; linarith

lemma W_contAt {z : ℝ} (hz : 0 < z) : ContinuousAt W z := by
  apply continuousAt_of_monotoneOn_of_image_mem_nhds (s := univ) (W_mono.monotoneOn _)
    univ_mem
  have hsub : Ici (0:ℝ) ⊆ W '' univ := fun w hw => ⟨gW w, mem_univ _, W_gW hw⟩
  exact mem_of_superset (Ici_mem_nhds (W_pos hz)) hsub

lemma hasDerivAt_gW (w : ℝ) : HasDerivAt gW (1 - exp (-w)) w := by
  have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 w := (hasDerivAt_id w).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ => exp (-x)) (exp (-w) * (-1)) w := (hasDerivAt_neg w).exp
  exact (h1.add h2).congr_deriv (by ring)

/-- `W'(z) = 1/(1 - e^{-W(z)})` for `z > 0`. -/
lemma hasDerivAt_W {z : ℝ} (hz : 0 < z) : HasDerivAt W (1 - exp (-W z))⁻¹ z := by
  have hW := W_pos hz
  apply HasDerivAt.of_local_left_inverse (W_contAt hz) (hasDerivAt_gW (W z))
  · have : exp (-W z) < 1 := by rw [exp_lt_one_iff]; linarith
    linarith
  · filter_upwards [Ioi_mem_nhds hz] with y hy using gW_W (le_of_lt hy)

/-- `κ(w) = w/(1-e^{-w})`; for `z > 0`, `1 + z W'(z) = κ(W z)`. -/
noncomputable def kap (w : ℝ) : ℝ := w / (1 - exp (-w))

lemma kap_pos {w : ℝ} (hw : 0 < w) : 0 < kap w := by
  unfold kap; have : exp (-w) < 1 := by rw [exp_lt_one_iff]; linarith
  exact div_pos hw (by linarith)

lemma one_add_zW {z : ℝ} (hz : 0 < z) : 1 + z * (1 - exp (-W z))⁻¹ = kap (W z) := by
  have hW := W_pos hz
  have h1 : exp (-W z) < 1 := by rw [exp_lt_one_iff]; linarith
  have hg : gW (W z) = z := gW_W hz.le
  unfold kap; unfold gW at hg
  rw [← div_eq_mul_inv]
  field_simp
  linarith

/-- Cauchy mean value: slopes of a parametrised curve increase if `Y'/X'` is monotone. -/
lemma curve_slope {I : Set ℝ} (hI : Convex ℝ I) {X Y X' Y' : ℝ → ℝ}
    (hX : ∀ x ∈ I, HasDerivAt X (X' x) x) (hY : ∀ x ∈ I, HasDerivAt Y (Y' x) x)
    (hpos : ∀ x ∈ I, 0 < X' x) (hmono : MonotoneOn (fun x => Y' x / X' x) I)
    {x1 x2 x3 : ℝ} (h1 : x1 ∈ I) (h3 : x3 ∈ I) (h12 : x1 < x2) (h23 : x2 < x3) :
    (Y x2 - Y x1) / (X x2 - X x1) ≤ (Y x3 - Y x2) / (X x3 - X x2) := by
  have h2 : x2 ∈ I := hI.ordConnected.out h1 h3 ⟨h12.le, h23.le⟩
  have sub : ∀ {a b}, a ∈ I → b ∈ I → Icc a b ⊆ I := fun ha hb => hI.ordConnected.out ha hb
  have key : ∀ {a b}, a ∈ I → b ∈ I → a < b → ∃ c ∈ Ioo a b,
      (Y b - Y a) / (X b - X a) = Y' c / X' c ∧ 0 < X b - X a := by
    intro a b ha hb hab
    have hXc : ContinuousOn X (Icc a b) := fun x hx =>
      (hX x (sub ha hb hx)).continuousAt.continuousWithinAt
    have hYc : ContinuousOn Y (Icc a b) := fun x hx =>
      (hY x (sub ha hb hx)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hce⟩ := exists_ratio_hasDerivAt_eq_ratio_slope X X' hab hXc
      (fun x hx => hX x (sub ha hb (Ioo_subset_Icc_self hx))) Y Y' hYc
      (fun x hx => hY x (sub ha hb (Ioo_subset_Icc_self hx)))
    have hXs : StrictMonoOn X I := strictMonoOn_of_deriv_pos hI
      (fun x hx => (hX x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [(hX x (interior_subset hx)).deriv]; exact hpos x (interior_subset hx))
    have hd : 0 < X b - X a := by have := hXs ha hb hab; linarith
    have hcI : c ∈ I := sub ha hb (Ioo_subset_Icc_self hc)
    refine ⟨c, hc, ?_, hd⟩
    rw [div_eq_div_iff hd.ne' (hpos c hcI).ne']; linarith
  obtain ⟨c1, hc1, e1, -⟩ := key h1 h2 h12
  obtain ⟨c2, hc2, e2, -⟩ := key h2 h3 h23
  rw [e1, e2]
  exact hmono (sub h1 h2 (Ioo_subset_Icc_self hc1)) (sub h2 h3 (Ioo_subset_Icc_self hc2))
    (hc1.2.trans hc2.1).le


/-! ### Positivity of `N` -/

noncomputable def nfun (x : ℝ) : ℝ := sinh x ^ 3 - 3 * x ^ 2 * sinh x + 2 * x ^ 3 * cosh x

lemma nfun_pos {x : ℝ} (hx : 0 < x) : 0 < nfun x := by
  have hmono : StrictMonoOn nfun (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro y _; unfold nfun; fun_prop
    · intro y hy
      rw [interior_Ici] at hy
      have hy0 : 0 < y := hy
      have hd : HasDerivAt nfun (3 * sinh y ^ 2 * cosh y - 6 * y * sinh y + 3 * y ^ 2 * cosh y
          + 2 * y ^ 3 * sinh y) y := by
        unfold nfun
        have h1 := (hasDerivAt_sinh y).pow 3
        have h2 := ((hasDerivAt_pow 2 y).const_mul 3).mul (hasDerivAt_sinh y)
        have h3 := ((hasDerivAt_pow 3 y).const_mul 2).mul (hasDerivAt_cosh y)
        refine ((h1.sub h2).add h3).congr_deriv ?_
        simp; ring
      rw [hd.deriv]
      have hs : 0 < sinh y := sinh_pos_iff.mpr hy0
      have hc : 1 ≤ cosh y := one_le_cosh y
      have h1 : 2 * y * sinh y ≤ sinh y ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (sinh y - y)]
      have h2 : 6 * y * sinh y ≤ 3 * cosh y * (sinh y ^ 2 + y ^ 2) := by
        have : 0 ≤ y * sinh y := by positivity
        nlinarith
      have h3 : 0 < 2 * y ^ 3 * sinh y := by positivity
      nlinarith
  have h0 : nfun 0 = 0 := by simp [nfun]
  have := hmono (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show x ∈ Ici 0 from hx.le) hx
  rwa [h0] at this

noncomputable def Nfun (w : ℝ) : ℝ :=
  (exp w - 1) ^ 3 - 3 * w ^ 2 * exp w * (exp w - 1) + w ^ 3 * exp w * (1 + exp w)

lemma Nfun_eq (x : ℝ) : Nfun (2 * x) = 8 * exp (3 * x) * nfun x := by
  unfold Nfun nfun
  rw [sinh_eq, cosh_eq]
  have e2 : exp (2 * x) = exp x ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have e3 : exp (3 * x) = exp x ^ 3 := by rw [← exp_nat_mul]; ring_nf
  have em : exp (-x) = (exp x)⁻¹ := exp_neg x
  rw [e2, e3, em]
  have hx : exp x ≠ 0 := (exp_pos x).ne'
  field_simp
  ring

lemma Nfun_pos {w : ℝ} (hw : 0 < w) : 0 < Nfun w := by
  have h := Nfun_eq (w / 2)
  rw [show 2 * (w / 2) = w by ring] at h
  rw [h]; have := nfun_pos (show 0 < w / 2 by positivity); positivity

/-! ### `E(w) = A B / (w C²)` is strictly increasing -/

noncomputable def Ef (w : ℝ) : ℝ :=
  (exp w - 1 - w) * (w * exp w - exp w + 1) / (w * (exp w - 1) ^ 2)

lemma A_pos {w : ℝ} (hw : 0 < w) : 0 < exp w - 1 - w := by
  have := add_one_lt_exp hw.ne'; linarith

lemma B_pos {w : ℝ} (hw : 0 < w) : 0 < w * exp w - exp w + 1 := by
  have h := add_one_lt_exp (show -w ≠ 0 by linarith)
  have he := exp_pos w
  have : exp (-w) * exp w = 1 := by rw [← exp_add]; simp
  nlinarith

lemma C_pos {w : ℝ} (hw : 0 < w) : 0 < exp w - 1 := by
  have := add_one_lt_exp hw.ne'; linarith

lemma Ef_strictMonoOn : StrictMonoOn Ef (Ioi 0) := by
  set L : ℝ → ℝ := fun w => log (exp w - 1 - w) + log (w * exp w - exp w + 1) - log w
    - 2 * log (exp w - 1) with hL
  have hLmono : StrictMonoOn L (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro w hw
      have hw0 : 0 < w := hw
      apply ContinuousAt.continuousWithinAt
      rw [hL]
      have := A_pos hw0; have := B_pos hw0; have := C_pos hw0
      apply ContinuousAt.sub
      apply ContinuousAt.sub
      apply ContinuousAt.add
      · exact (by fun_prop : Continuous (fun w : ℝ => exp w - 1 - w)).continuousAt.log (by linarith)
      · exact (by fun_prop : Continuous (fun w : ℝ => w * exp w - exp w + 1)).continuousAt.log
          (by linarith)
      · exact continuousAt_id.log hw0.ne'
      · exact ((by fun_prop : Continuous (fun w : ℝ => exp w - 1)).continuousAt.log
          (by linarith)).const_mul 2
    · intro w hw
      rw [interior_Ioi] at hw
      have hw0 : 0 < w := hw
      have hA := A_pos hw0; have hB := B_pos hw0; have hC := C_pos hw0
      have dA : HasDerivAt (fun w : ℝ => exp w - 1 - w) (exp w - 0 - 1) w :=
        (((hasDerivAt_exp w).sub (hasDerivAt_const w 1))).sub (hasDerivAt_id w)
      have dB : HasDerivAt (fun w : ℝ => w * exp w - exp w + 1) (1 * exp w + w * exp w - exp w + 0) w :=
        (((hasDerivAt_id w).mul (hasDerivAt_exp w)).sub (hasDerivAt_exp w)).add (hasDerivAt_const w 1)
      have dC : HasDerivAt (fun w : ℝ => exp w - 1) (exp w - 0) w :=
        (hasDerivAt_exp w).sub (hasDerivAt_const w 1)
      have hd0 : HasDerivAt L ((exp w - 0 - 1) / (exp w - 1 - w)
          + (1 * exp w + w * exp w - exp w + 0) / (w * exp w - exp w + 1) - 1 / w
          - 2 * ((exp w - 0) / (exp w - 1))) w := by
        rw [hL]
        have := (((dA.log hA.ne').add (dB.log hB.ne')).sub ((hasDerivAt_id' w).log hw0.ne')).sub
          ((dC.log hC.ne').const_mul 2)
        exact this
      rw [hd0.deriv]
      have hN := Nfun_pos hw0
      generalize hE : exp w = E at hA hB hC hN ⊢
      unfold Nfun at hN; rw [hE] at hN
      set A := E - 1 - w with hAd
      set B := w * E - E + 1 with hBd
      set C := E - 1 with hCd
      have e1 : (E - 0 - 1) = C := by rw [hCd]; ring
      have e2 : (1 * E + w * E - E + 0) = w * E := by ring
      have e3 : E - 0 = E := by ring
      rw [e1, e2, e3]
      have hNA : (E - 1) ^ 3 - 3 * w ^ 2 * E * (E - 1) + w ^ 3 * E * (1 + E)
          = w * B * C ^ 2 + w ^ 2 * E * A * C - A * B * C - 2 * w * E * A * B := by
        rw [hAd, hBd, hCd]; ring
      rw [hNA] at hN
      have key : C / A + w * E / B - 1 / w - 2 * (E / C)
          = (w * B * C ^ 2 + w ^ 2 * E * A * C - A * B * C - 2 * w * E * A * B) / (w * A * B * C) := by
        field_simp
      rw [key]; positivity
  intro u hu v hv huv
  have hu0 : 0 < u := hu
  have hv0 : 0 < v := hv
  have hE : ∀ w, 0 < w → Ef w = exp (L w) := by
    intro w hw
    have hA := A_pos hw; have hB := B_pos hw; have hC := C_pos hw
    rw [hL]; simp only
    rw [exp_sub, exp_sub, exp_add, exp_log hA, exp_log hB, exp_log hw,
      show 2 * log (exp w - 1) = log ((exp w - 1) ^ 2) by rw [log_pow]; norm_num, exp_log (by positivity)]
    unfold Ef; field_simp
  rw [hE u hu0, hE v hv0]
  exact exp_lt_exp.mpr (hLmono hu hv huv)


/-! ### `λ(x) = log κ(W(e^x))` is convex -/

lemma W_strictMonoOn : StrictMonoOn W (Ici 0) := by
  intro z hz z' hz' hzz'
  rcases (W_mono hzz'.le).lt_or_eq with h | h
  · exact h
  · have := congrArg gW h; rw [gW_W hz, gW_W hz'] at this; linarith

lemma gW_pos {w : ℝ} (hw : 0 < w) : 0 < gW w := by
  have := gW_strictMonoOn (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (mem_Ici.mpr hw.le) hw
  rwa [gW_zero] at this

lemma one_sub_exp_neg_pos {w : ℝ} (hw : 0 < w) : 0 < 1 - exp (-w) := by
  have : exp (-w) < 1 := by rw [exp_lt_one_iff]; linarith
  linarith

noncomputable def lam (x : ℝ) : ℝ := log (kap (W (exp x)))

lemma lam_convex : ConvexOn ℝ univ lam := by
  set X : ℝ → ℝ := fun w => log (gW w) with hX
  set Y : ℝ → ℝ := fun w => log w - log (1 - exp (-w)) with hY
  set X' : ℝ → ℝ := fun w => (1 - exp (-w)) / gW w with hX'
  set Y' : ℝ → ℝ := fun w => 1 / w - (0 - exp (-w) * (-1)) / (1 - exp (-w)) with hY'
  have dX : ∀ w ∈ Ioi (0:ℝ), HasDerivAt X (X' w) w := by
    intro w hw
    exact (hasDerivAt_gW w).log (gW_pos hw).ne'
  have dY : ∀ w ∈ Ioi (0:ℝ), HasDerivAt Y (Y' w) w := by
    intro w hw
    have hw0 : 0 < w := hw
    have h1 := (hasDerivAt_id' w).log hw0.ne'
    have h2 := ((hasDerivAt_const w (1:ℝ)).sub ((hasDerivAt_neg w).exp)).log
      (one_sub_exp_neg_pos hw0).ne'
    exact h1.sub h2
  have hpos : ∀ w ∈ Ioi (0:ℝ), 0 < X' w := fun w hw =>
    div_pos (one_sub_exp_neg_pos hw) (gW_pos hw)
  have hratio : ∀ w ∈ Ioi (0:ℝ), Y' w / X' w = Ef w := by
    intro w hw
    have hw0 : 0 < w := hw
    have hg := gW_pos hw0
    have h1 := one_sub_exp_neg_pos hw0
    have hC := C_pos hw0
    simp only [hX', hY']
    unfold Ef; unfold gW at hg ⊢
    rw [exp_neg] at h1 hg ⊢
    have hE := exp_pos w
    generalize exp w = E at h1 hg hC hE ⊢
    have h1' : 1 - E⁻¹ ≠ 0 := h1.ne'
    have hg' : w - 1 + E⁻¹ ≠ 0 := hg.ne'
    have hC' : E - 1 ≠ 0 := hC.ne'
    have hE' : E ≠ 0 := hE.ne'
    have hw' : w ≠ 0 := hw0.ne'
    field_simp
    ring
  have hmono : MonotoneOn (fun w => Y' w / X' w) (Ioi 0) :=
    Ef_strictMonoOn.monotoneOn.congr (fun w hw => (hratio w hw).symm)
  apply convexOn_of_slope_mono_adjacent convex_univ
  intro x y z _ _ hxy hyz
  have hwx : 0 < W (exp x) := W_pos (exp_pos x)
  have hwy : 0 < W (exp y) := W_pos (exp_pos y)
  have hwz : 0 < W (exp z) := W_pos (exp_pos z)
  have hXw : ∀ u, X (W (exp u)) = u := by
    intro u; simp only [hX]; rw [gW_W (exp_pos u).le, log_exp]
  have hYw : ∀ u, Y (W (exp u)) = lam u := by
    intro u; simp only [hY]; unfold lam kap
    have hw := W_pos (exp_pos u)
    rw [log_div hw.ne' (one_sub_exp_neg_pos hw).ne']
  have m1 : W (exp x) < W (exp y) := W_strictMonoOn (mem_Ici.mpr (exp_pos x).le)
    (mem_Ici.mpr (exp_pos y).le) (exp_lt_exp.mpr hxy)
  have m2 : W (exp y) < W (exp z) := W_strictMonoOn (mem_Ici.mpr (exp_pos y).le)
    (mem_Ici.mpr (exp_pos z).le) (exp_lt_exp.mpr hyz)
  have := curve_slope (convex_Ioi 0) dX dY hpos hmono hwx hwz m1 m2
  rw [hXw, hXw, hXw, hYw, hYw, hYw] at this
  exact this

/-- increments of a convex function over a fixed step increase -/
lemma incr_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) {c x y : ℝ} (hc : 0 ≤ c) (hxy : x ≤ y) :
    f (x + c) - f x ≤ f (y + c) - f y := by
  rcases hc.lt_or_eq with hc | hc
  · rcases hxy.lt_or_eq with hxy | hxy
    · have s1 := hf.secant_mono (a := x) (x := x + c) (y := y + c) (mem_univ _) (mem_univ _)
        (mem_univ _) (by linarith) (by linarith) (by linarith)
      have s2 := hf.secant_mono (a := y + c) (x := x) (y := y) (mem_univ _) (mem_univ _)
        (mem_univ _) (by linarith) (by linarith) hxy.le
      have e1 : (f (x + c) - f x) / (x + c - x) = (f (x + c) - f x) / c := by ring_nf
      have e2 : (f y - f (y + c)) / (y - (y + c)) = (f (y + c) - f y) / c := by
        rw [show y - (y + c) = -c by ring, div_neg, ← neg_div]; ring_nf
      have e3 : (f x - f (y + c)) / (x - (y + c)) = (f (y + c) - f x) / (y + c - x) := by
        rw [← neg_sub (f (y + c)) (f x), ← neg_sub (y + c) x, neg_div_neg_eq]
      rw [e1] at s1; rw [e2, e3] at s2
      have := s1.trans s2
      rwa [div_le_div_iff_of_pos_right hc] at this
    · rw [hxy]
  · rw [← hc]; simp

/-- `R(p) = κ(W(εp))/κ(W(p))` is non-decreasing on `(0,∞)` for `ε ≥ 1`. -/
noncomputable def Rf (ε p : ℝ) : ℝ := kap (W (ε * p)) / kap (W p)

lemma Rf_mono {ε : ℝ} (hε : 1 ≤ ε) : MonotoneOn (Rf ε) (Ioi 0) := by
  have hε0 : 0 < ε := by linarith
  have hlog : ∀ p, 0 < p → log (Rf ε p) = lam (log p + log ε) - lam (log p) := by
    intro p hp
    unfold Rf lam
    rw [log_div (kap_pos (W_pos (by positivity))).ne' (kap_pos (W_pos hp)).ne', exp_add,
      exp_log hp, exp_log hε0, mul_comm p ε]
  intro p hp q hq hpq
  have hp0 : (0:ℝ) < p := hp
  have hq0 : (0:ℝ) < q := hq
  have hRp : 0 < Rf ε p := div_pos (kap_pos (W_pos (mul_pos hε0 hp0))) (kap_pos (W_pos hp0))
  have hRq : 0 < Rf ε q := div_pos (kap_pos (W_pos (mul_pos hε0 hq0))) (kap_pos (W_pos hq0))
  rw [← exp_log hRp, ← exp_log hRq, hlog p hp, hlog q hq]
  exact exp_le_exp.mpr (incr_mono lam_convex (log_nonneg hε) (log_le_log hp hpq))

/-! ### `φ_ε = f_ε ∘ f_1^{-1}` is convex and non-decreasing -/

/-- `f_ε(p) = log p + W(εp)` (the document's `f_ε`). -/
noncomputable def fe (ε p : ℝ) : ℝ := log p + W (ε * p)

lemma fe_strictMonoOn {ε : ℝ} (hε : 0 < ε) : StrictMonoOn (fe ε) (Ioi 0) := by
  intro p hp q hq hpq
  unfold fe
  have := log_lt_log (show (0:ℝ) < p from hp) hpq
  have := W_mono (show ε * p ≤ ε * q by nlinarith)
  linarith

lemma fe_contOn {ε : ℝ} (hε : 0 < ε) : ContinuousOn (fe ε) (Ioi 0) := by
  intro p hp
  have hp0 : 0 < p := hp
  unfold fe
  have hc : ContinuousAt (fun x : ℝ => ε * x) p := continuousAt_const.mul continuousAt_id
  have hW : ContinuousAt W (ε * p) := W_contAt (mul_pos hε hp0)
  exact ((continuousAt_log hp0.ne').add (hW.comp hc)).continuousWithinAt

lemma hasDerivAt_fe {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    HasDerivAt (fe ε) (kap (W (ε * p)) / p) p := by
  have h1 := hasDerivAt_log hp.ne'
  have hεp : 0 < ε * p := mul_pos hε hp
  have h2 := (hasDerivAt_W hεp).comp p ((hasDerivAt_id p).const_mul ε)
  have h := h1.add h2
  refine h.congr_deriv ?_
  rw [← one_add_zW hεp]
  field_simp

lemma image_convex {ε : ℝ} (hε : 0 < ε) : Convex ℝ (fe ε '' Ioi 0) :=
  ((isPreconnected_Ioi.image _ (fe_contOn hε)).ordConnected).convex

/-- `φ_ε(u) = f_ε(f_1^{-1}(u))` on the range of `f_1`. -/
noncomputable def phi (ε u : ℝ) : ℝ := fe ε (Function.invFunOn (fe 1) (Ioi 0) u)

lemma phi_fe {ε p : ℝ} (hp : 0 < p) : phi ε (fe 1 p) = fe ε p := by
  unfold phi
  have hinj := (fe_strictMonoOn one_pos).injOn
  rw [hinj.leftInvOn_invFunOn hp]

lemma phi_convex {ε : ℝ} (hε : 1 ≤ ε) : ConvexOn ℝ (fe 1 '' Ioi 0) (phi ε) := by
  have hε0 : 0 < ε := by linarith
  apply convexOn_of_slope_mono_adjacent (image_convex one_pos)
  rintro u v w ⟨p, hp, rfl⟩ ⟨r, hr, rfl⟩ huv hvw
  have hvmem : v ∈ fe 1 '' Ioi 0 :=
    (image_convex one_pos).ordConnected.out ⟨p, hp, rfl⟩ ⟨r, hr, rfl⟩ ⟨huv.le, hvw.le⟩
  obtain ⟨q, hq, rfl⟩ := hvmem
  have hS := fe_strictMonoOn one_pos
  have hpq : p < q := hS.lt_iff_lt hp hq |>.mp huv
  have hqr : q < r := hS.lt_iff_lt hq hr |>.mp hvw
  rw [phi_fe hp, phi_fe hq, phi_fe hr]
  have dX : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fe 1) (kap (W (1 * x)) / x) x :=
    fun x hx => hasDerivAt_fe one_pos hx
  have dY : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fe ε) (kap (W (ε * x)) / x) x :=
    fun x hx => hasDerivAt_fe hε0 hx
  have hpos : ∀ x ∈ Ioi (0:ℝ), 0 < kap (W (1 * x)) / x := fun x hx =>
    div_pos (kap_pos (W_pos (by rw [one_mul]; exact hx))) hx
  have hmono : MonotoneOn (fun x => kap (W (ε * x)) / x / (kap (W (1 * x)) / x)) (Ioi 0) := by
    refine (Rf_mono hε).congr (fun x hx => ?_)
    have hx0 : 0 < x := hx
    unfold Rf; rw [one_mul]; field_simp
  exact curve_slope (convex_Ioi 0) dX dY hpos hmono hp hr hpq hqr

lemma phi_mono {ε : ℝ} (hε : 0 < ε) : MonotoneOn (phi ε) (fe 1 '' Ioi 0) := by
  rintro u ⟨p, hp, rfl⟩ v ⟨q, hq, rfl⟩ huv
  rw [phi_fe hp, phi_fe hq]
  exact (fe_strictMonoOn hε).monotoneOn hp hq
    (((fe_strictMonoOn one_pos).le_iff_le hp hq).mp huv)

/-- **Step A + composition.** If `p : ℝ → (0,∞)` and `z ↦ f_1(p z)` is convex, then
`z ↦ f_ε(p z)` is convex for every `ε ≥ 1`. -/
theorem convex_fe_comp {ε : ℝ} (hε : 1 ≤ ε) {P : ℝ → ℝ} (hP : ∀ z, 0 < P z)
    (hconv : ConvexOn ℝ univ (fun z => fe 1 (P z))) : ConvexOn ℝ univ (fun z => fe ε (P z)) := by
  have hε0 : 0 < ε := by linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hS := image_convex (ε := 1) one_pos
  have hmx : fe 1 (P x) ∈ fe 1 '' Ioi 0 := ⟨P x, hP x, rfl⟩
  have hmy : fe 1 (P y) ∈ fe 1 '' Ioi 0 := ⟨P y, hP y, rfl⟩
  have hmz : fe 1 (P (a • x + b • y)) ∈ fe 1 '' Ioi 0 := ⟨_, hP _, rfl⟩
  have hmc : a • fe 1 (P x) + b • fe 1 (P y) ∈ fe 1 '' Ioi 0 := hS hmx hmy ha hb hab
  have h1 := hconv.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only at h1
  calc fe ε (P (a • x + b • y)) = phi ε (fe 1 (P (a • x + b • y))) := (phi_fe (hP _)).symm
    _ ≤ phi ε (a • fe 1 (P x) + b • fe 1 (P y)) := phi_mono hε0 hmz hmc h1
    _ ≤ a • phi ε (fe 1 (P x)) + b • phi ε (fe 1 (P y)) := (phi_convex hε).2 hmx hmy ha hb hab
    _ = a • fe ε (P x) + b • fe ε (P y) := by rw [phi_fe (hP x), phi_fe (hP y)]

end WassStepA

#print axioms WassStepA.Nfun_pos
#print axioms WassStepA.Ef_strictMonoOn
#print axioms WassStepA.phi_convex
#print axioms WassStepA.convex_fe_comp
