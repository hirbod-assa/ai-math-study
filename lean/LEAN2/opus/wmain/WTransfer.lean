/-
rdu:wmain, the transfer theorem and the abstract main theorem: from the splitting criterion, for
every `k` a `C¹` strictly increasing `u = id + ε g` on `[0,B]` and a weighting `h = h_ε[ĉ_θ]`
with `(u,h)` `k`-WRA and not WRA.
-/
import WSplit6

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain
open LPB1

lemma Ff_shift (g e : ℝ → ℝ) (θ : ℝ) (n : ℕ) (x S : ℕ → ℝ) :
    Ff g (fun s => e s + θ * s) n x S = Ff g e n x S - θ * Wf n x S := by
  unfold Ff Wf Lam
  have : ∑ i ∈ Finset.Ico 1 n, (e (S i) + θ * S i) * (id (x i) - id (x (i - 1))) =
      ∑ i ∈ Finset.Ico 1 n, e (S i) * id (x i - x (i - 1)) +
        θ * ∑ i ∈ Finset.Ico 1 n, id (S i) * (id (x i) - id (x (i - 1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; simp only [id]; ring
  rw [this]; simp only [id]; ring

lemma lip_of_deriv {g gd : ℝ → ℝ} {B M : ℝ} (hd : ∀ x, HasDerivAt g (gd x) x)
    (hb : ∀ x ∈ Set.Icc 0 B, |gd x| ≤ M) (x y : ℝ) (hx : x ∈ Set.Icc 0 B) (hy : y ∈ Set.Icc 0 B)
    (hxy : x ≤ y) : |g y - g x| ≤ M * (y - x) := by
  have h1 : g y - M * y ≤ g x - M * x :=
    le_of_deriv_nonpos (f := fun t => g t - M * t) (f' := fun t => gd t - M) hxy
    (fun t => ((hd t).sub ((hasDerivAt_id t).const_mul M)).congr_deriv (by simp))
    (fun t ht => by
      have := hb t ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩
      linarith [le_abs_self (gd t)])
  have h2 : -(g y + M * y) ≤ -(g x + M * x) :=
    le_of_deriv_nonpos (f := fun t => -(g t + M * t)) (f' := fun t => -(gd t + M)) hxy
    (fun t => ((hd t).add ((hasDerivAt_id t).const_mul M)).neg.congr_deriv (by simp))
    (fun t ht => by
      have := hb t ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩
      linarith [neg_abs_le (gd t)])
  rw [abs_le]; constructor <;> linarith

section main
variable {B p ts γ η cs L δ0 M : ℝ} {g gd : ℝ → ℝ}
  (hd : ∀ x, HasDerivAt g (gd x) x)
  (hlip : ∀ x ∈ Set.Icc 0 B, ∀ y ∈ Set.Icc 0 B, |gd x - gd y| ≤ L * |x - y|)
  (hbd : ∀ x ∈ Set.Icc 0 B, |gd x| ≤ M) (hcd : ContDiff ℝ 1 g)
  (hB : 0 ≤ B) (hp : 0 < p) (hpts : p < ts) (hts : ts < 1) (hγ : 0 < γ) (hη : 0 < η)
  (hcs : 0 < cs) (hδ0 : 0 < δ0) (hL : 0 ≤ L) (hM : 0 ≤ M)
  (H0 : ∀ x y, 0 ≤ x → x ≤ y → y ≤ B → g y - g x - gd x * (y - x) ≤ (γ - δ0) * (y - x))
  (HI : ∀ x S, IsLR B (Tset p ts) 2 x S → S 1 = ts → Ff g (chat γ η cs ts) 2 x S ≤ 0)
  (HII : ∀ x S, IsLR B (Tset p ts) 2 x S → x 1 = B → Ff g (chat γ η cs ts) 2 x S ≤ 0)
  (HIV : ∀ x S, IsLR B (Tset p ts) 3 x S → S 1 = ts → x 2 = B →
    Ff g (chat γ η cs ts) 3 x S ≤ 0)
include hd hlip hbd hcd hB hp hpts hts hγ hη hcs hδ0 hL hM H0 HI HII HIV

set_option maxHeartbeats 2000000 in
theorem main_abstract {n0 : ℕ} {x0 S0 : ℕ → ℝ} (h0 : IsLR B (Tset p ts) n0 x0 S0)
    (hF0 : 0 < Ff g (chat γ η cs ts) n0 x0 S0) :
    ∀ k : ℕ, 1 ≤ k → ∃ u h : ℝ → ℝ, IsUtility 0 B u ∧ ContDiff ℝ 1 u ∧ IsWeighting h ∧
      kWRA k 0 B u h ∧ ¬ WRA 0 B u h := by
  intro k hk
  set K := max k n0 with hK
  obtain ⟨xs, Ss, ρ, hs, hWs, hρs, hle⟩ :=
    splitting hd hlip hB hp hpts hts hγ hη hcs hδ0 hL H0 HI HII HIV h0 hF0 K (le_max_right _ _)
  set Fs := Ff g (chat γ η cs ts) (K+1) xs Ss
  set Ws := Wf (K+1) xs Ss
  set θ := (ρ + Fs / Ws) / 2 with hθ
  set η' := (Fs / Ws - ρ) / 2 with hη'
  have hrs : ρ < Fs / Ws := by rw [lt_div_iff₀ hWs]; exact hρs
  have hη'0 : 0 < η' := by rw [hη']; linarith
  set e : ℝ → ℝ := fun s => chat γ η cs ts s + θ * s with hedef
  have he0 : e 0 = 0 := by
    simp only [hedef]; unfold chat; rw [if_neg (by intro h; linarith)]; ring
  have hts0 : 0 < ts := by linarith
  set Γ := γ + η + |θ| + cs / ts with hΓ
  have hΓ0 : 0 ≤ Γ := by positivity
  -- |e s| ≤ Γ s on T
  have heT : ∀ s ∈ Tset p ts, |e s| ≤ Γ * s := by
    intro s hs
    have hs0 := (Tset_sub hp hpts hts hs).1
    have hs1 := (Tset_sub hp hpts hts hs).2
    rcases hs with hs | hs
    · have hne : s ≠ ts := by intro h; linarith [hs.2]
      simp only [hedef]; unfold chat; rw [if_neg hne]
      have : |γ * s + η * s ^ 2 + θ * s| ≤ γ * s + η * s + |θ| * s := by
        have h1 : |γ * s + η * s ^ 2 + θ * s| ≤ |γ * s + η * s ^ 2| + |θ * s| := abs_add_le _ _
        rw [abs_of_nonneg (add_nonneg (mul_nonneg hγ.le hs0) (mul_nonneg hη.le (sq_nonneg s))),
          abs_mul, abs_of_nonneg hs0] at h1
        have hss : s ^ 2 ≤ s := by nlinarith [hs1]
        have : η * s ^ 2 ≤ η * s := mul_le_mul_of_nonneg_left hss hη.le
        linarith
      have h2 : 0 ≤ cs / ts * s := mul_nonneg (div_nonneg hcs.le hts0.le) hs0
      have e : Γ * s = γ * s + η * s + |θ| * s + cs / ts * s := by rw [hΓ]; ring
      linarith
    · rw [Set.mem_singleton_iff.1 hs]
      simp only [hedef]; unfold chat; rw [if_pos rfl]
      have h1 : |cs + θ * ts| ≤ cs + |θ| * ts := by
        have := abs_add_le cs (θ * ts)
        rw [abs_of_pos hcs, abs_mul, abs_of_pos hts0] at this; exact this
      have e1 : cs / ts * ts = cs := by field_simp
      have h2 : 0 ≤ (γ + η) * ts := by positivity
      have e : Γ * ts = (γ + η) * ts + |θ| * ts + cs / ts * ts := by rw [hΓ]; ring
      linarith
  -- |Q_e| ≤ Γ M W
  have hQ : ∀ n x S, IsLR B (Tset p ts) n x S → |Lam e g n x S| ≤ Γ * M * Wf n x S := by
    intro n x S h
    unfold Lam Wf
    rw [Lam, Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    have hST := h.Smem i hi'.1 hi'.2
    have hS0 := (Tset_sub hp hpts hts hST).1
    have hx1 := h.xmem (i-1) (by omega)
    have hx2 := h.xmem i hi'.2
    have hmono := h.xmono (i-1) i (by omega) hi'.2
    have hg := lip_of_deriv hd hbd (x i - 0 + 0 - (x i - x (i-1))) (x i) (by simpa using hx1) hx2
      (by linarith)
    simp only [sub_zero, add_zero, sub_sub_cancel] at hg
    rw [abs_mul]
    simp only [id]
    have := mul_le_mul (heT _ hST) hg (abs_nonneg _) (by positivity)
    calc |e (S i)| * |g (x i) - g (x (i - 1))| ≤ Γ * S i * (M * (x i - x (i - 1))) := this
      _ = Γ * M * (S i * (x i - x (i - 1))) := by ring
  -- choice of ε
  set C := 1 + 2 * Γ * M / η' + (γ + 2 * η * p + |θ|) + |e p - e ts| / (ts - p) +
    |e ts| / (1 - ts) + 2 * M with hC
  have hCpos : 1 ≤ C := by
    have : 0 ≤ 2 * Γ * M / η' := by positivity
    have : 0 ≤ |e p - e ts| / (ts - p) := div_nonneg (abs_nonneg _) (by linarith)
    have : 0 ≤ |e ts| / (1 - ts) := div_nonneg (abs_nonneg _) (by linarith)
    have : 0 ≤ γ + 2 * η * p + |θ| := by positivity
    linarith
  set ε := 1 / C with hε
  have hε0 : 0 < ε := by positivity
  have hεle : ∀ X, 0 ≤ X → X ≤ C → ε * X ≤ 1 := by
    intro X hX hXC
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; exact hXC
  have hC1 : 2 * Γ * M / η' ≤ C := by
    have : 0 ≤ |e p - e ts| / (ts - p) := div_nonneg (abs_nonneg _) (by linarith)
    have : 0 ≤ |e ts| / (1 - ts) := div_nonneg (abs_nonneg _) (by linarith)
    have : 0 ≤ γ + 2 * η * p + |θ| := by positivity
    linarith
  have hεQ : ε * (Γ * M) ≤ η' / 2 := by
    have := hεle (2 * Γ * M / η') (by positivity) hC1
    have e1 : ε * (2 * Γ * M / η') = 2 * (ε * (Γ * M)) / η' := by ring
    rw [e1, div_le_one hη'0] at this; linarith
  -- the pair
  set u : ℝ → ℝ := fun t => t + ε * g t with hu
  set h : ℝ → ℝ := hEps p ts ε e with hh
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have huM : ε * M ≤ 1 / 2 := by
    have := hεle (2 * M) (by positivity) (by
      have : 0 ≤ 2 * Γ * M / η' := by positivity
      have : 0 ≤ |e p - e ts| / (ts - p) := div_nonneg (abs_nonneg _) (by linarith)
      have : 0 ≤ |e ts| / (1 - ts) := div_nonneg (abs_nonneg _) (by linarith)
      have : 0 ≤ γ + 2 * η * p + |θ| := by positivity
      linarith)
    linarith
  have hstrict : StrictMonoOn u (Set.Icc 0 B) := by
    intro x hx y hy hxy
    have := lip_of_deriv hd hbd x y hx hy hxy.le
    have h1 : -(M * (y - x)) ≤ g y - g x := by linarith [neg_abs_le (g y - g x)]
    have h2 : ε * (-(M * (y - x))) ≤ ε * (g y - g x) := mul_le_mul_of_nonneg_left h1 hε0.le
    simp only [hu]
    nlinarith
  have hutil : IsUtility 0 B u := ⟨(continuous_id.add (continuous_const.mul hgc)).continuousOn, hstrict⟩
  have hucd : ContDiff ℝ 1 u := contDiff_id.add (contDiff_const.mul hcd)
  -- the weighting
  have hwa : ∀ s t, 0 ≤ s → s ≤ t → t ≤ p → s - ε * e s ≤ t - ε * e t := by
    intro s t hs hst htp
    have hne1 : s ≠ ts := by intro h; linarith
    have hne2 : t ≠ ts := by intro h; linarith
    simp only [hedef]; unfold chat; rw [if_neg hne1, if_neg hne2]
    have hk1 : ε * (γ + 2 * η * p + |θ|) ≤ 1 := hεle _ (by positivity) (by
      have : 0 ≤ 2 * Γ * M / η' := by positivity
      have : 0 ≤ |e p - e ts| / (ts - p) := div_nonneg (abs_nonneg _) (by linarith)
      have : 0 ≤ |e ts| / (1 - ts) := div_nonneg (abs_nonneg _) (by linarith)
      linarith)
    have e1 : (t - ε * (γ * t + η * t ^ 2 + θ * t)) - (s - ε * (γ * s + η * s ^ 2 + θ * s)) =
        (t - s) * (1 - ε * (γ + η * (s + t) + θ)) := by ring
    have h2 : ε * (γ + η * (s + t) + θ) ≤ ε * (γ + 2 * η * p + |θ|) := by
      apply mul_le_mul_of_nonneg_left _ hε0.le
      have : η * (s + t) ≤ 2 * η * p := by
        have := mul_le_mul_of_nonneg_left (show s + t ≤ 2 * p by linarith) hη.le; linarith
      linarith [le_abs_self θ]
    have : 0 ≤ (t - s) * (1 - ε * (γ + η * (s + t) + θ)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hwb : p - ε * e p ≤ ts - ε * e ts := by
    have := hεle (|e p - e ts| / (ts - p)) (div_nonneg (abs_nonneg _) (by linarith)) (by
      have : 0 ≤ 2 * Γ * M / η' := by positivity
      have : 0 ≤ |e ts| / (1 - ts) := div_nonneg (abs_nonneg _) (by linarith)
      have : 0 ≤ γ + 2 * η * p + |θ| := by positivity
      linarith)
    rw [mul_div_assoc', div_le_one (by linarith)] at this
    have h1 := neg_abs_le (e p - e ts)
    have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
    linarith
  have hwc : ts - ε * e ts ≤ 1 := by
    have := hεle (|e ts| / (1 - ts)) (div_nonneg (abs_nonneg _) (by linarith)) (by
      have : 0 ≤ 2 * Γ * M / η' := by positivity
      have : 0 ≤ |e p - e ts| / (ts - p) := div_nonneg (abs_nonneg _) (by linarith)
      have : 0 ≤ γ + 2 * η * p + |θ| := by positivity
      linarith)
    rw [mul_div_assoc', div_le_one (by linarith)] at this
    have h1 := neg_le_abs (e ts)
    have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
    linarith
  have hwt : IsWeighting h := hEps_weighting hp hpts hts ε e he0 hwa hwb hwc
  have hh0 : h 0 = 0 := hEps_zero hp hpts hts ε e he0
  have hh1 : h 1 = 1 := hEps_one hp hpts hts ε e
  have hhT : ∀ n (x S : ℕ → ℝ), IsLR B (Tset p ts) n x S → ∀ i, 1 ≤ i → i < n →
      h (S i) = S i - ε * e (S i) := by
    intro n x S hl i hi1 hi; exact hEps_T hp hpts hts ε e _ (hl.Smem i hi1 hi)
  -- the gap of a list
  have hgapLR : ∀ n (x S : ℕ → ℝ), IsLR B (Tset p ts) n x S →
      u (x 0) + ∑ i ∈ Finset.Ico 1 n, h (S i) * (u (x i) - u (x (i-1))) - u (x 0 + Wf n x S)
        = ε * Ff g e n x S - ε ^ 2 * Lam e g n x S := by
    intro n x S hl
    exact gap_formula g e h ε n x S (hhT n x S hl)
  have hFe : ∀ n (x S : ℕ → ℝ), Ff g e n x S = Ff g (chat γ η cs ts) n x S - θ * Wf n x S :=
    fun n x S => Ff_shift g _ θ n x S
  refine ⟨u, h, hutil, hucd, hwt, ?_, ?_⟩
  · -- k-WRA (from K-WRA)
    have hKWRA : kWRA K 0 B u h := by
      apply kWRA_of_LR K u h (snp p ts) hstrict.monotoneOn hh0 hh1
        (snp_mem hp hpts hts) (snp_le hp hpts hts) (fun s h0 h1 => hEps_snp hp hpts hts ε e s h0 h1)
        (snp_mono hp hpts hts) (Tset_sub hp hpts hts)
      intro x S hl
      rw [hgapLR K x S hl, hFe]
      have h1 := hle x S hl
      have hW := W_nonneg hp hpts hts hl
      have h2 := hQ K x S hl
      have h3 : -(Γ * M * Wf K x S) ≤ Lam e g K x S := by linarith [neg_abs_le (Lam e g K x S)]
      have hθη : θ - η' = ρ := by rw [hθ, hη']; ring
      have h4 : Ff g (chat γ η cs ts) K x S - θ * Wf K x S ≤ -η' * Wf K x S := by
        have e : ρ * Wf K x S = θ * Wf K x S - η' * Wf K x S := by rw [← hθη]; ring
        linarith
      have h5 : ε * (Γ * M * Wf K x S) ≤ η' / 2 * Wf K x S := by
        have := mul_le_mul_of_nonneg_right hεQ hW
        calc ε * (Γ * M * Wf K x S) = ε * (Γ * M) * Wf K x S := by ring
          _ ≤ η' / 2 * Wf K x S := this
      have h5' := mul_le_mul_of_nonneg_left h5 hε0.le
      have h8 : 0 ≤ ε * η' * Wf K x S := mul_nonneg (mul_nonneg hε0.le hη'0.le) hW
      have h6 : ε ^ 2 * (-(Γ * M * Wf K x S)) ≤ ε ^ 2 * Lam e g K x S :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h7 : ε * (Ff g (chat γ η cs ts) K x S - θ * Wf K x S) ≤ ε * (-η' * Wf K x S) :=
        mul_le_mul_of_nonneg_left h4 hε0.le
      have e1 : ε ^ 2 * (-(Γ * M * Wf K x S)) = -(ε * (ε * (Γ * M * Wf K x S))) := by ring
      have e2 : ε * (η' / 2 * Wf K x S) = ε * η' * Wf K x S / 2 := by ring
      have e3 : ε * (-η' * Wf K x S) = -(ε * η' * Wf K x S) := by ring
      linarith
    intro X hX hcard
    exact hKWRA X hX (le_trans hcard (le_max_left _ _))
  · -- not WRA
    apply not_WRA_of_LR (Tset_sub hp hpts hts) hs u h hh0 hh1
    rw [hgapLR (K+1) xs Ss hs, hFe]
    have h2 := hQ (K+1) xs Ss hs
    have h3 : Lam e g (K+1) xs Ss ≤ Γ * M * Ws := by linarith [le_abs_self (Lam e g (K+1) xs Ss)]
    have hFs : Fs - θ * Ws = η' * Ws := by
      rw [hθ, hη']; field_simp; ring
    have h5 : ε * (Γ * M * Ws) ≤ η' / 2 * Ws := by
      have := mul_le_mul_of_nonneg_right hεQ hWs.le
      calc ε * (Γ * M * Ws) = ε * (Γ * M) * Ws := by ring
        _ ≤ η' / 2 * Ws := this
    have h5' := mul_le_mul_of_nonneg_left h5 hε0.le
    have h6 : ε ^ 2 * Lam e g (K+1) xs Ss ≤ ε ^ 2 * (Γ * M * Ws) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h7 : 0 < ε * η' * Ws := mul_pos (mul_pos hε0 hη'0) hWs
    show 0 < ε * (Fs - θ * Ws) - ε ^ 2 * Lam e g (K + 1) xs Ss
    rw [hFs]
    have e1 : ε ^ 2 * (Γ * M * Ws) = ε * (ε * (Γ * M * Ws)) := by ring
    have e2 : ε * (η' / 2 * Ws) = ε * η' * Ws / 2 := by ring
    have e3 : ε * (η' * Ws) = ε * η' * Ws := by ring
    linarith

end main

end WMain
