/-
# rm:prud:reach — both sentences

Definitions (all on laws = Borel measures on ℝ):
* `IsSimpleLaw μ` (R2Fin): probability measure carried by a finite set.
* `RMPrudReach2.SqStep μ ν` (R2NoShift, = opus/rm_reach/rm_prud_reach_noshift.lean): some
  coupling `γ` (probability measure on ℝ × ℝ, the joint law of `(V, W)`) of `μ` and `ν` with
  `E[W - V] ≥ 0` and `E[(V - c)_+ (W - V)] ≥ 0` for every `c`.
* `ClaimStep μ ν := IsSimpleLaw μ ∧ SqStep μ ν` : the claim's ⊑-step (source simple).
* `RMPrudReach2.IcxStep`, `RMPrudReach2.BddSupp` (R2NoShift).
* `Le3Law F G` (R2Le3): `∫ u dF ≤ ∫ u dG` for every `u ∈ U3` (`U3` = `RmPrudQ.U3`, the claim's
  utility class: u, u', u'' differentiable, u', u'', u''' ≥ 0).
* `G.map (· + δ)` is `G^{+δ}`.

Main theorem `rm_prud_reach_full`:
(1) simple `F ≤_3 G`, `δ > 0`: a finite chain of ⊑-steps through simple laws from `F` to
    `G^{+δ}`;
(2) simple balanced `F ≠ G`: no finite chain of ⊑-steps and icx-steps (laws with bounded
    support) from `F` to `G`.

Proof of (1) (proof text `rmP:prud:reach`): margin lemma (R2Margin), grid (R2GridExist), layer
step (R2Layer), mixture path with upwind couplings (R2Upwind), remainder estimate and `Q ≥ 0`
(R2Grid), endgame (R2End); assembly in `reach_fin` below.
-/
import R2End
import R2Le3
import R2Margin
import R2GridExist

namespace RMReach2

open MeasureTheory Finset RMPrudReach2

noncomputable section

/-- the claim's ⊑-step `L → L'`: `L` simple and some coupling `V ~ L`, `W ~ L'` has `V ⊑ W` -/
def ClaimStep (μ ν : Measure ℝ) : Prop := IsSimpleLaw μ ∧ SqStep μ ν

theorem nonempty_of_sum_one {S : Finset ℝ} {p : ℝ → ℝ} (h : ∑ x ∈ S, p x = 1) : S.Nonempty := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, sum_empty] at h; norm_num at h
  · exact hS

/-- **first sentence, finite form.** -/
theorem reach_fin {SF SG : Finset ℝ} {pF pG : ℝ → ℝ} (hF : ∀ x ∈ SF, 0 < pF x)
    (hG : ∀ y ∈ SG, 0 < pG y) (hF1 : ∑ x ∈ SF, pF x = 1) (hG1 : ∑ y ∈ SG, pG y = 1)
    (hmean : ∑ x ∈ SF, pF x * x ≤ ∑ y ∈ SG, pG y * y)
    (hpi : ∀ s, ∑ x ∈ SF, pF x * (max (x - s) 0) ^ 2 ≤ ∑ y ∈ SG, pG y * (max (y - s) 0) ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ → Measure ℝ) (N : ℕ), L 0 = fmS SF pF id ∧ L N = fmS SG pG (fun y => y + δ) ∧
      (∀ k ≤ N, IsSimpleLaw (L k)) ∧ ∀ k < N, SqStep (L k) (L (k + 1)) := by
  have hSF := nonempty_of_sum_one hF1
  have hSG := nonempty_of_sum_one hG1
  have hF0 : ∀ x ∈ SF, 0 ≤ pF x := fun x hx => (hF x hx).le
  have hG0 : ∀ y ∈ SG, 0 ≤ pG y := fun y hy => (hG y hy).le
  -- run the construction with `d = δ / 2`
  obtain ⟨d, hd_def⟩ : ∃ d, d = δ / 2 := ⟨_, rfl⟩
  have hd : 0 < d := by rw [hd_def]; positivity
  have hδd : δ = 2 * d := by rw [hd_def]; ring
  have hpiS : ∀ s, piS SF pF 0 s ≤ piS SG pG 0 s := fun s => by
    simpa only [piS, add_zero] using hpi s
  -- margin lemma
  obtain ⟨M, hM, hMb⟩ := margin hF hG hF1 hG1 hSF hSG hmean hpiS hd
  obtain ⟨xb, hxb_def⟩ : ∃ xb, xb = SF.max' hSF := ⟨_, rfl⟩
  obtain ⟨yb, hyb_def⟩ : ∃ yb, yb = SG.max' hSG := ⟨_, rfl⟩
  have hxy : xb ≤ yb := hxb_def ▸ hyb_def ▸ xb_le_yb hF hG0 hSF hSG hpiS
  have hybS : yb ∈ SG := hyb_def ▸ SG.max'_mem hSG
  have hxle : ∀ x ∈ SF, x ≤ xb := fun x hx => hxb_def ▸ SF.le_max' x hx
  have hyle : ∀ y ∈ SG, y ≤ yb := fun y hy => hyb_def ▸ SG.le_max' y hy
  obtain ⟨q, hq_def⟩ : ∃ q, q = pG yb := ⟨_, rfl⟩
  have hq0 : 0 < q := hq_def ▸ hG yb hybS
  have hq1 : q ≤ 1 := by
    rw [hq_def, ← hG1]; exact single_le_sum (fun y hy => hG0 y hy) hybS
  -- the points of the grid
  obtain ⟨g0, hg0_def⟩ : ∃ g0, g0 = min (SF.min' hSF) (SG.min' hSG + d) - 1 := ⟨_, rfl⟩
  set tb := yb + d with htb_def
  set P := insert g0 (SF ∪ SG.image (· + d)) with hP_def
  have hg0P : g0 ∈ P := mem_insert_self _ _
  have htbP : tb ∈ P :=
    mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨yb, hybS, rfl⟩))
  have hg0x : ∀ x ∈ SF, g0 < x := fun x hx => by
    have := SF.min'_le x hx; have := min_le_left (SF.min' hSF) (SG.min' hSG + d); linarith
  have hg0y : ∀ y ∈ SG, g0 < y + d := fun y hy => by
    have := SG.min'_le y hy; have := min_le_right (SF.min' hSF) (SG.min' hSG + d); linarith
  have hPin : ∀ p ∈ P, g0 ≤ p ∧ p ≤ tb := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨le_rfl, (hg0y yb hybS).le⟩
    rcases mem_union.mp hp with hp | hp
    · exact ⟨(hg0x p hp).le, by linarith [hxle p hp]⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
      exact ⟨(hg0y y hy).le, by linarith [hyle y hy]⟩
  have hg0tb : g0 < tb := hg0y yb hybS
  set Lg := tb - g0 with hLg_def
  have hLg : 0 < Lg := by linarith
  -- parameters
  set mD := M / 2 with hmD_def
  have hmD : 0 < mD := by positivity
  set ε := min (mD / Lg ^ 2) (q / 2) with hε_def
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεq : ε ≤ q / 2 := min_le_right _ _
  have hε1 : ε ≤ 1 := by linarith
  have hεL : ε * Lg ^ 2 ≤ mD := by
    have := min_le_left (mD / Lg ^ 2) (q / 2)
    rw [le_div_iff₀ (by positivity)] at this; exact this
  have htx : 0 < tb - xb := by linarith
  have hq4 : 0 < 4 / q + 2 := by positivity
  set hh := min (mD / Lg) ((tb - xb) / (4 / q + 2)) with hhh_def
  have hh0 : 0 < hh := lt_min (by positivity) (by positivity)
  have hhL : hh * Lg ≤ mD := by
    have := min_le_left (mD / Lg) ((tb - xb) / (4 / q + 2))
    rw [le_div_iff₀ hLg] at this; exact this
  have hhx : hh * (4 / q + 2) ≤ tb - xb := by
    have := min_le_right (mD / Lg) ((tb - xb) / (4 / q + 2))
    rw [le_div_iff₀ hq4] at this; exact this
  -- the grid
  obtain ⟨K, g, hK, hg1, hg0, hgK, hgap, hPg⟩ := grid_exists P hg0P htbP hPin hg0tb hh0
  have hg : StrictMono g := strictMono_nat_of_lt_succ hg1
  have hSFg : ∀ x ∈ SF, ∃ j ≤ K, g j = x := fun x hx =>
    hPg x (mem_insert_of_mem (mem_union_left _ hx))
  have hSGg : ∀ y ∈ SG, ∃ j ≤ K, g j = y + d := fun y hy =>
    hPg (y + d) (mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨y, hy, rfl⟩)))
  have hSFin : ∀ x ∈ SF, g 0 < x ∧ x < g K := fun x hx => by
    rw [hg0, hgK]; exact ⟨hg0x x hx, by linarith [hxle x hx]⟩
  have hgL : g K - g 0 = Lg := by rw [hg0, hgK]
  -- the layer law `a` and the target law `τ` on the grid
  set a := aL g K SF pF ε with ha_def
  set τ := onGrid SG pG (· + d) g with hτ_def
  have ha0 : ∀ k, 0 ≤ a k := layer_nonneg hg hK hSFg hSFin hF0 hε0.le hε1
  have ha1 : ∑ k ∈ range (K + 1), a k = 1 := layer_sum_one hg hK hSFg hSFin hF0 hF1
  have hτ0 : ∀ k, 0 ≤ τ k := onGrid_nonneg hG0 _ g
  have hτ1 : ∑ k ∈ range (K + 1), τ k = 1 := by
    have := regrid hg SG pG (· + d) hSGg (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hG1]
  have hpiT : ∀ c, piG g τ K c = piS SG pG d c := fun c => by
    unfold piG piS
    exact regrid hg SG pG (· + d) hSGg (fun z => (max (z - c) 0) ^ 2)
  -- `Q ≥ 0`
  have hD1 : ∀ c ≤ xb, mD ≤ piG g τ K c - piG g a K c := by
    intro c hc
    have h1 := layer_pi_le hg hK hSFg hSFin hF0 hF1 hε0.le hε1 c
    have h2 := hMb c (hxb_def ▸ hc)
    rw [hgL] at h1
    rw [hpiT c]
    have : ∑ x ∈ SF, pF x * (max (x - c) 0) ^ 2 = piS SF pF 0 c := by simp only [piS, add_zero]
    rw [this] at h1
    have : M = 2 * mD := by rw [hmD_def]; ring
    linarith
  have hD2 : ∀ c, xb ≤ c → c ≤ g K → q / 2 * (g K - c) ^ 2 ≤ piG g τ K c - piG g a K c := by
    intro c hc hcK
    have h1 := layer_pi_top hg hK hSFg hSFin hF0 hF1 hε0.le hε1
      (fun x hx => (hxle x hx).trans hc) hcK
    have h2 := piS_ge_term SG hG0 hybS d c
    rw [← hq_def, max_eq_left (by rw [hgK] at hcK; linarith), show yb + d - c = g K - c by
      rw [hgK]] at h2
    rw [hpiT c]
    have : 0 ≤ (g K - c) ^ 2 := sq_nonneg _
    nlinarith
  have hphi : ∀ j < K, g K - 4 * hh / q - hh < g j → 0 ≤ phi a τ j := by
    intro j hj hgj
    have hxgj : xb < g j := by
      have : 4 * hh / q + hh ≤ hh * (4 / q + 2) := by
        have e : 4 * hh / q = hh * (4 / q) := by ring
        rw [e, mul_add]; linarith
      rw [hgK] at hgj; linarith
    have hA := layer_cum hg hK hSFg hSFin hF0 hF1 hε0.le hε1 hj.le
      (fun x hx => (hxle x hx).trans hxgj.le)
    -- `F_T(g j) ≤ 1 - q`: the top atom of `T` lies above `g j`
    have hT : cum τ j ≤ 1 - q := by
      rw [cum_eq_test hg τ hj.le, regrid hg SG pG (· + d) hSGg (fun z => if z ≤ g j then 1 else 0)]
      have htop : yb + d > g j := by have := hg hj; rw [hgK] at this; exact this
      have hsplit : q ≤ ∑ y ∈ SG, pG y * (1 - if y + d ≤ g j then 1 else 0) := by
        have : q = pG yb * (1 - if yb + d ≤ g j then 1 else 0) := by
          rw [if_neg (not_le.mpr htop), hq_def]; ring
        rw [this]
        exact single_le_sum (f := fun y => pG y * (1 - if y + d ≤ g j then 1 else 0))
          (fun y hy => mul_nonneg (hG0 y hy) (by split_ifs <;> norm_num)) hybS
      simp only [mul_sub, mul_one, sum_sub_distrib, hG1] at hsplit
      linarith
    unfold phi
    linarith
  have hQ : ∀ c, 0 ≤ Qf g a τ K c := fun c =>
    Q_nonneg hg1 hh0 hq0 hq1 hgap ha0 hτ0 ha1 hτ1 (by rw [hgL]; exact hhL) hD1 hD2 hphi c
  -- the mass bound `α`
  set α := ε * (∑ x ∈ SF, pF x * (1 - lam g K x)) / (K + 1) with hα_def
  have hαpos : 0 < α := by
    have : 0 < ∑ x ∈ SF, pF x * (1 - lam g K x) := sum_pos (fun x hx => mul_pos (hF x hx)
      (by linarith [(lam_bounds hg hK (hSFin x hx).1 (hSFin x hx).2).2])) hSF
    positivity
  have hαa : ∀ k ≤ K, α ≤ a k := fun k _ => layer_min hg hK hSFg hSFin hF0 hε0.le hε1 k
  have hα1 : α ≤ 1 := by
    have := hαa 0 (Nat.zero_le K)
    have : a 0 ≤ 1 := by
      rw [← ha1]; exact single_le_sum (fun k _ => ha0 k) (mem_range.mpr (by omega))
    linarith
  -- means
  have hEA : ∑ j ∈ range (K + 1), a j * g j = ∑ x ∈ SF, pF x * x :=
    layer_mean hg hK hSFg hSFin hF0 hF1
  have hET : ∑ j ∈ range (K + 1), τ j * g j = ∑ y ∈ SG, pG y * y + d := by
    have := regrid hg SG pG (· + d) hSGg id
    simp only [id] at this
    rw [this, sum_shift hG1]
  have hmeanAT : ∑ j ∈ range (K + 1), a j * g j ≤ ∑ j ∈ range (K + 1), τ j * g j := by
    rw [hEA, hET]; linarith
  -- number of mixture steps
  set θ := d * q / (Lg + d * q) with hθ_def
  have hθ : 0 < θ := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hθ (by linarith : 1 - α < 1)
  have hη : ∀ k : ℕ, 0 ≤ (1 - α) ^ k ∧ (1 - α) ^ k ≤ 1 := fun k =>
    ⟨pow_nonneg (by linarith) k, pow_le_one₀ (by linarith) (by linarith)⟩
  -- the chain
  set μ : ℕ → Measure ℝ := fun k => fmS (range (K + 1)) (mix a τ ((1 - α) ^ k)) g with hμ_def
  have hmix0 : ∀ k j, 0 ≤ mix a τ ((1 - α) ^ k) j := fun k j => by
    unfold mix
    have := ha0 j; have := hτ0 j; have := hη k
    have : 0 ≤ 1 - (1 - α) ^ k := by linarith
    positivity
  have hmix1 : ∀ k, ∑ j ∈ range (K + 1), mix a τ ((1 - α) ^ k) j = 1 := fun k => by
    simp only [mix, sum_add_distrib, ← mul_sum, ha1, hτ1]; ring
  have hμs : ∀ k, IsSimpleLaw (μ k) := fun k =>
    fmS_simple _ (fun j _ => hmix0 k j) g (hmix1 k)
  obtain ⟨Lc, hLc⟩ : ∃ Lc : ℕ → Measure ℝ, Lc = fun m => if m = 0 then fmS SF pF id
      else if m ≤ n + 1 then μ (m - 1) else fmS SG pG (fun y => y + δ) := ⟨_, rfl⟩
  have hL0 : Lc 0 = fmS SF pF id := by rw [hLc]; simp
  have hLmid : ∀ m, 1 ≤ m → m ≤ n + 1 → Lc m = μ (m - 1) := by
    intro m h1 h2; rw [hLc]; dsimp only; rw [if_neg (by omega), if_pos h2]
  have hLlast : Lc (n + 2) = fmS SG pG (fun y => y + δ) := by
    rw [hLc]; dsimp only; rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨Lc, n + 2, hL0, hLlast, ?_, ?_⟩
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hL0]; exact fmS_simple SF hF0 id hF1
    rcases le_or_gt k (n + 1) with hk1 | hk1
    · rw [hLmid k hk0 hk1]; exact hμs _
    · rw [show k = n + 2 by omega, hLlast]; exact fmS_simple SG hG0 _ hG1
  · intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · -- the layer step
      rw [hL0, hLmid (0 + 1) le_rfl (by omega)]
      have e : mix a τ ((1 - α) ^ (0 + 1 - 1)) = a := by
        funext j; simp [mix]
      simp only [hμ_def, e]
      exact layer_step hg hK hSFg hSFin hF0 hF1 hε0.le hε1
    rcases lt_or_ge m (n + 1) with hmn | hmn
    · -- a mixture step
      rw [hLmid m hm0 hmn.le, hLmid (m + 1) (by omega) (by omega)]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [hμ_def, Nat.add_sub_cancel]
      have e : (1 - α) ^ (m' + 1) = (1 - α) ^ m' - (1 - α) ^ m' * α := by ring
      rw [e]
      exact upwind_step hg ha0 hτ0 ha1 hτ1 hαa (hη m').1 (hη m').2
        (mul_nonneg (hη m').1 hαpos.le) le_rfl hmeanAT hQ
    · -- the endgame step
      have hmn' : m = n + 1 := by omega
      subst hmn'
      rw [hLmid (n + 1) (by omega) le_rfl, hLlast]
      simp only [hμ_def, Nat.add_sub_cancel]
      refine end_step hg ha0 ha1 hG0 hG1 hd hδd (hη n).1 (hη n).2 hSGg hybS hgK hq_def
        (by rw [hEA]; exact hmean) ?_
      rw [hgL]
      have h1 : (1 - α) ^ n * (Lg + d * q) ≤ d * q := by
        have := mul_le_mul_of_nonneg_right hn.le (by positivity : (0:ℝ) ≤ Lg + d * q)
        rw [hθ_def, div_mul_cancel₀ _ (by positivity)] at this
        exact this
      have e1 : (1 - α) ^ n * (Lg + d * q) = (1 - α) ^ n * Lg + (1 - α) ^ n * (d * q) := by ring
      have e2 : (1 - (1 - α) ^ n) * d * q = d * q - (1 - α) ^ n * (d * q) := by ring
      rw [e1] at h1
      rw [e2]
      linarith

/-- `G^{+δ}` of a finitely supported law -/
theorem map_shift_fmS (SG : Finset ℝ) (pG : ℝ → ℝ) (δ : ℝ) :
    (fmS SG pG id).map (fun x => x + δ) = fmS SG pG (fun y => y + δ) := by
  rw [map_fmS SG pG id (measurable_add_const δ)]; rfl

/-- **rm:prud:reach, first sentence.** For simple laws `F ≤_3 G` and `δ > 0` there is a finite
chain of ⊑-steps, all of whose laws are simple, from `F` to `G^{+δ}`. -/
theorem reach_first (F G : Measure ℝ) (hF : IsSimpleLaw F) (hG : IsSimpleLaw G)
    (h3 : Le3Law F G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (L : ℕ → Measure ℝ) (N : ℕ), L 0 = F ∧ L N = G.map (fun x => x + δ) ∧
      (∀ k ≤ N, IsSimpleLaw (L k)) ∧ ∀ k < N, ClaimStep (L k) (L (k + 1)) := by
  obtain ⟨SF, eF, hFp, hF1⟩ := simple_repr hF
  obtain ⟨SG, eG, hGp, hG1⟩ := simple_repr hG
  rw [eF, eG] at h3
  obtain ⟨hmean, hpi⟩ := le3_fmS (fun x hx => (hFp x hx).le) (fun y hy => (hGp y hy).le) h3
  obtain ⟨L, N, h0, hN, hs, hst⟩ := reach_fin hFp hGp hF1 hG1 hmean hpi hδ
  refine ⟨L, N, h0.trans eF.symm, ?_, hs, fun k hk => ⟨hs k hk.le, hst k hk⟩⟩
  have e := congrArg (fun μ : Measure ℝ => μ.map (fun x => x + δ)) eG
  rw [hN, e, map_shift_fmS]

/-- a simple law has bounded support -/
theorem simple_bdd {μ : Measure ℝ} (h : IsSimpleLaw μ) : BddSupp μ := by
  obtain ⟨-, S, hS⟩ := h
  refine ⟨∑ x ∈ S, |x|, ?_⟩
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hS
  have hx' : ¬ |x| ≤ ∑ y ∈ S, |y| := hx
  intro hxS
  exact hx' (single_le_sum (f := fun y => |y|) (fun y _ => abs_nonneg y) (mem_coe.mp hxS))

/-- **rm:prud:reach, second sentence** (from `RMPrudReach2.balanced_unreachable`): for a balanced
pair of simple laws `F ≠ G` no finite chain of ⊑-steps and increasing-convex-order steps
through laws with bounded support reaches `G`. -/
theorem reach_second (F G : Measure ℝ) (hmean : ∫ x, x ∂F = ∫ x, x ∂G)
    (hsecond : ∫ x, x ^ 2 ∂F = ∫ x, x ^ 2 ∂G) (hne : F ≠ G) :
    ¬ ∃ (L : ℕ → Measure ℝ) (N : ℕ), L 0 = F ∧ L N = G ∧
      (∀ k ≤ N, IsProbabilityMeasure (L k)) ∧ (∀ k ≤ N, BddSupp (L k)) ∧
      (∀ k < N, ClaimStep (L k) (L (k + 1)) ∨ IcxStep (L k) (L (k + 1))) := by
  rintro ⟨L, N, h0, hN, hp, hb, hs⟩
  exact balanced_unreachable F G hmean hsecond hne
    ⟨L, N, h0, hN, hp, hb, fun k hk => (hs k hk).imp_left And.right⟩

/-- **Theorem rm:prud:reach (reachability), both sentences.** -/
theorem rm_prud_reach_full :
    (∀ F G : Measure ℝ, IsSimpleLaw F → IsSimpleLaw G → Le3Law F G → ∀ δ : ℝ, 0 < δ →
      ∃ (L : ℕ → Measure ℝ) (N : ℕ), L 0 = F ∧ L N = G.map (fun x => x + δ) ∧
        (∀ k ≤ N, IsSimpleLaw (L k)) ∧ ∀ k < N, ClaimStep (L k) (L (k + 1))) ∧
    (∀ F G : Measure ℝ, IsSimpleLaw F → IsSimpleLaw G →
      ∫ x, x ∂F = ∫ x, x ∂G → ∫ x, x ^ 2 ∂F = ∫ x, x ^ 2 ∂G → F ≠ G →
      ¬ ∃ (L : ℕ → Measure ℝ) (N : ℕ), L 0 = F ∧ L N = G ∧
        (∀ k ≤ N, IsProbabilityMeasure (L k)) ∧ (∀ k ≤ N, BddSupp (L k)) ∧
        (∀ k < N, ClaimStep (L k) (L (k + 1)) ∨ IcxStep (L k) (L (k + 1)))) :=
  ⟨fun F G hF hG h3 _ hδ => reach_first F G hF hG h3 hδ,
    fun F G _ _ hm hs hne => reach_second F G hm hs hne⟩

end

end RMReach2

#print axioms RMReach2.rm_prud_reach_full
#print axioms RMReach2.reach_first
#print axioms RMReach2.reach_second
#print axioms RMReach2.reach_fin
