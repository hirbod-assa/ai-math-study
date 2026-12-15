/-
ri:T1d (Corollary "connected invariance graph", APPROACH/claims/ri.tex l.89-95; proof APPROACH/proofs/ri.tex
l.221-227). Raised from SPECIALISED (C^2, open simplex) to FULL.

Statement in words. Assume (H) (H continuous and strictly convex on the closed simplex, differentiable on its
relative interior), n ≥ 3. If the graph of invariant pairs is connected (for instance {w, w+1} invariant for all
w), then H is Shannon up to affine; conversely Shannon makes every pair invariant.

Lean (imports the modules ri2/lib/RiCore.lean (verbatim trimmed copy of the earlier LP-B2 Theorem 2.14 check),
ri2/lib/RiT1a.lean (ri:T1a, FULL) and ri2/lib/RiLog.lean (log form from two overlapping pairs under C^1)):
  * (H) = `StrictConvexOn ℝ (Δ n) H ∧ ContinuousOn H (Δ n) ∧ DiffOnS H` as in ri_T1a.lean.
  * `Invariant H i j`: the behavioural definition of the document (RiCore, unchanged).
  * Connected graph: any relation `Adj` on the states with `Relation.ReflTransGen Adj i j` for all i, j, and
    every Adj-pair i ≠ j invariant (edges may be given in either orientation).
  * "Shannon up to affine": ∃ κ > 0 and c with H x = κ Σ_w x_w log x_w + Σ_w c_w x_w on the CLOSED simplex
    (Mathlib's Real.log 0 = 0 gives 0 log 0 = 0). A constant is included, as Σ_w x_w = 1 on the simplex.
Main theorems: `T1d_full` (connected ⇒ Shannon on Δ), `T1d_path` (the example {w, w+1}), `T1d_converse`
(Shannon on Δ with κ > 0 ⇒ every pair invariant, no regularity; proof copied from the earlier LP-B2 check
T219_connected_graph.lean, `invariant_of_shannon`), and `inv_trans` (transitivity of invariance under (H), the
first part of Theorem ri:T1b, used here as a step).
Route: T1a gives the form (iii) and the ratio form; RiLog.logform_C1 (no second derivatives) gives the common
log form for overlapping invariant pairs, hence transitivity, hence all pairs invariant; then
D_{w w0} H = κ log(γ_w/γ_{w0}) + b_w for all w with one κ; H - (κ Σ γ log γ + b·γ) has zero derivative along
every segment of the open simplex, so it is constant there; continuity extends the identity to the closed
simplex; κ > 0 by strict convexity.
Differences from the document: none.
-/
import RiLog

open Finset Filter Topology

noncomputable section
namespace RiT1d
open LPB2 RiT1a RiLog

variable {n : ℕ}

lemma inv_symm {H : (Fin n → ℝ) → ℝ} {i j : Fin n} (h : Invariant H i j) : Invariant H j i := by
  intro m μ u π hμ hu hopt a
  exact (h m μ u π hμ (fun a => (hu a).symm) hopt a).symm

lemma D_swap {H : (Fin n → ℝ) → ℝ} (hreg : CkOnS 1 H) {x : Fin n → ℝ} (hx : x ∈ S n) (j k : Fin n) :
    D H k j x = - D H j k x := by
  have := hlin_of_C1 hreg x hx k j k
  rw [D_self] at this; linarith

/-- the log form for two overlapping invariant pairs, under (H) -/
lemma logform_inv (hn : 3 ≤ n) {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H)
    (hdiff : DiffOnS H) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : Invariant H i j) (h2 : Invariant H j k) :
    ∃ κ β1 β2 : ℝ, ∀ x ∈ S n, D H i j x = κ * Real.log (x i / x j) + β1 ∧
      D H j k x = κ * Real.log (x j / x k) + β2 := by
  have hreg : CkOnS 1 H := ckOnS1_of_diff (Fin.pos i) hconv.convexOn hdiff
  obtain ⟨a1, -, c1, -⟩ := T214 hconv hreg hij
  obtain ⟨a2, -, -, -⟩ := T214 hconv hreg hjk
  obtain ⟨ψ, hψ⟩ := a2 h2
  exact logform_C1 hn hreg hij hjk hik (c1 (a1 h1)) hψ

/-- **transitivity of invariance** under (H) (first part of Theorem ri:T1b, used as a step) -/
theorem inv_trans (hn : 3 ≤ n) {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H)
    (hcont : ContinuousOn H (Δ n)) (hdiff : DiffOnS H) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (h1 : Invariant H i j) (h2 : Invariant H j k) : Invariant H i k := by
  have hreg : CkOnS 1 H := ckOnS1_of_diff (Fin.pos i) hconv.convexOn hdiff
  obtain ⟨κ, β1, β2, hl⟩ := logform_inv hn hconv hdiff hij hjk hik h1 h2
  have hR : RatioForm H i k := by
    refine ⟨fun r => κ * Real.log r + (β1 + β2), fun x hx => ?_⟩
    have hlin := hlin_of_C1 hreg x hx i k j
    rw [hlin, D_swap hreg hx j k, (hl x hx).1, (hl x hx).2]
    show _ = κ * Real.log (x i / x k) + (β1 + β2)
    have hi := hx.1 i; have hj := hx.1 j; have hk := hx.1 k
    rw [Real.log_div hi.ne' hj.ne', Real.log_div hj.ne' hk.ne', Real.log_div hi.ne' hk.ne']
    ring
  exact ((T1a_iff hconv hcont hdiff hik).2.1).2 hR

/-- a connected invariance graph makes every pair invariant -/
lemma all_inv (hn : 3 ≤ n) {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H)
    (hcont : ContinuousOn H (Δ n)) (hdiff : DiffOnS H) (Adj : Fin n → Fin n → Prop)
    (hconn : ∀ i j, Relation.ReflTransGen Adj i j) (hadj : ∀ i j, Adj i j → i ≠ j → Invariant H i j) :
    ∀ i j, i ≠ j → Invariant H i j := by
  have hrel : ∀ i j, Relation.ReflTransGen Adj i j → (i = j ∨ Invariant H i j) := by
    intro i j h
    induction h with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      by_cases hbc' : b = c
      · subst hbc'; exact ih
      · have hBC := hadj b c hbc hbc'
        rcases ih with rfl | hib
        · exact Or.inr hBC
        · by_cases hic : i = c
          · exact Or.inl hic
          · by_cases hib' : i = b
            · subst hib'; exact Or.inr hBC
            · exact Or.inr (inv_trans hn hconv hcont hdiff hib' hbc' hic hib hBC)
  intro i j hij
  rcases hrel i j (hconn i j) with h | h
  · exact absurd h hij
  · exact h

/-- uniqueness of the log-affine coefficient of `D_{ab}` -/
lemma kappa_unique (hn : 1 ≤ n) {H : (Fin n → ℝ) → ℝ} {a b : Fin n} (hab : a ≠ b) {κ1 c1 κ2 c2 : ℝ}
    (h1 : ∀ x ∈ S n, D H a b x = κ1 * Real.log (x a / x b) + c1)
    (h2 : ∀ x ∈ S n, D H a b x = κ2 * Real.log (x a / x b) + c2) : κ1 = κ2 ∧ c1 = c2 := by
  have pt : ∀ r : ℝ, 0 < r → κ1 * Real.log r + c1 = κ2 * Real.log r + c2 := by
    intro r hr
    have hy : ∀ u, 0 < yr a r u := yr_pos a hr
    have hS := nrm_mem hn hy
    have hsum : ∑ u, yr a r u ≠ 0 := (Finset.sum_pos (fun u _ => hy u) ⟨a, Finset.mem_univ _⟩).ne'
    have hrat : nrm (yr a r) a / nrm (yr a r) b = r := by rw [nrm_ratio _ hsum, yr_ratio hab]
    have := (h1 _ hS).symm.trans (h2 _ hS)
    rwa [hrat] at this
  exact logaffine_eq (pt 1 one_pos) (pt _ (Real.exp_pos 1))

/-- the Shannon candidate -/
def Sh (κ : ℝ) (b : Fin n → ℝ) (x : Fin n → ℝ) : ℝ := κ * ∑ v, x v * Real.log (x v) + ∑ v, b v * x v

lemma Sh_line {κ : ℝ} {b : Fin n → ℝ} {p d : Fin n → ℝ} (hp : ∀ v, 0 < p v) :
    HasDerivAt (fun s : ℝ => Sh κ b (p + s • d))
      (κ * ∑ v, d v * (Real.log (p v) + 1) + ∑ v, b v * d v) 0 := by
  have hterm : ∀ v, HasDerivAt (fun s : ℝ => (p + s • d) v * Real.log ((p + s • d) v))
      (d v * (Real.log (p v) + 1)) 0 := by
    intro v
    have hl : HasDerivAt (fun s : ℝ => (p + s • d) v) (d v) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (d v)).const_add (p v)
    have hpv : (p + (0:ℝ) • d) v = p v := by simp
    have hlog := hl.log (by rw [hpv]; exact (hp v).ne')
    have := hl.mul hlog
    convert this using 1
    rw [hpv]; field_simp [(hp v).ne'] <;> ring
  have hlin : ∀ v, HasDerivAt (fun s : ℝ => b v * (p + s • d) v) (b v * d v) 0 := by
    intro v
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (d v)).const_add (p v)).const_mul (b v)
  have h1 := (HasDerivAt.sum (u := Finset.univ) (fun v _ => hterm v)).const_mul κ
  have h2 := HasDerivAt.sum (u := Finset.univ) (fun v _ => hlin v)
  have := h1.add h2
  convert this using 1
  funext s; simp only [Sh, Pi.add_apply, Finset.sum_apply]

lemma Sh_continuous (κ : ℝ) (b : Fin n → ℝ) : Continuous (Sh κ b) := by
  unfold Sh
  have : ∀ v : Fin n, Continuous (fun x : Fin n → ℝ => x v * Real.log (x v)) :=
    fun v => Real.continuous_mul_log.comp (continuous_apply v)
  fun_prop

/-- **Corollary ri:T1d**: a connected invariance graph forces the Shannon form on the closed simplex. -/
theorem T1d_full (hn : 3 ≤ n) {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H)
    (hcont : ContinuousOn H (Δ n)) (hdiff : DiffOnS H) (Adj : Fin n → Fin n → Prop)
    (hconn : ∀ i j, Relation.ReflTransGen Adj i j) (hadj : ∀ i j, Adj i j → i ≠ j → Invariant H i j) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c : Fin n → ℝ, ∀ x ∈ Δ n,
      H x = κ * ∑ w, x w * Real.log (x w) + ∑ w, c w * x w := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hreg : CkOnS 1 H := ckOnS1_of_diff (by omega) hconv.convexOn hdiff
  have hall := all_inv hn hconv hcont hdiff Adj hconn hadj
  set w0 : Fin n := ⟨0, by omega⟩
  set w1 : Fin n := ⟨1, by omega⟩
  set w2 : Fin n := ⟨2, by omega⟩
  have h01 : w1 ≠ w0 := by simp [w0, w1, Fin.ext_iff]
  have h02 : w0 ≠ w2 := by simp [w0, w2, Fin.ext_iff]
  have h12 : w1 ≠ w2 := by simp [w1, w2, Fin.ext_iff]
  obtain ⟨κ, β, β', hbase⟩ := logform_inv hn hconv hdiff h01 h02 h12 (hall _ _ h01) (hall _ _ h02)
  -- every `D_{w w0}` has the log form with the same `κ`
  have hD : ∀ w, ∃ bw : ℝ, ∀ x ∈ S n, D H w w0 x = κ * Real.log (x w / x w0) + bw := by
    intro w
    by_cases hw0 : w = w0
    · refine ⟨0, fun x hx => ?_⟩
      rw [hw0, D_self, div_self (hx.1 w0).ne', Real.log_one]; ring
    by_cases hw1 : w = w1
    · exact ⟨β, fun x hx => by rw [hw1]; exact (hbase x hx).1⟩
    · obtain ⟨κ', b1, b2, hl⟩ := logform_inv hn hconv hdiff hw0 (Ne.symm h01) hw1
        (hall _ _ hw0) (hall _ _ (Ne.symm h01))
      -- `D_{w0 w1}` in two ways
      have hA : ∀ x ∈ S n, D H w0 w1 x = κ' * Real.log (x w0 / x w1) + b2 := fun x hx => (hl x hx).2
      have hB : ∀ x ∈ S n, D H w0 w1 x = κ * Real.log (x w0 / x w1) + (-β) := by
        intro x hx
        rw [D_swap hreg hx w1 w0, (hbase x hx).1]
        have hi := hx.1 w0; have hj := hx.1 w1
        rw [Real.log_div hi.ne' hj.ne', Real.log_div hj.ne' hi.ne']; ring
      have hk := (kappa_unique hn1 (Ne.symm h01) hA hB).1
      exact ⟨b1, fun x hx => by rw [(hl x hx).1, hk]⟩
  choose b hb using hD
  set c0 : Fin n → ℝ := fun _ => 1 / (n:ℝ)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc0 : c0 ∈ S n := by
    refine ⟨fun w => by simp [c0]; positivity, ?_⟩
    simp only [c0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hb0 : b w0 = 0 := by
    have := hb w0 c0 hc0
    rw [D_self, div_self (hc0.1 w0).ne', Real.log_one] at this
    linarith
  -- `H - Sh` is constant on the open simplex
  obtain ⟨U, hU, hSU, G, hG, hHG⟩ := hdiff
  have hconst : ∀ x ∈ S n, ∀ y ∈ S n, H x - Sh κ b x = H y - Sh κ b y := by
    intro x hx y hy
    set d := y - x with hd
    have hdsum : ∑ w, d w = 0 := by simp [hd, Finset.sum_sub_distrib, hx.2, hy.2]
    set f : ℝ → ℝ := fun τ => H (x + τ • d) - Sh κ b (x + τ • d) with hf
    have hmem : ∀ τ ∈ Set.Icc (0:ℝ) 1, x + τ • d ∈ S n := by
      intro τ hτ
      have : x + τ • d = (1 - τ) • x + τ • y := by
        funext w; simp [hd]; ring
      rw [this]
      rcases hτ.1.lt_or_eq with h0 | h0
      · rcases hτ.2.lt_or_eq with h1 | h1
        · exact convex_S n hx hy (by linarith) h0.le (by ring)
        · rw [h1]; simpa using hy
      · rw [← h0]; simpa using hx
    have hderiv : ∀ τ ∈ Set.Icc (0:ℝ) 1, HasDerivAt f 0 τ := by
      intro τ hτ
      set p := x + τ • d with hp
      have hpS := hmem τ hτ
      have hH := hasDerivAt_line hU hSU hG hHG hpS hdsum
      have hS := Sh_line (κ := κ) (b := b) (d := d) hpS.1
      have hsum := hH.sub hS
      -- the derivative vanishes
      have hzero : fderiv ℝ G p d - (κ * ∑ v, d v * (Real.log (p v) + 1) + ∑ v, b v * d v) = 0 := by
        have hGx : fderiv ℝ G p d = ∑ w, d w * fderiv ℝ G p (e w w0) := clm_decomp _ d hdsum w0
        have hGx' : fderiv ℝ G p d = ∑ w, d w * (κ * Real.log (p w / p w0) + b w) := by
          rw [hGx]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [← D_eq_fderiv hU hSU hG hHG w w0 hpS, hb w p hpS]
        rw [hGx']
        have hlog : ∀ w, Real.log (p w / p w0) = Real.log (p w) - Real.log (p w0) :=
          fun w => Real.log_div (hpS.1 w).ne' (hpS.1 w0).ne'
        simp only [hlog, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        have e1 : ∑ w, d w * (κ * Real.log (p w0)) = 0 := by
          rw [← Finset.sum_mul, hdsum, zero_mul]
        have e2 : ∑ w, κ * (d w * 1) = 0 := by simp [← Finset.mul_sum, hdsum]
        rw [e1, e2]
        have e3 : ∑ w, d w * (κ * Real.log (p w)) = ∑ w, κ * (d w * Real.log (p w)) :=
          Finset.sum_congr rfl (fun w _ => by ring)
        have e4 : ∑ w, d w * b w = ∑ w, b w * d w := Finset.sum_congr rfl (fun w _ => by ring)
        rw [e3, e4]; ring
      rw [hzero] at hsum
      -- shift to `τ`
      have h0 : τ - τ = 0 := sub_self τ
      have hsum' : HasDerivAt (fun s => H (p + s • d) - Sh κ b (p + s • d)) 0 (τ - τ) := by
        rw [h0]; exact hsum
      have := HasDerivAt.comp_sub_const τ τ hsum'
      convert this using 1
      funext s
      simp only [Function.comp, hf, hp]
      have : x + s • d = x + τ • d + (s - τ) • d := by funext w; simp; ring
      rw [this]
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0:ℝ)) (zero_lt_one)
      (fun τ hτ => (hderiv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => hderiv τ ⟨hτ.1.le, hτ.2.le⟩)
    have h01 : f 1 = f 0 := by
      have := hc.symm
      rw [sub_zero, div_one, sub_eq_zero] at this
      exact this
    simp only [hf, one_smul, zero_smul, add_zero, hd, add_sub_cancel] at h01
    exact h01.symm
  -- the constant
  set C := H c0 - Sh κ b c0 with hC
  have hHS : ∀ x ∈ S n, H x = Sh κ b x + C := by
    intro x hx; have := hconst x hx c0 hc0; rw [hC]; linarith
  -- extension to the closed simplex
  have hHΔ : ∀ x ∈ Δ n, H x = Sh κ b x + C := by
    intro x hx
    have hseg0 : seg c0 x 0 = x := by simp [seg]
    have hT : Tendsto (seg c0 x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
      have := ((seg_cont c0 x).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [hseg0] at this
    have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
    have hTΔ : Tendsto (seg c0 x) (𝓝[>] (0:ℝ)) (𝓝[Δ n] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hT, hev.mono (fun s hs => seg_mem_Δ hc0 hx hs.1.le hs.2.le)⟩
    have h1 : Tendsto (fun s => H (seg c0 x s)) (𝓝[>] 0) (𝓝 (H x)) := (hcont x hx).tendsto.comp hTΔ
    have h2 : Tendsto (fun s => Sh κ b (seg c0 x s) + C) (𝓝[>] 0) (𝓝 (Sh κ b x + C)) :=
      (((Sh_continuous κ b).tendsto x).comp hT).add_const C
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hev] with s hs
    exact (hHS _ (seg_mem_S hc0 hx hs.1 hs.2.le)).symm
  -- κ > 0 by strict convexity
  have hκ : 0 < κ := by
    by_contra hneg
    push_neg at hneg
    have hy2 : ∀ u, 0 < yr w0 2 u := yr_pos w0 (by norm_num)
    have hy3 : ∀ u, 0 < yr w0 3 u := yr_pos w0 (by norm_num)
    set p := nrm (yr w0 2); set q := nrm (yr w0 3)
    have hp := nrm_mem hn1 hy2
    have hq := nrm_mem hn1 hy3
    have hpq : p ≠ q := by
      intro h
      have r2 : p w0 / p w1 = 2 := by
        rw [nrm_ratio _ (Finset.sum_pos (fun u _ => hy2 u) ⟨w0, Finset.mem_univ _⟩).ne', yr_ratio h01.symm]
      have r3 : q w0 / q w1 = 3 := by
        rw [nrm_ratio _ (Finset.sum_pos (fun u _ => hy3 u) ⟨w0, Finset.mem_univ _⟩).ne', yr_ratio h01.symm]
      rw [h] at r2; rw [r2] at r3; norm_num at r3
    have hs := hconv.2 (S_sub_Δ hp) (S_sub_Δ hq) hpq (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
      (by norm_num)
    have hm : (1/2 : ℝ) • p + (1/2 : ℝ) • q ∈ Δ n :=
      S_sub_Δ (convex_S n hp hq (by norm_num) (by norm_num) (by norm_num))
    rw [hHΔ _ hm, hHΔ _ (S_sub_Δ hp), hHΔ _ (S_sub_Δ hq)] at hs
    simp only [Sh, smul_eq_mul] at hs
    -- convexity of `x log x` coordinatewise
    have hconvsum : ∑ v, ((1/2 : ℝ) • p + (1/2 : ℝ) • q) v * Real.log (((1/2 : ℝ) • p + (1/2 : ℝ) • q) v)
        ≤ (1/2) * ∑ v, p v * Real.log (p v) + (1/2) * ∑ v, q v * Real.log (q v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun v _ => ?_)
      have := Real.convexOn_mul_log.2 (show p v ∈ Set.Ici (0:ℝ) from (hp.1 v).le)
        (show q v ∈ Set.Ici (0:ℝ) from (hq.1 v).le) (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      simpa [smul_eq_mul] using this
    have hlin : ∑ v, b v * ((1/2 : ℝ) • p + (1/2 : ℝ) • q) v =
        (1/2) * ∑ v, b v * p v + (1/2) * ∑ v, b v * q v := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hmul := mul_le_mul_of_nonpos_left hconvsum hneg
    try simp only [smul_eq_mul] at hlin hmul
    rw [hlin] at hs
    nlinarith
  refine ⟨κ, hκ, fun w => b w + C, fun x hx => ?_⟩
  rw [hHΔ x hx]
  simp only [Sh, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, mul_one]
  ring

/-! ### The example `{w, w+1}` and the converse -/

def PathAdj (i j : Fin n) : Prop := j.val = i.val + 1 ∨ i.val = j.val + 1

theorem path_connected : ∀ i j : Fin n, Relation.ReflTransGen PathAdj i j := by
  have hadj : ∀ a b : Fin n, PathAdj a b → PathAdj b a := by
    intro a b h; rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hsymm : ∀ a b : Fin n, Relation.ReflTransGen PathAdj a b → Relation.ReflTransGen PathAdj b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hadj _ _ hbc) ih
  have h0 : ∀ (m : ℕ) (hm : m < n), Relation.ReflTransGen PathAdj (⟨0, by omega⟩ : Fin n) ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hm
      exact (ih (by omega)).tail (Or.inl rfl)
  intro i j
  have hn : 0 < n := Fin.pos i
  exact (hsymm _ _ (h0 i.val i.isLt)).trans (h0 j.val j.isLt)

/-- **Corollary ri:T1d, the example**: all pairs `{w, w+1}` invariant ⇒ Shannon up to affine on `Δ`. -/
theorem T1d_path (hn : 3 ≤ n) {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H)
    (hcont : ContinuousOn H (Δ n)) (hdiff : DiffOnS H)
    (hpath : ∀ i j : Fin n, j.val = i.val + 1 → Invariant H i j) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ c : Fin n → ℝ, ∀ x ∈ Δ n,
      H x = κ * ∑ w, x w * Real.log (x w) + ∑ w, c w * x w := by
  refine T1d_full hn hconv hcont hdiff PathAdj path_connected (fun i j h _ => ?_)
  rcases h with h | h
  · exact hpath i j h
  · exact inv_symm (hpath j i h)

lemma mul_log_div {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    a * Real.log (a / σ) = a * Real.log a - a * Real.log σ := by
  rcases ha.lt_or_eq with ha | ha
  · rw [Real.log_div ha.ne' hσ.ne']; ring
  · rw [← ha]; simp

lemma binent_strictConvex (κ : ℝ) (hκ : 0 < κ) (ci cj : ℝ) :
    StrictConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ =>
      κ * (t * Real.log t + (1 - t) * Real.log (1 - t)) + (ci * t + cj * (1 - t))) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hne a b ha hb hab => ?_⟩
  have h1 := Real.strictConvexOn_mul_log.2 (show x ∈ Set.Ici (0:ℝ) from hx.1)
    (show y ∈ Set.Ici (0:ℝ) from hy.1) hne ha hb hab
  have h2 := Real.convexOn_mul_log.2 (show 1 - x ∈ Set.Ici (0:ℝ) by simp; exact hx.2)
    (show 1 - y ∈ Set.Ici (0:ℝ) by simp; exact hy.2) ha.le hb.le hab
  have e : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
    have : b = 1 - a := by linarith
    subst this; ring
  simp only [smul_eq_mul] at h1 h2 ⊢
  rw [e]
  have hb' : b = 1 - a := by linarith
  have := mul_lt_mul_of_pos_left h1 hκ
  have := mul_le_mul_of_nonneg_left h2 hκ.le
  subst hb'
  nlinarith

/-- **converse of Corollary ri:T1d** (verbatim from the earlier LP-B2 check `invariant_of_shannon`): a
Shannon generator up to affine on the closed simplex, κ > 0, makes every pair invariant; no regularity. -/
theorem T1d_converse {H : (Fin n → ℝ) → ℝ} {κ : ℝ} (hκ : 0 < κ) {c : Fin n → ℝ}
    (hH : ∀ x ∈ Δ n, H x = κ * ∑ w, x w * Real.log (x w) + ∑ w, c w * x w) :
    ∀ i j : Fin n, i ≠ j → Invariant H i j := by
  intro i j hij
  apply invariant_of_pairForm hij
  refine ⟨fun t => κ * (t * Real.log t + (1 - t) * Real.log (1 - t)) + (c i * t + c j * (1 - t)),
    fun σ o => κ * (σ * Real.log σ) + ∑ w, (κ * (o w * Real.log (o w)) + c w * o w),
    binent_strictConvex κ hκ (c i) (c j), fun x hx => ?_⟩
  rw [hH x hx]
  beta_reduce
  have hxi := hx.1 i; have hxj := hx.1 j
  have hsplit : ∑ w, (κ * (x w * Real.log (x w)) + c w * x w) -
      ∑ w, (κ * (outside i j x w * Real.log (outside i j x w)) + c w * outside i j x w) =
      (κ * (x i * Real.log (x i)) + c i * x i) + (κ * (x j * Real.log (x j)) + c j * x j) := by
    rw [← Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_add i j hij (fun w hw => by simp [outside, hw.1, hw.2])]
    simp [outside]
  have hsum : κ * ∑ w, x w * Real.log (x w) + ∑ w, c w * x w =
      ∑ w, (κ * (x w * Real.log (x w)) + c w * x w) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum]
  set σ := x i + x j with hσ_def
  rcases (add_nonneg hxi hxj).lt_or_eq with hσ | hσ
  · have hσne : σ ≠ 0 := hσ.ne'
    have e2 : 1 - x i / σ = x j / σ := by
      rw [eq_div_iff hσne, sub_mul, div_mul_cancel₀ _ hσne, one_mul, hσ_def]; ring
    rw [e2]
    have l1 := mul_log_div hxi hσ
    have l2 := mul_log_div hxj hσ
    have : σ * (κ * (x i / σ * Real.log (x i / σ) + x j / σ * Real.log (x j / σ)) +
        (c i * (x i / σ) + c j * (x j / σ))) =
        κ * (x i * Real.log (x i / σ) + x j * Real.log (x j / σ)) + (c i * x i + c j * x j) := by
      field_simp
    rw [this, l1, l2]
    have hσs : σ * Real.log σ = x i * Real.log σ + x j * Real.log σ := by rw [hσ_def]; ring
    rw [hσs]
    linarith
  · have h0i : x i = 0 := by linarith
    have h0j : x j = 0 := by linarith
    have hσ0 : σ = 0 := hσ.symm
    rw [hσ0]
    simp only [zero_mul, Real.log_zero, mul_zero, zero_add]
    have : (κ * (x i * Real.log (x i)) + c i * x i) + (κ * (x j * Real.log (x j)) + c j * x j) = 0 := by
      rw [h0i, h0j]; simp
    linarith

end RiT1d

#print axioms RiT1d.T1d_full
#print axioms RiT1d.T1d_path
#print axioms RiT1d.T1d_converse
#print axioms RiT1d.inv_trans
#print axioms RiLog.logform_C1
