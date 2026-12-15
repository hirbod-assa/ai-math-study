/-
# rm:pool:thm — pure real-analysis backbone

`ROOT/APPROACH/claims/rm.tex`, Theorem `rm:pool:thm` (subsection `rm:pool`); proof in
`ROOT/APPROACH/proofs/rm.tex`, subsection `rmP:pool`.

This file is independent of probability theory: it is pure finite-dimensional real analysis
about a function `g : (ι → ℝ) → ℝ`, where `ι` plays the role of the (finite) set of scenarios
`{1,…,s}`. It formalises:

* `CStar`       : condition (C*).
* `CondF`       : the functional inequality (F) (Lemma rmP:pool:identity's consequence, used
                  in the necessity direction (iv) ⇒ (v)).
* `one_var_concave` : Lemma rmP:pool:conc (the one-variable lemma).
* `Ftocstar`    : Lemma rmP:pool:Ftocstar ((F) implies (C*)), the real-analysis heart of the
                  necessity direction.
* `cstar_four_point` : Lemma rmP:pool:four (the four-point inequality from (C*)), the
                  real-analysis heart of the sufficiency direction.

No admissible sequence, no measure, no probability enters this file.
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

noncomputable section
open Set Filter Topology Finset

namespace RMPoolReal

/-! ## Part 0: convex combinations stay in a closed interval -/

theorem combo_mem_Icc {lo hi x y a : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : a * x + (1 - a) * y ∈ Icc lo hi := by
  obtain ⟨hxlo, hxhi⟩ := hx
  obtain ⟨hylo, hyhi⟩ := hy
  have hb0 : 0 ≤ 1 - a := by linarith
  constructor
  · nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hxlo), mul_nonneg hb0 (sub_nonneg.mpr hylo)]
  · nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hxhi), mul_nonneg hb0 (sub_nonneg.mpr hyhi)]

/-! ## Part 1: midpoint concavity on a closed interval implies `ConcaveOn` there -/

/-- Document's Step 2: dyadic Jensen, by induction on the level `n`. -/
private theorem dyadic_jensen {f : ℝ → ℝ} {lo hi x y : ℝ}
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi)
    (hmid : ∀ a b, a ∈ Icc lo hi → b ∈ Icc lo hi → (f a + f b) / 2 ≤ f ((a + b) / 2)) :
    ∀ n : ℕ, ∀ m : ℕ, m ≤ 2 ^ n →
      ((m : ℝ) / ((2 ^ n : ℕ) : ℝ)) * f x + (1 - (m : ℝ) / ((2 ^ n : ℕ) : ℝ)) * f y ≤
        f (((m : ℝ) / ((2 ^ n : ℕ) : ℝ)) * x + (1 - (m : ℝ) / ((2 ^ n : ℕ) : ℝ)) * y) := by
  intro n
  induction n with
  | zero =>
    intro m hm
    simp only [pow_zero] at hm ⊢
    interval_cases m <;> norm_num
  | succ n ih =>
    intro m hm
    have hpow : (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    have hNpos : (0 : ℕ) < 2 ^ n := pow_pos (by norm_num) n
    have hNR : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hNpos
    rcases Nat.even_or_odd m with ⟨m', hm'⟩ | ⟨m', hm'⟩
    · -- even case, `m = m' + m'`
      have hm'le : m' ≤ 2 ^ n := by omega
      have key := ih m' hm'le
      have hcastm : (m : ℝ) = 2 * (m' : ℝ) := by rw [hm']; push_cast; ring
      have hcastN : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * ((2 ^ n : ℕ) : ℝ) := by
        rw [hpow]; push_cast; ring
      have hNne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := ne_of_gt hNR
      have heqw : (m : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) = (m' : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
        rw [hcastm, hcastN]; field_simp
      rw [heqw]; exact key
    · -- odd case, `m = 2 * m' + 1`
      have hm'1 : m' ≤ 2 ^ n := by omega
      have hm'2 : m' + 1 ≤ 2 ^ n := by omega
      have key1 := ih m' hm'1
      have key2 := ih (m' + 1) hm'2
      have hcastm1 : ((m' + 1 : ℕ) : ℝ) = (m' : ℝ) + 1 := by push_cast; ring
      rw [hcastm1] at key2
      set N : ℝ := ((2 ^ n : ℕ) : ℝ) with hNdef
      set a1 : ℝ := (m' : ℝ) / N with ha1def
      set a2 : ℝ := ((m' : ℝ) + 1) / N with ha2def
      have ha1_0 : 0 ≤ a1 := by rw [ha1def]; positivity
      have ha1_1 : a1 ≤ 1 := by
        rw [ha1def, div_le_one hNR, hNdef]; exact_mod_cast hm'1
      have ha2_0 : 0 ≤ a2 := by rw [ha2def]; positivity
      have ha2_1 : a2 ≤ 1 := by
        rw [ha2def, div_le_one hNR, hNdef]; exact_mod_cast hm'2
      have hz1mem : a1 * x + (1 - a1) * y ∈ Icc lo hi := combo_mem_Icc hx hy ha1_0 ha1_1
      have hz2mem : a2 * x + (1 - a2) * y ∈ Icc lo hi := combo_mem_Icc hx hy ha2_0 ha2_1
      have hmidpoint : ((a1 * x + (1 - a1) * y) + (a2 * x + (1 - a2) * y)) / 2
          = ((a1 + a2) / 2) * x + (1 - (a1 + a2) / 2) * y := by ring
      have hNne : N ≠ 0 := ne_of_gt hNR
      have hm12 : (a1 + a2) / 2 = (m : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) := by
        have hcastm : (m : ℝ) = 2 * (m' : ℝ) + 1 := by exact_mod_cast hm'
        have hcastN : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * N := by
          rw [hpow, hNdef]; push_cast; ring
        rw [ha1def, ha2def, hcastN, hcastm]; field_simp; ring
      have step := hmid _ _ hz1mem hz2mem
      rw [hmidpoint, hm12] at step
      have hfinal : ((a1 * f x + (1 - a1) * f y) + (a2 * f x + (1 - a2) * f y)) / 2
          = ((a1 + a2) / 2) * f x + (1 - (a1 + a2) / 2) * f y := by ring
      rw [hm12] at hfinal
      linarith [key1, key2, step, hfinal]

/-- Document's Step 2, extended by monotonicity from dyadic to every real weight, for `x ≤ y`. -/
private theorem jensen_real_of_le {f : ℝ → ℝ} {lo hi : ℝ}
    (hmono : MonotoneOn f (Icc lo hi))
    (hmid : ∀ a b, a ∈ Icc lo hi → b ∈ Icc lo hi → (f a + f b) / 2 ≤ f ((a + b) / 2))
    {x y : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (hxy : x ≤ y) :
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a * f x + b * f y ≤ f (a * x + b * y) := by
  intro a b ha hb hab
  have hb' : b = 1 - a := by linarith
  subst hb'
  have ha1 : a ≤ 1 := by linarith
  -- dyadic weights `w n ≥ a`, converging to `a`, approximating from above
  set w : ℕ → ℝ := fun n => ((⌈a * 2 ^ n⌉₊ : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) with hwdef
  have hNR : ∀ n, (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := fun n => by positivity
  have hmnat : ∀ n, (⌈a * 2 ^ n⌉₊ : ℕ) ≤ 2 ^ n := by
    intro n
    apply Nat.ceil_le.mpr
    have : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
    rw [this]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n]
  have hwge : ∀ n, a ≤ w n := by
    intro n
    simp only [hwdef]
    rw [le_div_iff₀ (hNR n)]
    have : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
    rw [this]
    exact Nat.le_ceil _
  have hwlt : ∀ n, w n < a + 1 / ((2 ^ n : ℕ) : ℝ) := by
    intro n
    simp only [hwdef]
    have hnn : (0:ℝ) ≤ a * 2 ^ n := by positivity
    have hceil := Nat.ceil_lt_add_one hnn
    have heq2 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
    rw [div_lt_iff₀ (hNR n), heq2]
    have hmul : (a + 1 / (2:ℝ) ^ n) * (2:ℝ) ^ n = a * 2 ^ n + 1 := by field_simp
    rw [hmul]; exact hceil
  have htendsto : Tendsto w atTop (𝓝 a) := by
    have h1 : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ => a + 1 / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 a) := by
      have : Tendsto (fun n : ℕ => (1:ℝ) / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 0) := by
        have heq : (fun n : ℕ => (1:ℝ) / ((2 ^ n : ℕ) : ℝ)) = fun n : ℕ => (1/2:ℝ) ^ n := by
          funext n
          have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
          rw [hcast, div_pow, one_pow]
        rw [heq]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h1.add this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
      (fun n => hwge n) (fun n => (hwlt n).le)
  -- `m n := ⌈a * 2^n⌉₊ ≤ 2^n`, so dyadic_jensen applies
  have hdyadic : ∀ n, (w n) * f x + (1 - w n) * f y ≤ f (w n * x + (1 - w n) * y) :=
    fun n => dyadic_jensen hx hy hmid n (⌈a * 2 ^ n⌉₊) (hmnat n)
  -- the `w n`-combination point is ≤ the `a`-combination point (since `x ≤ y`, `w n ≥ a`)
  have hcomborder : ∀ n, w n * x + (1 - w n) * y ≤ a * x + (1 - a) * y := by
    intro n
    nlinarith [hwge n]
  have hcomboA : a * x + (1 - a) * y ∈ Icc lo hi := combo_mem_Icc hx hy ha (by linarith)
  have hwle1 : ∀ n, w n ≤ 1 := by
    intro n
    simp only [hwdef]
    rw [div_le_one (hNR n)]
    exact_mod_cast hmnat n
  have hw0 : ∀ n, 0 ≤ w n := fun n => le_trans ha (hwge n)
  have hcomboW : ∀ n, w n * x + (1 - w n) * y ∈ Icc lo hi :=
    fun n => combo_mem_Icc hx hy (hw0 n) (hwle1 n)
  have hmonoapp : ∀ n, f (w n * x + (1 - w n) * y) ≤ f (a * x + (1 - a) * y) :=
    fun n => hmono (hcomboW n) hcomboA (hcomborder n)
  have hbound : ∀ n, w n * f x + (1 - w n) * f y ≤ f (a * x + (1 - a) * y) :=
    fun n => (hdyadic n).trans (hmonoapp n)
  have htendsto2 : Tendsto (fun n => w n * f x + (1 - w n) * f y) atTop
      (𝓝 (a * f x + (1 - a) * f y)) := by
    have := htendsto.mul (tendsto_const_nhds (x := f x))
    have h2 := (tendsto_const_nhds (x := (1:ℝ))).sub htendsto
    have h3 := h2.mul (tendsto_const_nhds (x := f y))
    simpa using this.add h3
  exact le_of_tendsto htendsto2 (Eventually.of_forall hbound)

/-- Midpoint concavity (for pairs inside `Icc lo hi`) plus monotonicity on `Icc lo hi` imply
`ConcaveOn` on `Icc lo hi`. -/
theorem concaveOn_Icc_of_midpoint {f : ℝ → ℝ} {lo hi : ℝ}
    (hmono : MonotoneOn f (Icc lo hi))
    (hmid : ∀ a b, a ∈ Icc lo hi → b ∈ Icc lo hi → (f a + f b) / 2 ≤ f ((a + b) / 2)) :
    ConcaveOn ℝ (Icc lo hi) f := by
  refine ⟨convex_Icc lo hi, ?_⟩
  intro x hx y hy a b ha hb hab
  rcases le_total x y with hxy | hyx
  · exact jensen_real_of_le hmono hmid hx hy hxy a b ha hb hab
  · have hswap := jensen_real_of_le hmono hmid hy hx hyx b a hb ha (by linarith)
    have heq1 : b * f y + a * f x = a * f x + b * f y := by ring
    have heq2 : b * y + a * x = a * x + b * y := by ring
    rwa [heq1, heq2] at hswap

/-! ## Part 2: local concavity patched into global concavity on `Ioo 0 1` -/

/-- Step 4 (the genuine "local to global" patching argument), for an ordered pair `x < y`. -/
private theorem patch_lt {f : ℝ → ℝ}
    (hloc : ∀ u0 ∈ Ioo (0:ℝ) 1, ∃ r > 0, Icc (u0 - r) (u0 + r) ⊆ Ioo (0:ℝ) 1 ∧
        ConcaveOn ℝ (Icc (u0 - r) (u0 + r)) f)
    (hcont : ContinuousOn f (Ioo (0:ℝ) 1))
    {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) (hxy : x < y) :
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a * f x + b * f y ≤ f (a * x + b * y) := by
  intro a b ha hb hab
  · -- Step 4: the genuine "local to global" patching argument
    set chi : ℝ → ℝ := fun t => f x + (f y - f x) / (y - x) * (t - x) with hchidef
    set psi : ℝ → ℝ := fun t => f t - chi t with hpsidef
    have hyx_ne : y - x ≠ 0 := by intro h; linarith [sub_eq_zero.mp h]
    have hchix : chi x = f x := by simp only [hchidef]; ring
    have hchiy : chi y = f y := by simp only [hchidef]; field_simp; ring
    have hpsix : psi x = 0 := by simp only [hpsidef]; rw [hchix]; ring
    have hpsiy : psi y = 0 := by simp only [hpsidef]; rw [hchiy]; ring
    have hIccsub : Icc x y ⊆ Ioo (0:ℝ) 1 := by
      intro t ht
      exact ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩
    have hcontf : ContinuousOn f (Icc x y) := hcont.mono hIccsub
    have hcontchi : ContinuousOn chi (Icc x y) := by
      have : Continuous chi := by
        rw [hchidef]; fun_prop
      exact this.continuousOn
    have hcontpsi : ContinuousOn psi (Icc x y) := hcontf.sub hcontchi
    -- global minimiser of psi on `Icc x y`
    obtain ⟨c, hcmem, hcmin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy.le) hcontpsi
    set v : ℝ := psi c with hvdef
    -- leftmost global minimiser
    have hSclosed : IsClosed (Icc x y ∩ psi ⁻¹' {v}) :=
      hcontpsi.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hScompact : IsCompact (Icc x y ∩ psi ⁻¹' {v}) :=
      IsCompact.of_isClosed_subset isCompact_Icc hSclosed Set.inter_subset_left
    have hSne : (Icc x y ∩ psi ⁻¹' {v}).Nonempty := ⟨c, hcmem, by simp [hvdef]⟩
    obtain ⟨c0, hc0mem, hc0min⟩ :=
      hScompact.exists_isMinOn hSne (continuousOn_id (s := Icc x y ∩ psi ⁻¹' {v}))
    have hc0S : c0 ∈ Icc x y ∩ psi ⁻¹' {v} := hc0mem
    have hc0val : psi c0 = v := hc0S.2
    have hc0_global_min : ∀ t ∈ Icc x y, v ≤ psi t := fun t ht => hcmin ht
    by_cases hneg : v < 0
    · exfalso
      have hc0_ne_x : c0 ≠ x := by
        intro h; rw [h, hpsix] at hc0val; linarith [hc0val.symm ▸ hneg]
      have hc0_ne_y : c0 ≠ y := by
        intro h; rw [h, hpsiy] at hc0val; linarith [hc0val.symm ▸ hneg]
      have hc0x : x < c0 := lt_of_le_of_ne hc0S.1.1 (Ne.symm hc0_ne_x)
      have hc0y : c0 < y := lt_of_le_of_ne hc0S.1.2 hc0_ne_y
      have hc0Ioo01 : c0 ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le hx.1 hc0S.1.1, lt_of_le_of_lt hc0S.1.2 hy.2⟩
      obtain ⟨r, hr, _hsub2, hconcloc⟩ := hloc c0 hc0Ioo01
      set eps : ℝ := min r (min (c0 - x) (y - c0)) / 2 with hepsdef
      have heps_pos : 0 < eps := by
        rw [hepsdef]; positivity
      have heps_r : eps < r := by
        rw [hepsdef]
        have : min r (min (c0 - x) (y - c0)) ≤ r := min_le_left _ _
        linarith [heps_pos]
      have heps_x : eps < c0 - x := by
        rw [hepsdef]
        have : min r (min (c0 - x) (y - c0)) ≤ c0 - x := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith [heps_pos]
      have heps_y : eps < y - c0 := by
        rw [hepsdef]
        have : min r (min (c0 - x) (y - c0)) ≤ y - c0 :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        linarith [heps_pos]
      have hmemL : c0 - eps ∈ Icc (c0 - r) (c0 + r) := by constructor <;> linarith
      have hmemR : c0 + eps ∈ Icc (c0 - r) (c0 + r) := by constructor <;> linarith
      have hmemC : c0 ∈ Icc (c0 - r) (c0 + r) := by constructor <;> linarith
      have hmemLxy : c0 - eps ∈ Icc x y := by constructor <;> linarith
      have hmemRxy : c0 + eps ∈ Icc x y := by constructor <;> linarith
      have hchiaffine : chi ((c0 - eps + (c0 + eps)) / 2) = (chi (c0 - eps) + chi (c0 + eps)) / 2 := by
        rw [hchidef]; ring_nf
      have hmidptEq : (c0 - eps + (c0 + eps)) / 2 = c0 := by ring
      have hpsiconc : ConcaveOn ℝ (Icc (c0 - r) (c0 + r)) psi := by
        have hchiconvex : ConvexOn ℝ (Icc (c0 - r) (c0 + r)) chi := by
          refine ⟨convex_Icc _ _, ?_⟩
          intro p _ q _ a' b' ha' hb' hab'
          simp only [smul_eq_mul]
          have heq : a' * chi p + b' * chi q = chi (a' * p + b' * q) := by
            simp only [hchidef]
            have hb'' : b' = 1 - a' := by linarith
            rw [hb'']; ring
          linarith [heq]
        exact hconcloc.sub hchiconvex
      have hJensenAt : (psi (c0 - eps) + psi (c0 + eps)) / 2 ≤ psi c0 := by
        have hhalf0 : (0:ℝ) ≤ 1/2 := by norm_num
        have hhalfsum : (1:ℝ)/2 + 1/2 = 1 := by norm_num
        have hJ := hpsiconc.2 hmemL hmemR hhalf0 hhalf0 hhalfsum
        simp only [smul_eq_mul] at hJ
        have heqpt : (1:ℝ)/2 * (c0 - eps) + (1:ℝ)/2 * (c0 + eps) = c0 := by ring
        rw [heqpt] at hJ
        linarith [hJ]
      have hleft_gt : psi c0 < psi (c0 - eps) := by
        have hne : c0 - eps ∉ Icc x y ∩ psi ⁻¹' {v} := by
          intro hmem
          have hmin := hc0min hmem
          simp only [id, Set.mem_setOf_eq] at hmin
          linarith [heps_pos, hmin]
        have hge : v ≤ psi (c0 - eps) := hc0_global_min _ hmemLxy
        have hne2 : psi (c0 - eps) ≠ v := by
          intro heq
          exact hne ⟨hmemLxy, by simp [heq]⟩
        have : v < psi (c0 - eps) := lt_of_le_of_ne hge (Ne.symm hne2)
        rw [hc0val]; exact this
      have hright_ge : v ≤ psi (c0 + eps) := hc0_global_min _ hmemRxy
      rw [← hc0val] at hright_ge
      linarith [hJensenAt, hleft_gt, hright_ge]
    · push_neg at hneg
      have hiff : a * f x + b * f y ≤ f (a * x + b * y) ↔ 0 ≤ psi (a * x + b * y) := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        have hchicombo : chi (a * x + (1 - a) * y) = a * f x + (1 - a) * f y := by
          simp only [hchidef]
          have heq : a * x + (1 - a) * y - x = (1 - a) * (y - x) := by ring
          rw [heq]
          field_simp
          ring
        simp only [hpsidef]
        rw [hchicombo]
        constructor <;> intro h <;> linarith
      rw [hiff]
      have hmemcombo : a * x + b * y ∈ Icc x y := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        exact combo_mem_Icc (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) ha (by linarith)
      linarith [hc0_global_min _ hmemcombo, hc0val]

/-- Document's Step 3 + Step 4: a function which is `ConcaveOn` on a neighbourhood of every
point of `Ioo 0 1` is `ConcaveOn` on all of `Ioo 0 1`. -/
theorem concaveOn_Ioo_of_locally_concave {f : ℝ → ℝ}
    (hloc : ∀ u0 ∈ Ioo (0:ℝ) 1, ∃ r > 0, Icc (u0 - r) (u0 + r) ⊆ Ioo (0:ℝ) 1 ∧
        ConcaveOn ℝ (Icc (u0 - r) (u0 + r)) f) :
    ConcaveOn ℝ (Ioo (0:ℝ) 1) f := by
  -- Step 3: continuity on all of `(0,1)` from local concavity
  have hcont : ContinuousOn f (Ioo (0:ℝ) 1) := by
    intro u0 hu0
    obtain ⟨r, hr, _hsub, hconc⟩ := hloc u0 hu0
    have hcontloc : ContinuousOn f (interior (Icc (u0 - r) (u0 + r))) := hconc.continuousOn_interior
    rw [interior_Icc] at hcontloc
    have hmem : u0 ∈ Ioo (u0 - r) (u0 + r) := by constructor <;> linarith
    have hnhds : Ioo (u0 - r) (u0 + r) ∈ 𝓝 u0 := Ioo_mem_nhds (by linarith) (by linarith)
    exact (hcontloc.continuousAt hnhds).continuousWithinAt
  refine ⟨convex_Ioo 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact patch_lt hloc hcont hx hy hxy a b ha hb hab
  · subst hxy
    simp only [smul_eq_mul]
    have e1 : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
    have e2 : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
    rw [e1, e2]
  · have hswap := patch_lt hloc hcont hy hx hxy b a hb ha (by linarith)
    have heq1 : b * f y + a * f x = a * f x + b * f y := by ring
    have heq2 : b * y + a * x = a * x + b * y := by ring
    rwa [heq1, heq2] at hswap

/-! ## Part 3: the one-variable lemma (document's Lemma rmP:pool:conc) -/

/-- Document's Lemma rmP:pool:conc. An increasing function on `(0,1)` satisfying the local
symmetric super-midpoint inequality is concave, hence continuous, on `(0,1)`. -/
theorem one_var_concave {f : ℝ → ℝ}
    (hmono : ∀ u v, u ∈ Ioo (0:ℝ) 1 → v ∈ Ioo (0:ℝ) 1 → u ≤ v → f u ≤ f v)
    (hloc : ∀ u η : ℝ, 0 < η → 2 * η ≤ min u (1 - u) → f (u + η) + f (u - η) ≤ 2 * f u) :
    ConcaveOn ℝ (Ioo (0:ℝ) 1) f := by
  apply concaveOn_Ioo_of_locally_concave
  intro u0 hu0
  have hu0pos : 0 < u0 := hu0.1
  have hu0lt1 : u0 < 1 := hu0.2
  set r : ℝ := min u0 (1 - u0) / 3 with hrdef
  have hr3 : 3 * r = min u0 (1 - u0) := by rw [hrdef]; ring
  have h3r_le_u0 : 3 * r ≤ u0 := by rw [hr3]; exact min_le_left _ _
  have h3r_le_1u0 : 3 * r ≤ 1 - u0 := by rw [hr3]; exact min_le_right _ _
  have hrpos : 0 < r := by
    rw [hrdef]; have := lt_min hu0pos (by linarith : (0:ℝ) < 1 - u0); positivity
  have hsub : Icc (u0 - r) (u0 + r) ⊆ Ioo (0:ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨r, hrpos, hsub, ?_⟩
  apply concaveOn_Icc_of_midpoint
  · intro p hp q hq hpq
    exact hmono p q (hsub hp) (hsub hq) hpq
  · intro a b ha hb
    rcases eq_or_ne a b with heq | hne
    · simp [heq]
    · set u : ℝ := (a + b) / 2 with hudef
      have hdist : |b - a| ≤ 2 * r := by
        rw [abs_le]
        exact ⟨by linarith [ha.1, ha.2, hb.1, hb.2], by linarith [ha.1, ha.2, hb.1, hb.2]⟩
      set eta : ℝ := |b - a| / 2 with hetadef
      have habne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have heta_pos : 0 < eta := by
        rw [hetadef]; exact div_pos (abs_pos.mpr habne) (by norm_num)
      have heta_le_r : eta ≤ r := by rw [hetadef]; linarith [hdist]
      have hu_mem : u ∈ Icc (u0 - r) (u0 + r) := by
        rw [hudef]; exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
      have hu_ge : 2 * r ≤ u := by linarith [hu_mem.1, h3r_le_u0]
      have hu_le : 2 * r ≤ 1 - u := by linarith [hu_mem.2, h3r_le_1u0]
      have hbound : 2 * r ≤ min u (1 - u) := le_min hu_ge hu_le
      have h2eta_le : 2 * eta ≤ min u (1 - u) := by linarith [hbound, heta_le_r]
      rcases le_total a b with hab | hab
      · have h1 : u - eta = a := by
          rw [hudef, hetadef, abs_of_nonneg (by linarith : (0:ℝ) ≤ b - a)]; ring
        have h2 : u + eta = b := by
          rw [hudef, hetadef, abs_of_nonneg (by linarith : (0:ℝ) ≤ b - a)]; ring
        have key := hloc u eta heta_pos h2eta_le
        rw [h1, h2] at key
        linarith [key]
      · have h1 : u - eta = b := by
          rw [hudef, hetadef, abs_of_nonpos (by linarith : b - a ≤ 0)]; ring
        have h2 : u + eta = a := by
          rw [hudef, hetadef, abs_of_nonpos (by linarith : b - a ≤ 0)]; ring
        have key := hloc u eta heta_pos h2eta_le
        rw [h1, h2] at key
        linarith [key]

/-! ## Part 4: (C*) and (F) for `g : (ι → ℝ) → ℝ` -/

variable {ι : Type*} [DecidableEq ι]

/-- The `k`-th standard basis vector of `ι → ℝ`. -/
def e (k : ι) : ι → ℝ := fun j => if j = k then 1 else 0

@[simp] lemma coord_self (x : ι → ℝ) (k : ι) (c : ℝ) : (x + c • e k) k = x k + c := by
  simp [e]

lemma coord_other (x : ι → ℝ) (k j : ι) (c : ℝ) (h : j ≠ k) : (x + c • e k) j = x j := by
  simp [e, h]

/-- The cube `[0,1]^ι`. -/
def InCube (x : ι → ℝ) : Prop := ∀ j, x j ∈ Icc (0:ℝ) 1

/-- `g` is componentwise increasing on the cube (the S-distortion hypothesis). -/
def CMono (g : (ι → ℝ) → ℝ) : Prop := ∀ a b, InCube a → InCube b → a ≤ b → g a ≤ g b

lemma inCube_update {y : ι → ℝ} (hy : InCube y) (k : ι) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    InCube (Function.update y k u) := by
  intro j
  by_cases h : j = k
  · subst h; simpa using hu
  · simpa [Function.update_apply, h] using hy j

lemma inCube_add_e {x : ι → ℝ} (hx : InCube x) (k : ι) (c : ℝ) (h0 : 0 ≤ x k + c)
    (h1 : x k + c ≤ 1) : InCube (x + c • e k) := by
  intro j
  by_cases h : j = k
  · subst h; rw [coord_self]; exact ⟨h0, h1⟩
  · simpa [e, h] using hx j

/-- Document's condition (C*): `x, y` range over the cube `[0,1]^ι`. -/
def CStar (g : (ι → ℝ) → ℝ) : Prop :=
  ∀ (k : ι) (x y : ι → ℝ), (∀ j, x j ∈ Icc (0:ℝ) 1) → (∀ j, y j ∈ Icc (0:ℝ) 1) →
    y ≤ x → ∀ t : ℝ, 0 < t → 0 < y k → x k + t < 1 →
    g (x + t • e k) - g x ≤ g (y + t • e k) - g y

/-- Document's condition (F). The first conjunct is the `s = 1` / `δ = 0` core clause; the
second is the general clause with a second coordinate `i ≠ k`. -/
def CondF (g : (ι → ℝ) → ℝ) : Prop :=
  (∀ (x : ι → ℝ), InCube x → ∀ (k : ι) (η : ℝ), 0 < η → 2 * η ≤ min (x k) (1 - x k) →
      g (x + η • e k) + g (x - η • e k) ≤ 2 * g x) ∧
  (∀ (x : ι → ℝ), InCube x → ∀ (k i : ι), i ≠ k → ∀ (η δ : ℝ), 0 < η → 2 * η ≤ min (x k) (1 - x k) →
      0 ≤ δ → x i + δ ≤ 1 →
      g (x + η • e k + δ • e i) + g (x - η • e k) ≤ g (x + δ • e i) + g x)

/-! ## Part 5: Lemma rmP:pool:Ftocstar — (F) implies (C*) -/

/-- Document's (b1): sections of `g` along one coordinate are concave on `(0,1)`. -/
private theorem b1 (g : (ι → ℝ) → ℝ) (hgmono : CMono g)
    (hF1 : ∀ (x : ι → ℝ), InCube x → ∀ (k : ι) (η : ℝ), 0 < η → 2 * η ≤ min (x k) (1 - x k) →
      g (x + η • e k) + g (x - η • e k) ≤ 2 * g x)
    (y : ι → ℝ) (hy : InCube y) (k : ι) :
    ConcaveOn ℝ (Ioo (0:ℝ) 1) (fun u => g (Function.update y k u)) := by
  apply one_var_concave
  · intro p q hp hq hpq
    refine hgmono _ _ (inCube_update hy k ⟨hp.1.le, hp.2.le⟩)
      (inCube_update hy k ⟨hq.1.le, hq.2.le⟩) ?_
    intro j
    by_cases h : j = k
    · subst h; simpa [Function.update_apply] using hpq
    · simp [Function.update_apply, h]
  · intro u η hηpos hηbound
    have hu01 := le_min_iff.mp hηbound
    have key := hF1 (Function.update y k u) (inCube_update hy k ⟨by linarith [hu01.1], by linarith [hu01.2]⟩)
      k η hηpos (by simpa [Function.update_apply] using hηbound)
    have e1 : Function.update y k u + η • e k = Function.update y k (u + η) := by
      funext j
      by_cases h : j = k
      · subst h; simp [e, Function.update_apply]
      · simp [e, Function.update_apply, h]
    have e2 : Function.update y k u - η • e k = Function.update y k (u - η) := by
      funext j
      by_cases h : j = k
      · subst h; simp [e, Function.update_apply]
      · simp [e, Function.update_apply, h]
    rw [e1, e2] at key
    simpa [Function.update_apply] using key

/-- Document's (b2). -/
private theorem b2 (g : (ι → ℝ) → ℝ) (hgmono : CMono g) (hF : CondF g)
    (x : ι → ℝ) (hx01 : InCube x) (k i : ι) (hik : i ≠ k) (hxk : 0 < x k) (T : ℝ) (hT : 0 < T)
    (hxkT : x k + T < 1) (δ : ℝ) (hδ : 0 ≤ δ) (hxiδ : x i + δ ≤ 1) :
    g (x + T • e k + δ • e i) - g (x + δ • e i) ≤ g (x + T • e k) - g x := by
  have hgap : 0 < 1 - x k - T := by linarith
  obtain ⟨N1, hN1⟩ := exists_nat_gt (T / x k)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (2 * T / (1 - x k - T))
  set n0 : ℕ := N1 + N2 + 1 with hn0def
  have hn0pos : (0:ℝ) < (n0:ℝ) := by
    have : 0 < n0 := by omega
    exact_mod_cast this
  -- the per-`N` key inequality, for every total step count `N ≥ n0`
  have hKey : ∀ N : ℕ, n0 ≤ N →
      g (x + (T + T / N) • e k + δ • e i) - g (x + (T / N) • e k + δ • e i) ≤
        g (x + T • e k) - g x := by
    intro N hNn0
    have hNpos : (0:ℕ) < N := by omega
    have hNposR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos
    set η : ℝ := T / N with hηdef
    have hηpos : 0 < η := by rw [hηdef]; positivity
    have hn0R : (n0:ℝ) ≤ (N:ℝ) := by exact_mod_cast hNn0
    have hN1R : (N1:ℝ) + 1 ≤ (n0:ℝ) := by rw [hn0def]; push_cast; linarith [Nat.cast_nonneg N2 (α := ℝ)]
    have hb1 : η ≤ x k := by
      rw [hηdef, div_le_iff₀ hNposR]
      have : T < (N1:ℝ) * x k := by
        rw [div_lt_iff₀ hxk] at hN1; linarith [hN1]
      have hchain : (N1:ℝ) * x k ≤ (N:ℝ) * x k := by
        apply mul_le_mul_of_nonneg_right _ hxk.le
        linarith [hN1R, hn0R]
      linarith [this, hchain]
    have hb2 : η ≤ (1 - x k - T) / 2 := by
      rw [hηdef, div_le_div_iff₀ hNposR (by norm_num : (0:ℝ) < 2)]
      have hN2lt : (2:ℝ) * T < (N2:ℝ) * (1 - x k - T) := by
        rw [div_lt_iff₀ hgap] at hN2; linarith [hN2]
      have hchain : (N2:ℝ) * (1 - x k - T) ≤ (N:ℝ) * (1 - x k - T) := by
        apply mul_le_mul_of_nonneg_right _ hgap.le
        rw [hn0def] at hn0R; push_cast at hn0R; linarith [hn0R]
      linarith [hN2lt, hchain]
    have hηT : η ≤ T := by
      rw [hηdef]; exact div_le_self hT.le (Nat.one_le_cast.mpr hNpos)
    have hPm : ∀ m : ℕ, 1 ≤ m → m ≤ N →
        g (x + (((m:ℝ) + 1) * η) • e k + δ • e i) - g (x + η • e k + δ • e i) ≤
          g (x + ((m:ℝ) * η) • e k) - g x := by
      intro m hm1
      induction m, hm1 using Nat.le_induction with
      | base =>
        intro _hmN
        have hcik : (x + η • e k) i + δ ≤ 1 := by
          rw [coord_other x k i η hik]; exact hxiδ
        have hckk : (x + η • e k) k = x k + η := coord_self x k η
        have hbound : 2 * η ≤ min ((x + η • e k) k) (1 - (x + η • e k) k) := by
          rw [hckk]; exact le_min (by linarith [hb1]) (by linarith [hb1, hb2, hηT])
        have hcube : InCube (x + η • e k) :=
          inCube_add_e hx01 k η (by linarith) (by linarith [hηT])
        have hQ := hF.2 (x + η • e k) hcube k i hik η δ hηpos hbound hδ hcik
        have e1 : x + η • e k + η • e k + δ • e i = x + ((1 + 1 : ℝ) * η) • e k + δ • e i := by
          module
        have e2 : x + η • e k - η • e k = x := by module
        rw [e1, e2] at hQ
        push_cast
        simp only [one_mul]
        linarith [hQ]
      | succ m hm1 ih =>
        intro hm1N
        have hmN : m ≤ N := by omega
        have ihp := ih hmN
        have hcik : (x + (((m:ℝ) + 1) * η) • e k) i + δ ≤ 1 := by
          rw [coord_other x k i (((m:ℝ) + 1) * η) hik]; exact hxiδ
        have hckk : (x + (((m:ℝ) + 1) * η) • e k) k = x k + ((m:ℝ) + 1) * η :=
          coord_self x k (((m:ℝ) + 1) * η)
        have hm1cast : ((m+1:ℕ):ℝ) = (m:ℝ) + 1 := by push_cast; ring
        have hm1N' : ((m:ℝ) + 1) ≤ (N:ℝ) := by
          have : (m+1:ℕ) ≤ N := hm1N
          have hc : ((m+1:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast this
          rwa [hm1cast] at hc
        have hbound : 2 * η ≤ min ((x + (((m:ℝ)+1)*η) • e k) k) (1 - (x + (((m:ℝ)+1)*η) • e k) k) := by
          rw [hckk]
          refine le_min ?_ ?_
          · nlinarith [hb1, hηpos]
          · have : ((m:ℝ)+1) * η ≤ (N:ℝ) * η := by
              apply mul_le_mul_of_nonneg_right hm1N' hηpos.le
            rw [hηdef] at this
            have hNη : (N:ℝ) * (T/N) = T := by field_simp
            rw [hNη] at this
            linarith [hb2, this]
        have hmT : ((m:ℝ)+1) * η ≤ T := by
          have : ((m:ℝ)+1) * η ≤ (N:ℝ) * η := mul_le_mul_of_nonneg_right hm1N' hηpos.le
          have hNη' : (N:ℝ) * η = T := by rw [hηdef]; field_simp
          linarith
        have hcube : InCube (x + (((m:ℝ)+1)*η) • e k) :=
          inCube_add_e hx01 k _ (by have := mul_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ)+1) hηpos.le; linarith) (by linarith)
        have hQ := hF.2 (x + (((m:ℝ)+1)*η) • e k) hcube k i hik η δ hηpos hbound hδ hcik
        have e1 : x + (((m:ℝ)+1)*η) • e k + η • e k + δ • e i
            = x + ((((m:ℝ)+1)+1) * η) • e k + δ • e i := by module
        have e2 : x + (((m:ℝ)+1)*η) • e k - η • e k = x + ((m:ℝ) * η) • e k := by module
        rw [e1, e2] at hQ
        push_cast
        push_cast at ihp
        linarith [hQ, ihp]
    have hfull := hPm N (by omega) (le_refl N)
    have hNη : (N:ℝ) * η = T := by rw [hηdef]; field_simp
    rw [hNη] at hfull
    have e1 : ((N:ℝ) + 1) * η = T + η := by
      have : ((N:ℝ)+1) * η = (N:ℝ)*η + η := by ring
      rw [this, hNη]
    rw [e1] at hfull
    exact hfull
  -- the outer limit `N → ∞`
  set Φ : ℝ → ℝ := fun w => g (Function.update (x + δ • e i) k w) with hΦdef
  have hcubeΦ : InCube (x + δ • e i) :=
    inCube_add_e hx01 i δ (by linarith [(hx01 i).1]) hxiδ
  have hΦconc := b1 g hgmono hF.1 (x + δ • e i) hcubeΦ k
  have hΦcont : ContinuousOn Φ (Ioo (0:ℝ) 1) := by
    have hio : interior (Ioo (0:ℝ) 1) = Ioo (0:ℝ) 1 := IsOpen.interior_eq isOpen_Ioo
    rw [← hio]
    exact hΦconc.continuousOn_interior
  have hΦeq : ∀ u : ℝ, Φ (x k + u) = g (x + u • e k + δ • e i) := by
    intro u
    have hupd : Function.update (x + δ • e i) k (x k + u) = x + u • e k + δ • e i := by
      funext j
      by_cases h : j = k
      · subst h
        have hji : j ≠ i := Ne.symm hik
        simp [e, Function.update_apply, hji]
      · simp [e, Function.update_apply, h]
    show g (Function.update (x + δ • e i) k (x k + u)) = g (x + u • e k + δ • e i)
    rw [hupd]
  have hΦ0 : Φ (x k) = g (x + δ • e i) := by
    have := hΦeq 0
    simpa using this
  have hΦT : Φ (x k + T) = g (x + T • e k + δ • e i) := hΦeq T
  have hcAt0 : ContinuousAt Φ (x k) :=
    (hΦcont (x k) ⟨hxk, by linarith⟩).continuousAt (isOpen_Ioo.mem_nhds ⟨hxk, by linarith⟩)
  have hcAtT : ContinuousAt Φ (x k + T) :=
    (hΦcont (x k + T) ⟨by linarith, hxkT⟩).continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, hxkT⟩)
  have htendsto0 : Tendsto (fun N : ℕ => x k + T / N) atTop (𝓝 (x k)) := by
    have h0 : Tendsto (fun N : ℕ => T / (N:ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat T
    simpa using (tendsto_const_nhds (x := x k)).add h0
  have htendstoT : Tendsto (fun N : ℕ => x k + (T + T / N)) atTop (𝓝 (x k + T)) := by
    have h0 : Tendsto (fun N : ℕ => T / (N:ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat T
    have := (tendsto_const_nhds (x := x k + T)).add h0
    simpa [add_assoc] using this
  have hS0 : Tendsto (fun N : ℕ => Φ (x k + T / N)) atTop (𝓝 (Φ (x k))) :=
    hcAt0.tendsto.comp htendsto0
  have hST : Tendsto (fun N : ℕ => Φ (x k + (T + T / N))) atTop (𝓝 (Φ (x k + T))) :=
    hcAtT.tendsto.comp htendstoT
  have hSdiff : Tendsto (fun N : ℕ => Φ (x k + (T + T / N)) - Φ (x k + T / N)) atTop
      (𝓝 (Φ (x k + T) - Φ (x k))) := hST.sub hS0
  rw [hΦ0, hΦT] at hSdiff
  have hSdiff' : Tendsto (fun N : ℕ => g (x + (T + T/N) • e k + δ • e i) - g (x + (T/N) • e k + δ • e i))
      atTop (𝓝 (g (x + T • e k + δ • e i) - g (x + δ • e i))) := by
    have heq : ∀ N : ℕ, Φ (x k + (T + T / N)) - Φ (x k + T / N)
        = g (x + (T + T/N) • e k + δ • e i) - g (x + (T/N) • e k + δ • e i) := by
      intro N
      rw [show x k + (T + T/N) = x k + (T + T/N) from rfl]
      rw [hΦeq (T + T/N), hΦeq (T/N)]
    simpa [heq] using hSdiff
  have hbound : ∀ᶠ N : ℕ in atTop,
      g (x + (T + T/N) • e k + δ • e i) - g (x + (T/N) • e k + δ • e i) ≤
        g (x + T • e k) - g x := by
    filter_upwards [eventually_ge_atTop n0] with N hN
    exact hKey N hN
  exact le_of_tendsto hSdiff' hbound

/-- A concave function's forward difference of fixed length `t` is non-increasing in the base
point (elementary consequence of the two-point Jensen inequality, no slope lemmas needed). -/
private theorem concave_forward_diff_antitone {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {a b t : ℝ} (ha : a ∈ s) (hbt : (b + t) ∈ s) (hab : a ≤ b) (ht : 0 < t) :
    f (b + t) - f b ≤ f (a + t) - f a := by
  set L : ℝ := b + t - a with hLdef
  have hLpos : 0 < L := by rw [hLdef]; linarith
  set lam1 : ℝ := (b - a) / L with hlam1def
  have hlam1_0 : 0 ≤ lam1 := by rw [hlam1def]; exact div_nonneg (by linarith) hLpos.le
  have hlam1_1 : lam1 ≤ 1 := by rw [hlam1def, div_le_one hLpos]; linarith
  have hJ1 := hf.2 ha hbt hlam1_0 (by linarith : (0:ℝ) ≤ 1 - lam1) (by ring)
  simp only [smul_eq_mul] at hJ1
  have heq1 : lam1 * a + (1 - lam1) * (b + t) = a + t := by
    rw [hlam1def]; field_simp; ring
  rw [heq1] at hJ1
  have hJ2 := hf.2 ha hbt (by linarith : (0:ℝ) ≤ 1 - lam1) hlam1_0 (by ring)
  simp only [smul_eq_mul] at hJ2
  have heq2 : (1 - lam1) * a + lam1 * (b + t) = b := by
    rw [hlam1def]; field_simp; ring
  rw [heq2] at hJ2
  linarith [hJ1, hJ2]

/-- Document's Lemma rmP:pool:Ftocstar: `(F)` implies `(C*)`. -/
theorem Ftocstar [Fintype ι] (g : (ι → ℝ) → ℝ) (hgmono : CMono g) (hF : CondF g) : CStar g := by
  classical
  intro k x y hx01 hy01 hyx t ht hyk hxkt
  have hyx' : ∀ j, y j ≤ x j := fun j => hyx j
  have hxk : 0 < x k := lt_of_lt_of_le hyk (hyx k)
  have hxk1 : x k < 1 := by linarith
  have hyk1 : y k < 1 := lt_of_le_of_lt (hyx k) hxk1
  -- Step 1: the shared coordinate `k`, via (b1) and `concave_forward_diff_antitone`.
  have hstep1 : g (Function.update y k (x k) + t • e k) - g (Function.update y k (x k)) ≤
      g (y + t • e k) - g y := by
    have hconc := b1 g hgmono hF.1 y hy01 k
    have hres := concave_forward_diff_antitone hconc (a := y k) (b := x k) (t := t)
      ⟨hyk, hyk1⟩ ⟨by linarith, hxkt⟩ (hyx k) ht
    have e1 : Function.update y k (y k + t) = y + t • e k := by
      funext j
      by_cases h : j = k
      · subst h; simp [e, Function.update_apply]
      · simp [e, Function.update_apply, h]
    have e2 : Function.update y k (y k) = y := by
      funext j; by_cases h : j = k <;> simp [Function.update_apply, h]
    have e3 : Function.update y k (x k + t) = Function.update y k (x k) + t • e k := by
      funext j
      by_cases h : j = k
      · subst h; simp [e, Function.update_apply]
      · simp [e, Function.update_apply, h]
    rw [e1, e2, e3] at hres
    exact hres
  set w1 : ι → ℝ := Function.update y k (x k) with hw1def
  -- Step 2: chain the remaining coordinates `i ≠ k` from `y i` to `x i`, one at a time.
  have hchain : ∀ S : Finset ι,
      g ((fun j => if j = k then x k else if j ∈ S then x j else y j) + t • e k)
        - g (fun j => if j = k then x k else if j ∈ S then x j else y j)
      ≤ g (w1 + t • e k) - g w1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have heq : (fun j => if j = k then x k else if j ∈ (∅ : Finset ι) then x j else y j) = w1 := by
        funext j; rw [hw1def]; by_cases h : j = k <;> simp [Function.update_apply, h]
      rw [heq]
    | insert a S' ha' ih =>
      by_cases hak : a = k
      · have heq : (fun j => if j = k then x k else if j ∈ insert a S' then x j else y j)
            = (fun j => if j = k then x k else if j ∈ S' then x j else y j) := by
          funext j
          by_cases hj : j = k
          · simp [hj]
          · have hja : j ≠ a := by rw [hak]; exact hj
            simp [hj, hja, Finset.mem_insert]
        rw [heq]; exact ih
      · set mixS : ι → ℝ := fun j => if j = k then x k else if j ∈ S' then x j else y j
          with hmixSdef
        have hrel : (fun j => if j = k then x k else if j ∈ insert a S' then x j else y j)
            = mixS + (x a - y a) • e a := by
          funext j
          rw [hmixSdef]
          by_cases hjk : j = k
          · simp [hjk, e, Ne.symm hak]
          · by_cases hja : j = a
            · subst hja; simp [hjk, e, Finset.mem_insert, ha']
            · simp [hjk, hja, e, Finset.mem_insert]
        rw [hrel]
        have hmixSk : mixS k = x k := by simp [hmixSdef]
        have hmixSa : mixS a = y a := by
          simp [hmixSdef, hak, ha']
        have hdelta : 0 ≤ x a - y a := by linarith [hyx' a]
        have hcik : mixS a + (x a - y a) ≤ 1 := by rw [hmixSa]; linarith [(hx01 a).2]
        have hmixcube : InCube mixS := by
          intro j
          simp only [hmixSdef]
          by_cases hjk : j = k
          · rw [if_pos hjk]; exact ⟨hxk.le, hxk1.le⟩
          · by_cases hjS : j ∈ S'
            · rw [if_neg hjk, if_pos hjS]; exact hx01 j
            · rw [if_neg hjk, if_neg hjS]; exact hy01 j
        have hb2res := b2 g hgmono hF mixS hmixcube k a hak (by rw [hmixSk]; exact hxk) t ht
          (by rw [hmixSk]; exact hxkt) (x a - y a) hdelta hcik
        have e1 : mixS + t • e k + (x a - y a) • e a = mixS + (x a - y a) • e a + t • e k := by
          module
        have e2 : mixS - t • e k = mixS - t • e k := rfl
        rw [e1] at hb2res
        -- `hb2res : g (mixS + (xa-ya)•e a + t•e k) - g (mixS + (xa-ya)•e a) ≤
        --            g (mixS + t•e k) - g mixS`
        linarith [hb2res, ih]
  have hfull := hchain Finset.univ
  have heqx : (fun j => if j = k then x k else if j ∈ (Finset.univ : Finset ι) then x j else y j) = x := by
    funext j; by_cases h : j = k
    · subst h; simp
    · simp [h]
  rw [heqx] at hfull
  linarith [hfull, hstep1]

/-! ## Part 6: Lemma rmP:pool:four — the four-point inequality from (C*) -/

/-- The telescoping argument underlying both claims in Lemma rmP:pool:four. -/
private theorem telescope_free [Fintype ι] (g : (ι → ℝ) → ℝ) (hCstar : CStar g)
    (p q w : ι → ℝ) (hpq : p ≤ q)
    (hp01 : ∀ j, p j ∈ Icc (0:ℝ) 1) (hq01 : ∀ j, q j ∈ Icc (0:ℝ) 1)
    (hw0 : 0 ≤ w)
    (hgate : ∀ j, w j ≠ 0 → 0 < p j ∧ q j + w j < 1)
    (hqw1 : ∀ j, q j + w j ≤ 1) :
    g (q + w) - g q ≤ g (p + w) - g p := by
  classical
  have hw0' : ∀ j, (0:ℝ) ≤ w j := fun j => hw0 j
  suffices h : ∀ S : Finset ι,
      g (q + (fun j => if j ∈ S then w j else 0)) - g q ≤
        g (p + (fun j => if j ∈ S then w j else 0)) - g p by
    have hh := h Finset.univ
    simpa using hh
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hz : (fun j => if j ∈ (∅ : Finset ι) then w j else (0:ℝ)) = (0 : ι → ℝ) := by
      funext j; simp
    rw [hz]
    simp
  | insert a S' ha' ih =>
    by_cases hwa : w a = 0
    · have heq : (fun j => if j ∈ insert a S' then w j else (0:ℝ))
          = (fun j => if j ∈ S' then w j else 0) := by
        funext j
        by_cases hj : j = a
        · subst hj; simp [hwa]
        · simp [Finset.mem_insert, hj]
      rw [heq]; exact ih
    · set wS' : ι → ℝ := fun j => if j ∈ S' then w j else 0 with hwS'def
      have hrel : (fun j => if j ∈ insert a S' then w j else (0:ℝ)) = wS' + w a • e a := by
        funext j
        rw [hwS'def]
        by_cases hj : j = a
        · subst hj; simp [e, Finset.mem_insert, ha']
        · simp [e, Finset.mem_insert, hj]
      rw [hrel]
      have hwapos : 0 < w a := lt_of_le_of_ne (hw0' a) (Ne.symm hwa)
      obtain ⟨hpa, hqwa⟩ := hgate a hwa
      have hwS'nonneg : ∀ j, 0 ≤ wS' j := by
        intro j; rw [hwS'def]; by_cases h : j ∈ S' <;> simp [h, hw0' j]
      have hwS'leqw : ∀ j, wS' j ≤ w j := by
        intro j; rw [hwS'def]; by_cases h : j ∈ S'
        · simp [h]
        · simp [h, hw0' j]
      have hmixp01 : ∀ j, p j + wS' j ∈ Icc (0:ℝ) 1 := by
        intro j
        refine ⟨by linarith [(hp01 j).1, hwS'nonneg j], ?_⟩
        have h1 : p j ≤ q j := hpq j
        have h2 : wS' j ≤ w j := hwS'leqw j
        have h3 := hqw1 j
        linarith [h1, h2, h3]
      have hmixq01 : ∀ j, q j + wS' j ∈ Icc (0:ℝ) 1 := by
        intro j
        refine ⟨by linarith [(hq01 j).1, hwS'nonneg j], ?_⟩
        linarith [hwS'leqw j, hqw1 j]
      have hle : p + wS' ≤ q + wS' := by intro j; simp only [Pi.add_apply]; linarith [hpq j]
      have hpa' : 0 < (p + wS') a := by
        have : wS' a = 0 := by simp [hwS'def, ha']
        simp only [Pi.add_apply, this, add_zero]; exact hpa
      have hqa' : (q + wS') a + w a < 1 := by
        have : wS' a = 0 := by simp [hwS'def, ha']
        simp only [Pi.add_apply, this, add_zero]; exact hqwa
      have hres := hCstar a (q + wS') (p + wS') hmixq01 hmixp01 hle (w a) hwapos hpa' hqa'
      have e1 : q + wS' + w a • e a = q + (wS' + w a • e a) := by module
      have e2 : p + wS' + w a • e a = p + (wS' + w a • e a) := by module
      rw [e1, e2] at hres
      linarith [hres, ih]

/-- Document's Lemma rmP:pool:four: the four-point inequality from (C*). -/
theorem cstar_four_point [Fintype ι] (g : (ι → ℝ) → ℝ) (hCstar : CStar g)
    (c alpha beta d : ι → ℝ) (hc0 : 0 ≤ c) (ha0 : 0 ≤ alpha) (hb0 : 0 ≤ beta)
    (hd : d = c + alpha + beta) (hd1 : ∀ j, d j ≤ 1)
    (hfree_cover : ∀ j, beta j ≠ 0 → 0 < c j ∧ d j < 1) :
    g c + g d ≤ g (c + alpha) + g (c + beta) := by
  classical
  have hc0' : ∀ j, (0:ℝ) ≤ c j := fun j => hc0 j
  have ha0' : ∀ j, (0:ℝ) ≤ alpha j := fun j => ha0 j
  have hb0' : ∀ j, (0:ℝ) ≤ beta j := fun j => hb0 j
  have hdj : ∀ j, d j = c j + alpha j + beta j := by intro j; rw [hd]; simp
  set alphaF : ι → ℝ := fun j => if 0 < c j ∧ d j < 1 then alpha j else 0 with hAFdef
  set alphaB : ι → ℝ := fun j => if 0 < c j ∧ d j < 1 then 0 else alpha j with hABdef
  have hAFj : ∀ j, alphaF j = if 0 < c j ∧ d j < 1 then alpha j else 0 := fun j => by rw [hAFdef]
  have hABj : ∀ j, alphaB j = if 0 < c j ∧ d j < 1 then 0 else alpha j := fun j => by rw [hABdef]
  have halphaAB : alpha = alphaF + alphaB := by
    funext j; simp only [Pi.add_apply, hAFj, hABj]; split_ifs <;> ring
  have hAF0 : 0 ≤ alphaF := by
    intro j; rw [hAFj j]; split_ifs with h
    · exact ha0 j
    · exact le_refl 0
  have hAB0 : 0 ≤ alphaB := by
    intro j; rw [hABj j]; split_ifs with h
    · exact le_refl 0
    · exact ha0 j
  have hAF0' : ∀ j, (0:ℝ) ≤ alphaF j := fun j => hAF0 j
  have hAB0' : ∀ j, (0:ℝ) ≤ alphaB j := fun j => hAB0 j
  have hc01 : ∀ j, c j ∈ Icc (0:ℝ) 1 := by
    intro j; refine ⟨hc0 j, ?_⟩
    have hh := hd1 j; rw [hdj j] at hh
    linarith [ha0' j, hb0' j]
  have hcbeta01 : ∀ j, (c + beta) j ∈ Icc (0:ℝ) 1 := by
    intro j; simp only [Pi.add_apply]
    refine ⟨by linarith [hc0' j, hb0' j], ?_⟩
    have hh := hd1 j; rw [hdj j] at hh
    linarith [ha0' j]
  -- Claim 1: `g (c+beta+alphaF) - g (c+beta) ≤ g (c+alphaF) - g c`.
  have hClaim1 : g ((c + beta) + alphaF) - g (c + beta) ≤ g (c + alphaF) - g c := by
    apply telescope_free g hCstar c (c + beta) alphaF
      (by intro j; simp only [Pi.add_apply]; linarith [hb0' j])
      hc01 hcbeta01 hAF0
    · intro j hj
      rw [hAFj j] at hj
      by_cases h : 0 < c j ∧ d j < 1
      · refine ⟨h.1, ?_⟩
        simp only [Pi.add_apply, hAFj j, if_pos h]
        have heq : c j + beta j + alpha j = d j := by rw [hdj j]; ring
        linarith [h.2, heq]
      · exact absurd (by simp [h]) hj
    · intro j; simp only [Pi.add_apply, hAFj j]
      split_ifs with h
      · have heq : c j + beta j + alpha j = d j := by rw [hdj j]; ring
        linarith [hd1 j, heq]
      · linarith [hd1 j, hdj j, ha0' j]
  -- Claim 2: with `qpt := c + alphaF`, `g (qpt+alphaB+beta) - g (qpt+alphaB) ≤ g (qpt+beta) - g qpt`.
  set qpt : ι → ℝ := c + alphaF with hqptdef
  have hqptj : ∀ j, qpt j = c j + alphaF j := fun j => by rw [hqptdef]; simp
  have hqpt01 : ∀ j, qpt j ∈ Icc (0:ℝ) 1 := by
    intro j; rw [hqptj j]
    refine ⟨by linarith [hc0' j, hAF0' j], ?_⟩
    rw [hAFj j]
    split_ifs with h
    · have heq : c j + alpha j ≤ d j := by rw [hdj j]; linarith [hb0' j]
      linarith [h.2, heq]
    · linarith [(hc01 j).2]
  have hqptABj : ∀ j, (qpt + alphaB) j = c j + alpha j := by
    intro j
    simp only [Pi.add_apply, hqptj j, hAFj j, hABj j]
    split_ifs <;> ring
  have hqptAB01 : ∀ j, (qpt + alphaB) j ∈ Icc (0:ℝ) 1 := by
    intro j
    rw [hqptABj j]
    refine ⟨by linarith [hc0' j, ha0' j], ?_⟩
    have hh := hd1 j; rw [hdj j] at hh
    linarith [hb0' j]
  have hqptABbetaj : ∀ j, (qpt + alphaB) j + beta j = d j := by
    intro j; rw [hqptABj j, hdj j]
  have hClaim2 : g ((qpt + alphaB) + beta) - g (qpt + alphaB) ≤ g (qpt + beta) - g qpt := by
    apply telescope_free g hCstar qpt (qpt + alphaB) beta
      (by intro j; simp only [Pi.add_apply]; linarith [hAB0' j])
      hqpt01 hqptAB01 hb0
    · intro j hj
      obtain ⟨hcj, hdj1⟩ := hfree_cover j hj
      refine ⟨by rw [hqptj j]; linarith [hcj, hAF0' j], ?_⟩
      rw [hqptABbetaj j]; exact hdj1
    · intro j
      rw [hqptABbetaj j]; exact hd1 j
  -- Assemble.
  have heq3 : qpt + alphaB = c + alpha := by rw [hqptdef, halphaAB]; abel
  have heq2 : qpt + beta = (c + beta) + alphaF := by rw [hqptdef]; abel
  have heq1 : (qpt + alphaB) + beta = c + alpha + beta := by rw [heq3]
  rw [heq1, ← hd] at hClaim2
  rw [heq2] at hClaim2
  rw [heq3] at hClaim2
  linarith [hClaim1, hClaim2]

#print axioms one_var_concave
#print axioms concaveOn_Ioo_of_locally_concave
#print axioms Ftocstar
#print axioms cstar_four_point

end RMPoolReal
