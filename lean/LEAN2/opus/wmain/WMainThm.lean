/-
CLAIM rdu:wmain (APPROACH/claims/rdu.tex, Theorem "no universal number of outcomes"):
for every integer `k ≥ 1` there are `I = [0, 23/20]`, a continuous strictly increasing (indeed
continuously differentiable) utility `u` on `I` and a non-decreasing `h : [0,1] → [0,1]` with
`h(0) = 0`, `h(1) = 1` such that `(u,h)` is `k`-WRA but not WRA.

Definitions (`WBase`, verbatim from rdu/rduS9.lean): `Lottery`, `V`, `gap`, `WRA`, `kWRA`,
`IsUtility` (continuous and strictly increasing on `[a,b]`), `IsWeighting` (monotone on `[0,1]`,
`h 0 = 0`, `h 1 = 1`, maps `[0,1]` into `[0,1]`).  `C¹` is `ContDiff ℝ 1 u` on all of `ℝ`.

Proof: `main_abstract` (transfer theorem + splitting criterion, `WTransfer`, `WSplit*`, `WCore*`)
applied to the explicit pair of `WData` (`g` piecewise quadratic `C¹` with 23 pieces on
`[0, 23/20]`, levels `T = [0, 1/10] ∪ {3/10}`, cost `c(s) = γ s + s²/100` on the band, `c* = cs`);
its hypotheses (H0), (I), (II), (IV) are the kernel-checked branch-and-bound certificates
`WCert*`, and (C) is an exact evaluation at a five-value list.
-/
import WTransfer
import WCertIt
import WCertII
import WCertIV
import WCertH0

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain.Chk
open WMain LPB1

lemma Ff_two (g e : ℝ → ℝ) (x S : ℕ → ℝ) : Ff g e 2 x S =
    g (x 0) + S 1 * (g (x 1) - g (x 0)) - g (x 0 + S 1 * (x 1 - x 0)) - e (S 1) * (x 1 - x 0) := by
  unfold Ff Wf Lam
  rw [show Finset.Ico 1 2 = {1} by decide]
  simp

lemma Ff_three (g e : ℝ → ℝ) (x S : ℕ → ℝ) : Ff g e 3 x S =
    g (x 0) + (S 1 * (g (x 1) - g (x 0)) + S 2 * (g (x 2) - g (x 1))) -
      g (x 0 + (S 1 * (x 1 - x 0) + S 2 * (x 2 - x 1))) -
      (e (S 1) * (x 1 - x 0) + e (S 2) * (x 2 - x 1)) := by
  unfold Ff Wf Lam
  rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by norm_num),
    Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num)]
  simp

noncomputable abbrev γR : ℝ := ((Dat.gam : ℚ) : ℝ)
noncomputable abbrev csR : ℝ := ((Dat.cs : ℚ) : ℝ)
noncomputable abbrev eR : ℝ → ℝ := chat γR (1/100) csR (3/10)

theorem It_cert : ∀ x0 x1 : ℝ, 0 ≤ x0 → x0 ≤ x1 → x1 ≤ 23/20 →
    FIt x0 x1 + ((Dat.del : ℚ) : ℝ) * (3/10) * (x1 - x0) ≤ 0 := It_of_walk 100 tokIt walk_It
theorem II_cert : ∀ x0 s : ℝ, 0 ≤ x0 → x0 ≤ 23/20 → 0 ≤ s → s ≤ 1/10 →
    FII x0 s + ((Dat.del : ℚ) : ℝ) * s * (23/20 - x0) ≤ 0 := II_of_walk 100 tokII walk_II
theorem IV_cert : ∀ x0 x1 q : ℝ, 0 ≤ x0 → x0 ≤ x1 → x1 ≤ 23/20 → 0 ≤ q → q ≤ 1/10 →
    FIV x0 x1 q + ((Dat.del : ℚ) : ℝ) * (3/10 * (x1 - x0) + q * (23/20 - x1)) ≤ 0 := walk_IV'
theorem H0_cert : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 23/20 →
    gI y - gI x - gdI x * (y - x) ≤ (((Dat.gam : ℚ) : ℝ) - ((Dat.del0 : ℚ) : ℝ)) * (y - x) :=
  H0_of_walk 100 tokH0 walk_H0

lemma del_pos : (0:ℝ) < ((Dat.del : ℚ) : ℝ) := by rw [Dat.c_del]; norm_num

lemma HI : ∀ x S, IsLR (23/20) (Tset (1/10) (3/10)) 2 x S → S 1 = 3/10 → Ff gI eR 2 x S ≤ 0 := by
  intro x S h hS
  rw [Ff_two, hS]
  have h0 := (h.xmem 0 (by norm_num)).1
  have h1 := (h.xmem 1 (by norm_num)).2
  have h01 := h.xmono 0 1 (by norm_num) (by norm_num)
  have := It_cert (x 0) (x 1) h0 h01 h1
  unfold FIt at this
  have hc : eR (3/10) = csR := by simp [eR, chat]
  rw [hc]
  rw [show x 0 + 3/10 * (x 1 - x 0) = 7/10 * x 0 + 3/10 * x 1 by ring]
  have := mul_nonneg (mul_nonneg del_pos.le (by norm_num : (0:ℝ) ≤ 3/10)) (sub_nonneg.2 h01)
  linarith

lemma HII : ∀ x S, IsLR (23/20) (Tset (1/10) (3/10)) 2 x S → x 1 = 23/20 → Ff gI eR 2 x S ≤ 0 := by
  intro x S h hx
  by_cases hS : S 1 = 3/10
  · exact HI x S h hS
  · have hST := h.Smem 1 le_rfl (by norm_num)
    have hSb : S 1 ∈ Set.Icc (0:ℝ) (1/10) := by
      rcases hST with h' | h'
      · exact h'
      · exact absurd (Set.mem_singleton_iff.1 h') hS
    rw [Ff_two, hx]
    have h0 := h.xmem 0 (by norm_num)
    have := II_cert (x 0) (S 1) h0.1 h0.2 hSb.1 hSb.2
    unfold FII at this
    have hc : eR (S 1) = γR * S 1 + 1/100 * S 1 ^ 2 := by
      simp only [eR, chat]; rw [if_neg hS]
    rw [hc, show x 0 + S 1 * (23/20 - x 0) = (1 - S 1) * x 0 + S 1 * (23/20) by ring]
    have := mul_nonneg (mul_nonneg del_pos.le hSb.1) (sub_nonneg.2 h0.2)
    linarith

lemma HIV : ∀ x S, IsLR (23/20) (Tset (1/10) (3/10)) 3 x S → S 1 = 3/10 → x 2 = 23/20 →
    Ff gI eR 3 x S ≤ 0 := by
  intro x S h hS hx
  by_cases hS2 : S 2 ≤ 1/10
  · have hS2T := h.Smem 2 (by norm_num) (by norm_num)
    have hS20 : 0 ≤ S 2 := (Tset_sub (by norm_num) (by norm_num) (by norm_num) hS2T).1
    rw [Ff_three, hS, hx]
    have h0 := (h.xmem 0 (by norm_num)).1
    have h1 := (h.xmem 1 (by norm_num)).2
    have h01 := h.xmono 0 1 (by norm_num) (by norm_num)
    have := IV_cert (x 0) (x 1) (S 2) h0 h01 h1 hS20 hS2
    unfold FIV at this
    have hc1 : eR (3/10) = csR := by simp [eR, chat]
    have hne : S 2 ≠ 3/10 := by intro e; rw [e] at hS2; norm_num at hS2
    have hc2 : eR (S 2) = γR * S 2 + 1/100 * S 2 ^ 2 := by
      simp only [eR, chat]; rw [if_neg hne]
    rw [hc1, hc2, show x 0 + (3/10 * (x 1 - x 0) + S 2 * (23/20 - x 1)) =
      7/10 * x 0 + (3/10 - S 2) * x 1 + S 2 * (23/20) by ring]
    have := mul_nonneg del_pos.le (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/10)
      (sub_nonneg.2 h01)) (mul_nonneg hS20 (sub_nonneg.2 h1)))
    linarith
  · -- equal levels `t*, t*`: merge to the two-value list `(x₀, B)` with level `t*`
    have hS2T := h.Smem 2 (by norm_num) (by norm_num)
    have hS2ts : S 2 = 3/10 := by
      rcases hS2T with h' | h'
      · exact absurd h'.2 hS2
      · exact Set.mem_singleton_iff.1 h'
    have he0 : eR 0 = 0 := by simp only [eR, chat]; rw [if_neg (by norm_num)]; ring
    obtain ⟨hF, -⟩ := Ff_del gI eR he0 (n := 3) (i := 1) (x := x) (S := S) le_rfl (by norm_num)
      (Or.inr (Or.inl ⟨by norm_num, by rw [hS, hS2ts]⟩))
    rw [← hF]
    exact HI _ _ (IsLR_del h le_rfl (by norm_num)) (by simp [delAt, hS2ts])

/-! ### Hypothesis (C): an exact evaluation -/

def LamQ (φ ψ : ℚ → ℚ) (n : ℕ) (x S : ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.Ico 1 n, φ (S i) * (ψ (x i) - ψ (x (i-1)))
def FfQ (g e : ℚ → ℚ) (n : ℕ) (x S : ℕ → ℚ) : ℚ :=
  g (x 0) + LamQ id g n x S - g (x 0 + LamQ id id n x S) - LamQ e id n x S

lemma Ff_cast (g e : ℝ → ℝ) (gq eq : ℚ → ℚ) (n : ℕ) (x S : ℕ → ℚ)
    (hg : ∀ i < n, g (x i) = (gq (x i) : ℝ))
    (hgμ : g ((x 0 : ℝ) + (LamQ id id n x S : ℝ)) = (gq (x 0 + LamQ id id n x S) : ℝ))
    (he : ∀ i, 1 ≤ i → i < n → e (S i) = (eq (S i) : ℝ)) (hn : 1 ≤ n) :
    Ff g e n (fun i => (x i : ℝ)) (fun i => (S i : ℝ)) = (FfQ gq eq n x S : ℝ) := by
  have hW : Wf n (fun i => (x i : ℝ)) (fun i => (S i : ℝ)) = (LamQ id id n x S : ℝ) := by
    unfold Wf Lam LamQ; simp only [id]; push_cast; rfl
  have hL1 : Lam id g n (fun i => (x i : ℝ)) (fun i => (S i : ℝ)) = (LamQ id gq n x S : ℝ) := by
    unfold Lam LamQ; simp only [id]; push_cast
    apply Finset.sum_congr rfl; intro i hi
    have hi' := Finset.mem_Ico.1 hi
    rw [hg i hi'.2, hg (i-1) (by omega)]
  have hL2 : Lam e id n (fun i => (x i : ℝ)) (fun i => (S i : ℝ)) = (LamQ eq id n x S : ℝ) := by
    unfold Lam LamQ; simp only [id]; push_cast
    apply Finset.sum_congr rfl; intro i hi
    have hi' := Finset.mem_Ico.1 hi
    rw [he i hi'.1 hi'.2]
  unfold Ff FfQ
  rw [hW, hL1, hL2, hgμ, hg 0 hn]
  push_cast; ring

/-- `g` at a rational point, by its piece -/
def gQ (y : ℚ) : ℚ :=
  qv (pc (min (Nat.floor (20 * y)) 22)).1 (pc (min (Nat.floor (20 * y)) 22)).2.1
    (pc (min (Nat.floor (20 * y)) 22)).2.2 y

lemma gI_gQ (y : ℚ) (h0 : 0 ≤ y) (hB : y ≤ 23/20) : gI (y : ℝ) = (gQ y : ℝ) := by
  set j := min (Nat.floor (20 * y)) 22 with hj
  have h1 : nuq j ≤ y := by
    have a : (j : ℚ) ≤ Nat.floor (20 * y) := by exact_mod_cast min_le_left _ _
    have b : ((Nat.floor (20 * y) : ℕ) : ℚ) ≤ 20 * y := Nat.floor_le (by linarith)
    unfold nuq; linarith
  have h2 : y ≤ nuq (j+1) := by
    unfold nuq
    rcases le_total (Nat.floor (20 * y)) 22 with c | c
    · rw [hj, min_eq_left c]
      have := Nat.lt_floor_add_one (20 * y)
      push_cast; linarith
    · rw [hj, min_eq_right c]; push_cast; linarith
  rw [gI_piece j (by omega) y (by exact_mod_cast h1) (by exact_mod_cast h2), ← qv_cast]
  rfl

def chatQ (s : ℚ) : ℚ := if s = 3/10 then Dat.cs else Dat.gam * s + 1/100 * s ^ 2

/-- the five-value list of hypothesis (C) -/
def x0q : ℕ → ℚ := fun i => if i = 0 then 0 else if i = 1 then 541/1000 else if i = 2 then 837/1000
  else if i = 3 then 1073/1000 else 1094/1000
def S0q : ℕ → ℚ := fun i => if i = 0 then 1 else if i = 1 then 3/10 else if i = 2 then 73/1000
  else if i = 3 then 11/200 else 291/10000

theorem FX0_pos : 0 < FfQ gQ chatQ 5 x0q S0q := by decide +kernel
theorem x0q_mem : ∀ i < 5, 0 ≤ x0q i ∧ x0q i ≤ 23/20 := by decide +kernel
theorem mu_mem : 0 ≤ x0q 0 + LamQ id id 5 x0q S0q ∧ x0q 0 + LamQ id id 5 x0q S0q ≤ 23/20 := by
  decide +kernel

lemma X0_LR : IsLR (23/20) (Tset (1/10) (3/10)) 5 (fun i => (x0q i : ℝ)) (fun i => (S0q i : ℝ)) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp [x0q] <;> norm_num
  · intro i j hij hj
    have : j < 5 := hj
    have : i ≤ j := hij
    interval_cases j <;> interval_cases i <;> simp [x0q] <;> norm_num
  · simp [S0q]
  · intro i hi1 hi
    have : i < 5 := hi
    interval_cases i <;> simp [S0q, Tset] <;> norm_num
  · intro i hi1 hi
    have : i < 4 := by omega
    interval_cases i <;> simp [S0q] <;> norm_num

lemma X0_F : 0 < Ff gI eR 5 (fun i => (x0q i : ℝ)) (fun i => (S0q i : ℝ)) := by
  rw [Ff_cast gI eR gQ chatQ 5 x0q S0q
    (fun i hi => gI_gQ _ (x0q_mem i hi).1 (x0q_mem i hi).2)
    (by have := gI_gQ _ mu_mem.1 mu_mem.2; push_cast at this; exact this)
    (fun i hi1 hi => by
      simp only [eR, chat, chatQ]
      by_cases hs : S0q i = 3/10
      · have : ((S0q i : ℚ) : ℝ) = 3/10 := by rw [hs]; norm_num
        rw [if_pos this, if_pos hs]
      · have : ((S0q i : ℚ) : ℝ) ≠ 3/10 := by
          intro e; apply hs; exact_mod_cast (show ((S0q i : ℚ) : ℝ) = ((3/10 : ℚ) : ℝ) by
            rw [e]; norm_num)
        rw [if_neg this, if_neg hs]; push_cast; ring)
    (by norm_num)]
  exact_mod_cast FX0_pos

/-! ### The theorem -/

lemma hlipI : ∀ x ∈ Set.Icc (0:ℝ) (23/20), ∀ y ∈ Set.Icc (0:ℝ) (23/20),
    |gdI x - gdI y| ≤ 60 * |x - y| := by
  intro x hx y hy; have := gdI_lip x hx y hy; rwa [Dat.c_L] at this

theorem rdu_wmain_full : ∀ k : ℕ, 1 ≤ k → ∃ u h : ℝ → ℝ,
    IsUtility 0 (23/20) u ∧ ContDiff ℝ 1 u ∧ IsWeighting h ∧
      kWRA k 0 (23/20) u h ∧ ¬ WRA 0 (23/20) u h :=
  main_abstract (B := 23/20) (p := 1/10) (ts := 3/10) (γ := γR) (η := 1/100) (cs := csR)
    (L := 60) (δ0 := ((Dat.del0 : ℚ) : ℝ)) (M := 5) gI_deriv hlipI gdI_bd gI_contDiff
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [γR]; rw [Dat.c_gam]; norm_num) (by norm_num)
    (by simp only [csR]; rw [Dat.c_cs]; norm_num) (by rw [Dat.c_del0]; norm_num)
    (by norm_num) (by norm_num) H0_cert HI HII HIV X0_LR X0_F

end WMain.Chk

#print axioms WMain.Chk.rdu_wmain_full
#print axioms WMain.main_abstract
#print axioms WMain.splitting
#print axioms WMain.Chk.H0_cert
#print axioms WMain.Chk.IV_cert
