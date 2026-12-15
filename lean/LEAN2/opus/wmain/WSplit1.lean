/-
rdu:wmain, splitting criterion part 1: Taylor bounds from a Lipschitz derivative, Abel summation
from an index, and the near-degenerate bound `F ≤ -κ W + C W²` (Step 1 of the splitting
criterion, in the form used here: levels in `T = [0,p] ∪ {t*}` and hypothesis (H0)).
-/
import WCore2

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain
open LPB1

lemma le_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t, HasDerivAt f (f' t) t) (h : ∀ t ∈ Set.Icc a b, f' t ≤ 0) : f b ≤ f a := by
  have hd : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have := antitoneOn_of_deriv_nonpos (convex_Icc a b) hd.continuous.continuousOn
    hd.differentiableOn (fun t ht => by
      rw [(hf t).deriv]; exact h t (interior_subset ht))
  exact this ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

section taylor
variable {g gd : ℝ → ℝ} {B L : ℝ}
  (hd : ∀ x, HasDerivAt g (gd x) x)
  (hlip : ∀ x ∈ Set.Icc 0 B, ∀ y ∈ Set.Icc 0 B, |gd x - gd y| ≤ L * |x - y|)
include hd hlip

lemma taylor_le (x y : ℝ) (hx : x ∈ Set.Icc 0 B) (hy : y ∈ Set.Icc 0 B) :
    g y - g x - gd x * (y - x) ≤ L / 2 * (y - x) ^ 2 := by
  rcases le_total x y with hxy | hxy
  · have := le_of_deriv_nonpos (f := fun t => g t - g x - gd x * (t - x) - L/2 * (t - x)^2)
      (f' := fun t => gd t - gd x - L * (t - x)) hxy
      (fun t => by
        have := ((hd t).sub_const (g x)).sub (((hasDerivAt_id t).sub_const x).const_mul (gd x))
        have h2 := (((hasDerivAt_id t).sub_const x).pow 2).const_mul (L/2)
        exact (this.sub h2).congr_deriv (by simp; ring))
      (fun t ht => by
        have htm : t ∈ Set.Icc 0 B := ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩
        have := hlip t htm x hx
        rw [abs_of_nonneg (by linarith [ht.1] : (0:ℝ) ≤ t - x)] at this
        linarith [le_abs_self (gd t - gd x)])
    simp at this; linarith
  · have := le_of_deriv_nonpos (f := fun t => -(g t - g x - gd x * (t - x) - L/2 * (t - x)^2))
      (f' := fun t => -(gd t - gd x - L * (t - x))) hxy
      (fun t => by
        have := ((hd t).sub_const (g x)).sub (((hasDerivAt_id t).sub_const x).const_mul (gd x))
        have h2 := (((hasDerivAt_id t).sub_const x).pow 2).const_mul (L/2)
        exact (this.sub h2).neg.congr_deriv (by simp; ring))
      (fun t ht => by
        have htm : t ∈ Set.Icc 0 B := ⟨le_trans hy.1 ht.1, le_trans ht.2 hx.2⟩
        have := hlip t htm x hx
        rw [abs_of_nonpos (by linarith [ht.2] : t - x ≤ 0)] at this
        linarith [neg_abs_le (gd t - gd x)])
    simp at this; linarith

lemma taylor_ge (x y : ℝ) (hx : x ∈ Set.Icc 0 B) (hy : y ∈ Set.Icc 0 B) :
    -(L / 2 * (y - x) ^ 2) ≤ g y - g x - gd x * (y - x) := by
  rcases le_total x y with hxy | hxy
  · have := le_of_deriv_nonpos (f := fun t => -(g t - g x - gd x * (t - x) + L/2 * (t - x)^2))
      (f' := fun t => -(gd t - gd x + L * (t - x))) hxy
      (fun t => by
        have := ((hd t).sub_const (g x)).sub (((hasDerivAt_id t).sub_const x).const_mul (gd x))
        have h2 := (((hasDerivAt_id t).sub_const x).pow 2).const_mul (L/2)
        exact (this.add h2).neg.congr_deriv (by simp; ring))
      (fun t ht => by
        have htm : t ∈ Set.Icc 0 B := ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩
        have := hlip t htm x hx
        rw [abs_of_nonneg (by linarith [ht.1] : (0:ℝ) ≤ t - x)] at this
        linarith [neg_abs_le (gd t - gd x)])
    simp at this; linarith
  · have := le_of_deriv_nonpos (f := fun t => (g t - g x - gd x * (t - x) + L/2 * (t - x)^2))
      (f' := fun t => (gd t - gd x + L * (t - x))) hxy
      (fun t => by
        have := ((hd t).sub_const (g x)).sub (((hasDerivAt_id t).sub_const x).const_mul (gd x))
        have h2 := (((hasDerivAt_id t).sub_const x).pow 2).const_mul (L/2)
        exact (this.add h2).congr_deriv (by simp; ring))
      (fun t ht => by
        have htm : t ∈ Set.Icc 0 B := ⟨le_trans hy.1 ht.1, le_trans ht.2 hx.2⟩
        have := hlip t htm x hx
        rw [abs_of_nonpos (by linarith [ht.2] : t - x ≤ 0)] at this
        linarith [le_abs_self (gd t - gd x)])
    simp at this; linarith

end taylor

/-- Abel summation from index `m`. -/
lemma abel_from (a b : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, a i * (b i - b (i-1)) =
      ∑ i ∈ Finset.Ico m n, (a i - a (i+1)) * (b i - b (m-1)) + a n * (b (n-1) - b (m-1)) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have : m - 1 = m - 1 := rfl
      ring
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, Finset.sum_Ico_succ_top hmn, ih]
    have : n + 1 - 1 = n := by omega
    rw [this]; ring

/-- the hybrid cost `ĉ`: `c(s) = γ s + η s²` on the band, `c*` at `t*` -/
noncomputable def chat (γ η cs ts : ℝ) (s : ℝ) : ℝ := if s = ts then cs else γ * s + η * s ^ 2

section LRfacts
variable {B p ts : ℝ} {n : ℕ} {x S : ℕ → ℝ}

lemma LR_dx (h : IsLR B (Tset p ts) n x S) : ∀ i ∈ Finset.Ico 1 n, 0 ≤ x i - x (i-1) := by
  intro i hi
  have hi' := Finset.mem_Ico.1 hi
  exact sub_nonneg.2 (h.xmono (i-1) i (by omega) hi'.2)

lemma Lam_tele (φ : ℝ → ℝ) (c : ℝ) (hφ : ∀ i ∈ Finset.Ico 1 n, φ (S i) = c) (ψ : ℝ → ℝ) (hn : 1 ≤ n) :
    Lam φ ψ n x S = c * (ψ (x (n-1)) - ψ (x 0)) := by
  unfold Lam
  rw [Finset.sum_congr rfl (fun i hi => by rw [hφ i hi])]
  have := abel_from (fun _ => c) (fun i => ψ (x i)) 1 n hn
  simp only [sub_self, zero_mul, Finset.sum_const_zero, zero_add] at this
  rw [this]

lemma Lam_Sx (φ ψ : ℝ → ℝ) : Lam φ ψ n x S = Lam φ ψ n x (Sx n S) := by
  unfold Lam
  apply Finset.sum_congr rfl
  intro i hi
  unfold Sx; rw [if_pos (Finset.mem_Ico.1 hi).2]

lemma W_nonneg (hp : 0 < p) (hpts : p < ts) (hts : ts < 1) (h : IsLR B (Tset p ts) n x S) :
    0 ≤ Wf n x S := by
  unfold Wf Lam
  apply Finset.sum_nonneg
  intro i hi
  have hi' := Finset.mem_Ico.1 hi
  exact mul_nonneg (Tset_sub hp hpts hts (h.Smem i hi'.1 hi'.2)).1 (LR_dx h i hi)

lemma W_le_spread (hp : 0 < p) (hpts : p < ts) (hts : ts < 1) (h : IsLR B (Tset p ts) n x S) :
    Wf n x S ≤ x (n-1) - x 0 := by
  have e := Lam_tele (n := n) (x := x) (S := S) (fun _ => (1:ℝ)) 1 (fun _ _ => rfl) id h.pos
  have : Wf n x S ≤ Lam (fun _ => (1:ℝ)) id n x S := by
    unfold Wf Lam
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    exact mul_le_mul_of_nonneg_right (Tset_sub hp hpts hts (h.Smem i hi'.1 hi'.2)).2 (LR_dx h i hi)
  rw [e] at this; simpa using this

lemma S_le_S1 (hp : 0 < p) (hpts : p < ts) (hts : ts < 1) (h : IsLR B (Tset p ts) n x S) :
    ∀ i, 1 ≤ i → i < n → S i ≤ S 1 := by
  intro i hi hin
  induction i, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih => exact le_trans (h.Santi i hi hin) (ih (by omega))

lemma T_le_ts (hp : 0 < p) (hpts : p < ts) {s : ℝ} (hs : s ∈ Tset p ts) : s ≤ ts := by
  rcases hs with hs | hs
  · linarith [hs.2]
  · rw [Set.mem_singleton_iff.1 hs]

end LRfacts

/-- Near-degenerate bound: `F ≤ -κ W + C W²` with `κ = min δ₀ (c*/t*)`, `C = L (3/(2t*) + 1/2)`,
for lists whose levels from index 2 on lie in the band. -/
theorem nd_bound {B p ts γ η cs L δ0 : ℝ} {g gd : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt g (gd x) x)
    (hlip : ∀ x ∈ Set.Icc 0 B, ∀ y ∈ Set.Icc 0 B, |gd x - gd y| ≤ L * |x - y|)
    (hp : 0 < p) (hpts : p < ts) (hts : ts < 1) (hγ : 0 < γ) (hη : 0 ≤ η) (hcs : 0 < cs)
    (hδ0 : 0 < δ0) (hL : 0 ≤ L)
    (H0 : ∀ x y, 0 ≤ x → x ≤ y → y ≤ B → g y - g x - gd x * (y - x) ≤ (γ - δ0) * (y - x))
    {n : ℕ} {x S : ℕ → ℝ} (h : IsLR B (Tset p ts) n x S) (hband : ∀ i, 2 ≤ i → i < n → S i ≤ p) :
    Ff g (chat γ η cs ts) n x S ≤
      -(min δ0 (cs / ts)) * Wf n x S + L * (3 / (2 * ts) + 1 / 2) * (Wf n x S) ^ 2 := by
  have hts0 : 0 < ts := by linarith
  set W := Wf n x S with hWdef
  set a := x 0 with ha
  have hn := h.pos
  have hW0 : 0 ≤ W := W_nonneg hp hpts hts h
  have hWle := W_le_spread hp hpts hts h
  have hxa : a ∈ Set.Icc 0 B := h.xmem 0 (by omega)
  have hxl : x (n-1) ∈ Set.Icc 0 B := h.xmem (n-1) (by omega)
  have haW : a + W ∈ Set.Icc 0 B := ⟨by linarith [hxa.1], by linarith [hxl.2]⟩
  have hT1 := Tset_sub hp hpts hts
  have hgm := taylor_ge hd hlip a (a + W) hxa haW
  have hκ1 : min δ0 (cs / ts) ≤ δ0 := min_le_left _ _
  have hκ2 : min δ0 (cs / ts) ≤ cs / ts := min_le_right _ _
  have hCq : L / 2 ≤ L * (3 / (2 * ts) + 1 / 2) := by
    have : 0 ≤ L * (3 / (2 * ts)) := mul_nonneg hL (by positivity)
    nlinarith
  -- masses
  have hπ : ∀ i ∈ Finset.Ico 1 n, 0 ≤ Sx n S i - Sx n S (i+1) := by
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    unfold Sx; rw [if_pos hi'.2]
    by_cases h2 : i + 1 < n
    · rw [if_pos h2]; linarith [h.Santi i hi'.1 h2]
    · rw [if_neg h2]; linarith [(hT1 (h.Smem i hi'.1 hi'.2)).1]
  have hSxn : Sx n S n = 0 := by unfold Sx; rw [if_neg (lt_irrefl n)]
  by_cases hB : 2 ≤ n ∧ S 1 = ts
  · -- case B: first level t*
    obtain ⟨hn2, hS1⟩ := hB
    set b := x 1 with hb
    have hxb : b ∈ Set.Icc 0 B := h.xmem 1 (by omega)
    have hab : a ≤ b := h.xmono 0 1 (by omega) (by omega)
    set D := b - a with hD
    set W2 := ∑ i ∈ Finset.Ico 2 n, S i * (x i - x (i-1)) with hW2
    have hsplit : ∀ φ ψ : ℝ → ℝ, Lam φ ψ n x S =
        φ ts * (ψ b - ψ a) + ∑ i ∈ Finset.Ico 2 n, φ (S i) * (ψ (x i) - ψ (x (i-1))) := by
      intro φ ψ
      unfold Lam
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n), hS1]
    have hWeq : W = ts * D + W2 := by
      rw [hWdef]; unfold Wf; rw [hsplit]; simp [hW2, hD, hb, ha]
    have hW2nn : 0 ≤ W2 := by
      apply Finset.sum_nonneg
      intro i hi
      have hi' := Finset.mem_Ico.1 hi
      exact mul_nonneg (hT1 (h.Smem i (by omega) hi'.2)).1
        (LR_dx h i (Finset.mem_Ico.2 ⟨by omega, hi'.2⟩))
    have hD0 : 0 ≤ D := by rw [hD]; linarith
    -- Abel from index 2
    have hab2 : ∀ ψ : ℝ → ℝ, ∑ i ∈ Finset.Ico 2 n, S i * (ψ (x i) - ψ (x (i-1))) =
        ∑ i ∈ Finset.Ico 2 n, (Sx n S i - Sx n S (i+1)) * (ψ (x i) - ψ b) := by
      intro ψ
      have e := abel_from (Sx n S) (fun i => ψ (x i)) 2 n hn2
      rw [hSxn, zero_mul, add_zero] at e
      rw [← e]
      apply Finset.sum_congr rfl
      intro i hi
      unfold Sx; rw [if_pos (Finset.mem_Ico.1 hi).2]
    have hab2x : W2 = ∑ i ∈ Finset.Ico 2 n, (Sx n S i - Sx n S (i+1)) * (x i - b) := by
      have := hab2 id; simp only [id] at this; rw [hW2]; exact this
    have hG2 : ∑ i ∈ Finset.Ico 2 n, S i * (g (x i) - g (x (i-1))) ≤ (gd b + γ - δ0) * W2 := by
      rw [hab2 g, hab2x, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_Ico.1 hi
      have hπi := hπ i (Finset.mem_Ico.2 ⟨by omega, hi'.2⟩)
      have hxi := h.xmem i hi'.2
      have hbi : b ≤ x i := h.xmono 1 i (by omega) hi'.2
      have h0 := H0 b (x i) hxb.1 hbi hxi.2
      have h1 : g (x i) - g b ≤ (gd b + γ - δ0) * (x i - b) := by linarith
      have := mul_le_mul_of_nonneg_left h1 hπi
      calc (Sx n S i - Sx n S (i + 1)) * (g (x i) - g b)
          ≤ (Sx n S i - Sx n S (i + 1)) * ((gd b + γ - δ0) * (x i - b)) := this
        _ = (gd b + γ - δ0) * ((Sx n S i - Sx n S (i + 1)) * (x i - b)) := by ring
    have hC2 : γ * W2 ≤ ∑ i ∈ Finset.Ico 2 n, chat γ η cs ts (S i) * (x i - x (i-1)) := by
      rw [hW2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_Ico.1 hi
      have hSp := hband i hi'.1 hi'.2
      have hne : S i ≠ ts := by intro e; linarith
      have hdx := LR_dx h i (Finset.mem_Ico.2 ⟨by omega, hi'.2⟩)
      unfold chat; rw [if_neg hne]
      have : 0 ≤ η * S i ^ 2 * (x i - x (i-1)) := by positivity
      calc γ * (S i * (x i - x (i - 1))) = γ * S i * (x i - x (i - 1)) := by ring
        _ ≤ γ * S i * (x i - x (i - 1)) + η * S i ^ 2 * (x i - x (i-1)) := by linarith
        _ = (γ * S i + η * S i ^ 2) * (x i - x (i - 1)) := by ring
    have hgb : g b - g a - gd a * D ≤ L / 2 * D ^ 2 := taylor_le hd hlip a b hxa hxb
    have hgd : gd b - gd a ≤ L * D := by
      have := hlip b hxb a hxa
      rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
      linarith [le_abs_self (gd b - gd a)]
    have hct : chat γ η cs ts ts = cs := by unfold chat; simp
    have hFeq : Ff g (chat γ η cs ts) n x S = g a + (ts * (g b - g a) +
        ∑ i ∈ Finset.Ico 2 n, S i * (g (x i) - g (x (i-1)))) - g (a + W) -
        (cs * D + ∑ i ∈ Finset.Ico 2 n, chat γ η cs ts (S i) * (x i - x (i-1))) := by
      unfold Ff
      rw [hsplit id g, hsplit (chat γ η cs ts) id, hct]
      simp only [id]
      rfl
    have q1 : ts * (g b - g a - gd a * D) ≤ ts * (L / 2 * D ^ 2) :=
      mul_le_mul_of_nonneg_left hgb hts0.le
    have q2 : (gd b - gd a) * W2 ≤ L * D * W2 := mul_le_mul_of_nonneg_right hgd hW2nn
    have e2 : gd a * W = gd a * (ts * D) + gd a * W2 := by rw [hWeq]; ring
    have hF : Ff g (chat γ η cs ts) n x S ≤
        ts * (L / 2 * D ^ 2) + L * D * W2 - δ0 * W2 - cs * D + L / 2 * W ^ 2 := by
      rw [hFeq]
      have r1 : ts * (g b - g a - gd a * D) = ts * (g b - g a) - gd a * (ts * D) := by ring
      have r2 : (gd b - gd a) * W2 = (gd b + γ - δ0) * W2 - γ * W2 + δ0 * W2 - gd a * W2 := by ring
      linarith
    have hDW : ts * D ≤ W := by linarith
    have hD2 : ts * D ^ 2 ≤ W ^ 2 / ts := by
      rw [le_div_iff₀ hts0]
      have : (ts * D) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by positivity) hDW 2
      calc ts * D ^ 2 * ts = (ts * D) ^ 2 := by ring
        _ ≤ W ^ 2 := this
    have hDW2 : D * W2 ≤ W ^ 2 / ts := by
      rw [le_div_iff₀ hts0]
      have htd : 0 ≤ ts * D := mul_nonneg hts0.le hD0
      have : ts * D * W2 ≤ W * W := mul_le_mul hDW (by linarith) hW2nn hW0
      calc D * W2 * ts = ts * D * W2 := by ring
        _ ≤ W * W := this
        _ = W ^ 2 := by ring
    have hlin : -δ0 * W2 - cs * D ≤ -(min δ0 (cs / ts)) * W := by
      rw [hWeq]
      have e1 : cs * D = cs / ts * (ts * D) := by field_simp
      have h1 : min δ0 (cs / ts) * W2 ≤ δ0 * W2 := mul_le_mul_of_nonneg_right hκ1 hW2nn
      have h2 : min δ0 (cs / ts) * (ts * D) ≤ cs / ts * (ts * D) :=
        mul_le_mul_of_nonneg_right hκ2 (by positivity)
      have e4 : -(min δ0 (cs / ts)) * (ts * D + W2) =
        -(min δ0 (cs / ts) * W2) - min δ0 (cs / ts) * (ts * D) := by ring
      rw [e4]; linarith
    have e3 : L * (3 / (2 * ts) + 1 / 2) * W ^ 2 = L / 2 * (W ^ 2 / ts) + L * (W ^ 2 / ts)
        + L / 2 * W ^ 2 := by field_simp; ring
    rw [e3]
    have q3 : ts * (L / 2 * D ^ 2) ≤ L / 2 * (W ^ 2 / ts) := by
      have := mul_le_mul_of_nonneg_left hD2 (by linarith : 0 ≤ L / 2)
      calc ts * (L / 2 * D ^ 2) = L / 2 * (ts * D ^ 2) := by ring
        _ ≤ _ := this
    have q4 : L * D * W2 ≤ L * (W ^ 2 / ts) := by
      have := mul_le_mul_of_nonneg_left hDW2 hL
      calc L * D * W2 = L * (D * W2) := by ring
        _ ≤ _ := this
    linarith
  · -- case A: all levels in the band
    have hband' : ∀ i ∈ Finset.Ico 1 n, S i ≤ p ∧ 0 ≤ S i ∧ S i ≠ ts := by
      intro i hi
      have hi' := Finset.mem_Ico.1 hi
      have hn2 : 2 ≤ n := by omega
      have hS1T := h.Smem 1 le_rfl (by omega)
      have hS1ne : S 1 ≠ ts := fun e => hB ⟨hn2, e⟩
      have hS1p : S 1 ≤ p := by
        rcases hS1T with h1 | h1
        · exact h1.2
        · exact absurd (Set.mem_singleton_iff.1 h1) hS1ne
      have := S_le_S1 hp hpts hts h i hi'.1 hi'.2
      refine ⟨le_trans this hS1p, (hT1 (h.Smem i hi'.1 hi'.2)).1, ?_⟩
      intro e; linarith
    have hab1 : ∀ ψ : ℝ → ℝ, Lam id ψ n x S =
        ∑ i ∈ Finset.Ico 1 n, (Sx n S i - Sx n S (i+1)) * (ψ (x i) - ψ a) := by
      intro ψ
      have e := abel_from (Sx n S) (fun i => ψ (x i)) 1 n hn
      rw [hSxn, zero_mul, add_zero] at e
      unfold Lam
      rw [← e]
      apply Finset.sum_congr rfl
      intro i hi
      unfold Sx; simp only [id]; rw [if_pos (Finset.mem_Ico.1 hi).2]
    have hG : Lam id g n x S ≤ (gd a + γ - δ0) * W := by
      have hWx : W = ∑ i ∈ Finset.Ico 1 n, (Sx n S i - Sx n S (i+1)) * (x i - a) := by
        have := hab1 id; simp only [id] at this; rw [hWdef]; unfold Wf; rw [this]
      rw [hab1 g, hWx, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_Ico.1 hi
      have hπi := hπ i hi
      have hxi := h.xmem i hi'.2
      have hai : a ≤ x i := h.xmono 0 i (by omega) hi'.2
      have h0 := H0 a (x i) hxa.1 hai hxi.2
      have h1 : g (x i) - g a ≤ (gd a + γ - δ0) * (x i - a) := by linarith
      have := mul_le_mul_of_nonneg_left h1 hπi
      calc (Sx n S i - Sx n S (i + 1)) * (g (x i) - g a)
          ≤ (Sx n S i - Sx n S (i + 1)) * ((gd a + γ - δ0) * (x i - a)) := this
        _ = (gd a + γ - δ0) * ((Sx n S i - Sx n S (i + 1)) * (x i - a)) := by ring
    have hC : γ * W ≤ Lam (chat γ η cs ts) id n x S := by
      rw [hWdef]; unfold Wf Lam; rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hSp, hS0, hne⟩ := hband' i hi
      have hdx := LR_dx h i hi
      unfold chat; rw [if_neg hne]
      simp only [id]
      have : 0 ≤ η * S i ^ 2 * (x i - x (i-1)) := by positivity
      calc γ * (S i * (x i - x (i - 1))) = γ * S i * (x i - x (i - 1)) := by ring
        _ ≤ γ * S i * (x i - x (i - 1)) + η * S i ^ 2 * (x i - x (i-1)) := by linarith
        _ = (γ * S i + η * S i ^ 2) * (x i - x (i - 1)) := by ring
    have hF : Ff g (chat γ η cs ts) n x S ≤ -δ0 * W + L / 2 * W ^ 2 := by
      unfold Ff
      rw [← hWdef]
      have e : gd a * W + (γ - δ0) * W = (gd a + γ - δ0) * W := by ring
      linarith
    have h1 : -δ0 * W ≤ -(min δ0 (cs / ts)) * W := by
      have := mul_le_mul_of_nonneg_right hκ1 hW0; linarith
    have h2 : L / 2 * W ^ 2 ≤ L * (3 / (2 * ts) + 1 / 2) * W ^ 2 :=
      mul_le_mul_of_nonneg_right hCq (sq_nonneg W)
    linarith

end WMain
