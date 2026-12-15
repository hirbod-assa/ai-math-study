import Mathlib
import Base

open Finset
namespace LPB1

lemma abel (A φ : ℕ → ℝ) : ∀ n, 1 ≤ n →
    ∑ i ∈ Finset.range n, (A i - A (i+1)) * φ i =
      A 0 * φ 0 - A n * φ (n-1) + ∑ i ∈ Finset.Ico 1 n, A i * (φ i - φ (i-1)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp; ring
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top hn]
    simp only [Nat.add_sub_cancel]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

lemma sig_zero {n : ℕ} {x p : ℕ → ℝ} (h : IsVec n x p) : sig p n 0 = 1 := by
  unfold sig; rw [← Finset.range_eq_Ico]; exact h.total

lemma sig_self (p : ℕ → ℝ) (n : ℕ) : sig p n n = 0 := by simp [sig]

lemma sig_succ (p : ℕ → ℝ) {n i : ℕ} (hi : i < n) : sig p n i = p i + sig p n (i+1) := by
  unfold sig; rw [Finset.sum_eq_sum_Ico_succ_bot hi]

lemma n_pos {n : ℕ} {x p : ℕ → ℝ} (h : IsVec n x p) : 1 ≤ n := by
  by_contra hc
  have : n = 0 := by omega
  have := h.total; simp [‹n = 0›] at this

/-- The first-order gap `F_{g,c}` of a lottery given by a weakly ordered vector. -/
noncomputable def Fgc (n : ℕ) (x p : ℕ → ℝ) (g c : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, p i * g (x i) - g (∑ i ∈ Finset.range n, p i * x i)
    - ∑ i ∈ Finset.Ico 1 n, c (sig p n i) * (x i - x (i-1))

/-- **rdu:mirror (i)**. -/
theorem mirror_i {n : ℕ} {x p : ℕ → ℝ} (H : IsVec n x p) (ε : ℝ) (g c h : ℝ → ℝ)
    (h0 : h 0 = 0) (h1 : h 1 = 1)
    (hc : ∀ i ∈ Finset.Ico 1 n, h (sig p n i) = sig p n i - ε * c (sig p n i)) :
    gap (fun t => t + ε * g t) h (ofVec n x p H) =
      ε * Fgc n x p g c - ε ^ 2 * ∑ i ∈ Finset.Ico 1 n, c (sig p n i) * (g (x i) - g (x (i-1))) := by
  have hn := n_pos H
  unfold gap
  rw [ofVec_V, ofVec_mean]
  set u : ℝ → ℝ := fun t => t + ε * g t with hu
  rw [abel (fun i => h (sig p n i)) (fun i => u (x i)) n hn]
  have hS := abel (fun i => sig p n i) (fun i => u (x i)) n hn
  have hpS : ∀ i ∈ Finset.range n, (sig p n i - sig p n (i+1)) * u (x i) = p i * u (x i) := by
    intro i hi
    rw [sig_succ p (Finset.mem_range.1 hi)]; ring
  rw [Finset.sum_congr rfl hpS, sig_zero H, sig_self] at hS
  simp only [sig_zero H, sig_self, h0, h1, zero_mul, sub_zero, one_mul]
  simp only [one_mul, zero_mul, sub_zero] at hS
  have hmid : ∑ i ∈ Finset.Ico 1 n, h (sig p n i) * (u (x i) - u (x (i-1)))
      = ∑ i ∈ Finset.Ico 1 n, sig p n i * (u (x i) - u (x (i-1)))
        - ε * ∑ i ∈ Finset.Ico 1 n, c (sig p n i) * (u (x i) - u (x (i-1))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hc i hi]; ring
  rw [hmid, show u (x 0) + (∑ i ∈ Finset.Ico 1 n, sig p n i * (u (x i) - u (x (i-1))) - ε * ∑ i ∈ Finset.Ico 1 n, c (sig p n i) * (u (x i) - u (x (i-1)))) = (u (x 0) + ∑ i ∈ Finset.Ico 1 n, sig p n i * (u (x i) - u (x (i-1)))) - ε * ∑ i ∈ Finset.Ico 1 n, c (sig p n i) * (u (x i) - u (x (i-1))) by ring, ← hS]
  have e1 : ∑ i ∈ Finset.range n, p i * u (x i) =
      ∑ i ∈ Finset.range n, p i * x i + ε * ∑ i ∈ Finset.range n, p i * g (x i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp only [hu]; ring)
  have e2 : ∑ i ∈ Finset.Ico 1 n, c (sig p n i) * (u (x i) - u (x (i-1)))
      = ∑ i ∈ Finset.Ico 1 n, c (sig p n i) * (x i - x (i-1))
        + ε * ∑ i ∈ Finset.Ico 1 n, c (sig p n i) * (g (x i) - g (x (i-1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp only [hu]; ring)
  rw [e1, e2]
  simp only [Fgc, hu]
  ring

/-- Reflection `1 - X`. -/
def refx (n : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun i => 1 - x (n - 1 - i)
def refp (n : ℕ) (p : ℕ → ℝ) : ℕ → ℝ := fun i => p (n - 1 - i)

lemma refl_range (n : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, F (n - 1 - i) = ∑ i ∈ Finset.range n, F i :=
  Finset.sum_range_reflect F n

lemma refp_isVec {n : ℕ} {x p : ℕ → ℝ} (H : IsVec n x p) : IsVec n (refx n x) (refp n p) := by
  refine ⟨fun i j hij hj => ?_, fun i hi => H.nonneg _ (by omega), ?_⟩
  · simp only [refx]
    have := H.mono (n - 1 - j) (n - 1 - i) (by omega) (by omega)
    linarith
  · simp only [refp]
    rw [refl_range n p]; exact H.total

lemma sig_refp {n : ℕ} {x p : ℕ → ℝ} (H : IsVec n x p) (d : ℕ) (hd : d ≤ n) :
    sig (refp n p) n (n - d) = ∑ k ∈ Finset.range d, p k := by
  induction d with
  | zero => simp [sig_self]
  | succ d ih =>
    rw [sig_succ _ (by omega : n - (d+1) < n), show n - (d+1) + 1 = n - d by omega, ih (by omega),
      Finset.sum_range_succ]
    simp only [refp, show n - 1 - (n - (d+1)) = d by omega]
    ring

lemma sig_complement {n : ℕ} {x p : ℕ → ℝ} (H : IsVec n x p) (d : ℕ) (hd : d ≤ n) :
    ∑ k ∈ Finset.range d, p k = 1 - sig p n d := by
  have := Finset.sum_range_add_sum_Ico p hd
  rw [H.total] at this
  unfold sig; linarith

/-- **rdu:mirror (ii)**: `F_{ĝ,ĉ}(1-X) = F_{g,c}(X)`. -/
theorem mirror_ii {n : ℕ} {x p : ℕ → ℝ} (H : IsVec n x p) (g c : ℝ → ℝ) :
    Fgc n (refx n x) (refp n p) (fun t => g (1 - t)) (fun s => c (1 - s)) = Fgc n x p g c := by
  have hn := n_pos H
  unfold Fgc
  have a1 : ∑ i ∈ Finset.range n, refp n p i * g (1 - refx n x i)
      = ∑ i ∈ Finset.range n, p i * g (x i) := by
    rw [← refl_range n (fun i => p i * g (x i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [refp, refx]; congr 2; ring
  have a2 : ∑ i ∈ Finset.range n, refp n p i * refx n x i
      = 1 - ∑ i ∈ Finset.range n, p i * x i := by
    have : ∑ i ∈ Finset.range n, refp n p i * refx n x i
        = ∑ i ∈ Finset.range n, (p i - p i * x i) := by
      rw [← refl_range n (fun i => p i - p i * x i)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [refp, refx]; ring
    rw [this, Finset.sum_sub_distrib, H.total]
  have a3 : ∑ i ∈ Finset.Ico 1 n, (fun s => c (1 - s)) (sig (refp n p) n i) *
        (refx n x i - refx n x (i-1)) = ∑ i ∈ Finset.Ico 1 n, c (sig p n i) * (x i - x (i-1)) := by
    refine Finset.sum_nbij' (fun i => n - i) (fun k => n - k) (fun i hi => ?_) (fun i hi => ?_)
      (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
    · rw [Finset.mem_Ico] at hi ⊢; omega
    · rw [Finset.mem_Ico] at hi ⊢; omega
    · rw [Finset.mem_Ico] at hi; omega
    · rw [Finset.mem_Ico] at hi; omega
    · rw [Finset.mem_Ico] at hi
      simp only [refx]
      have e : sig (refp n p) n i = 1 - sig p n (n - i) := by
        have := sig_refp H (n - i) (by omega)
        rw [show n - (n - i) = i by omega] at this
        rw [this, sig_complement H (n - i) (by omega)]
      rw [e, show 1 - (1 - sig p n (n - i)) = sig p n (n - i) by ring,
        show n - 1 - i = n - i - 1 by omega, show n - 1 - (i - 1) = n - i by omega]
      ring
  simp only [a1, a2, a3]
  rw [show 1 - (1 - ∑ i ∈ Finset.range n, p i * x i) = ∑ i ∈ Finset.range n, p i * x i by ring]

end LPB1
