/-
# rm:prud:reach, first sentence: the endgame (Lemma `rmP:prud:end`, merged into one step)

From the mixture `η A + (1 - η) law(T)` (`T = Y + d`, grid masses `τ = onGrid SG pG (· + d) g`)
one ⊑-step reaches `law(Y + δ)` with `δ = 2 d`, provided
`η (g K - g 0) ≤ (1 - η) d q` (`q` the mass of the top atom of `Y`, `g K = max Y + d`).
The coupling (a finite joint pmf): the `η`-part `A ⊗ law(Y + δ)` (independent coupling, as
allowed by the proof text: "any coupling of A with law(T)"), the `(1 - η)`-part `t ↦ t + d`.
This is the proof text's Step 1 followed by a shift; the proof text uses two steps plus a
final constant shift, here these are merged into one ⊑-step (same estimate:
`E[(V-c)_+ H] ≥ (g K - c)_+ ((1 - η) d q - η L) ≥ 0`).
-/
import R2Upwind

namespace RMReach2

open MeasureTheory Finset RMPrudReach2

noncomputable section

def ew (a : ℕ → ℝ) (pG : ℝ → ℝ) (η : ℝ) : (ℕ × ℝ) ⊕ ℝ → ℝ :=
  Sum.elim (fun jy => η * a jy.1 * pG jy.2) (fun y => (1 - η) * pG y)

def epts (g : ℕ → ℝ) (d δ : ℝ) : (ℕ × ℝ) ⊕ ℝ → ℝ × ℝ :=
  Sum.elim (fun jy => (g jy.1, jy.2 + δ)) (fun y => (y + d, y + δ))

theorem ew_sum (g a : ℕ → ℝ) (K : ℕ) (SG : Finset ℝ) (pG : ℝ → ℝ) (η d δ : ℝ)
    (F : ℝ × ℝ → ℝ) :
    ∑ i ∈ (range (K + 1) ×ˢ SG).disjSum SG, ew a pG η i * F (epts g d δ i) =
      η * ∑ j ∈ range (K + 1), a j * ∑ y ∈ SG, pG y * F (g j, y + δ) +
        (1 - η) * ∑ y ∈ SG, pG y * F (y + d, y + δ) := by
  rw [sum_disjSum, sum_product]
  simp only [ew, epts, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  · rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring

theorem sum_shift {SG : Finset ℝ} {pG : ℝ → ℝ} (hG1 : ∑ y ∈ SG, pG y = 1) (c : ℝ) :
    ∑ y ∈ SG, pG y * (y + c) = ∑ y ∈ SG, pG y * y + c := by
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, hG1, one_mul]

/-- **endgame step.** -/
theorem end_step {g : ℕ → ℝ} (hg : StrictMono g) {K : ℕ} {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (ha : ∑ k ∈ range (K + 1), a k = 1) {SG : Finset ℝ} {pG : ℝ → ℝ}
    (hG0 : ∀ y ∈ SG, 0 ≤ pG y) (hG1 : ∑ y ∈ SG, pG y = 1) {d δ η q yb : ℝ} (hd : 0 < d)
    (hδ : δ = 2 * d) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hSG : ∀ y ∈ SG, ∃ j ≤ K, g j = y + d)
    (hyb : yb ∈ SG) (hgK : g K = yb + d) (hq : q = pG yb)
    (hmean : ∑ j ∈ range (K + 1), a j * g j ≤ ∑ y ∈ SG, pG y * y)
    (hηL : η * (g K - g 0) ≤ (1 - η) * d * q) :
    SqStep (fmS (range (K + 1)) (mix a (onGrid SG pG (· + d) g) η) g)
      (fmS SG pG (fun y => y + δ)) := by
  have hcs := ew_sum g a K SG pG η d δ
  have hreg := regrid hg SG pG (· + d) hSG
  -- the first marginal against a test function
  have hm1 : ∀ f : ℝ → ℝ, ∑ i ∈ (range (K + 1) ×ˢ SG).disjSum SG,
      ew a pG η i * f (epts g d δ i).1 =
      ∑ j ∈ range (K + 1), mix a (onGrid SG pG (· + d) g) η j * f (g j) := by
    intro f
    have h := hcs (fun p => f p.1)
    simp only at h
    rw [h]
    have e1 : ∀ j ∈ range (K + 1), a j * ∑ y ∈ SG, pG y * f (g j) = a j * f (g j) :=
      fun j _ => by rw [← sum_mul, hG1, one_mul]
    rw [sum_congr rfl e1]
    simp only [mix, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [hreg f]
  have hm2 : ∀ f : ℝ → ℝ, ∑ i ∈ (range (K + 1) ×ˢ SG).disjSum SG,
      ew a pG η i * f (epts g d δ i).2 = ∑ y ∈ SG, pG y * f (y + δ) := by
    intro f
    have h := hcs (fun p => f p.2)
    simp only at h
    rw [h, ← sum_mul, ha, one_mul]; ring
  have hmix0 : ∀ j, 0 ≤ mix a (onGrid SG pG (· + d) g) η j := fun j => by
    unfold mix
    have := ha0 j
    have := onGrid_nonneg hG0 (· + d) g j
    have : 0 ≤ 1 - η := by linarith
    positivity
  refine sqStep_of_coupling ((range (K + 1) ×ˢ SG).disjSum SG) (w := ew a pG η) ?_
    (epts g d δ) ?_ ?_ ?_ (fun j _ => hmix0 j) hG0 hm1 hm2
  · intro i hi
    rcases i with ⟨j, y⟩ | y
    · have hy : y ∈ SG := by simp at hi; exact hi.2
      simp only [ew, Sum.elim_inl]
      exact mul_nonneg (mul_nonneg hη0 (ha0 j)) (hG0 y hy)
    · have hy : y ∈ SG := by simpa using hi
      simp only [ew, Sum.elim_inr]
      exact mul_nonneg (by linarith) (hG0 y hy)
  · have h := hm2 (fun _ => 1)
    simp only [mul_one] at h
    rw [h, hG1]
  · have e : ∑ i ∈ (range (K + 1) ×ˢ SG).disjSum SG,
        ew a pG η i * ((epts g d δ i).2 - (epts g d δ i).1) =
        ∑ i ∈ (range (K + 1) ×ˢ SG).disjSum SG, ew a pG η i * (epts g d δ i).2 -
          ∑ i ∈ (range (K + 1) ×ˢ SG).disjSum SG, ew a pG η i * (epts g d δ i).1 := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    have h1 := hm1 id
    have h2 := hm2 id
    simp only [id] at h1 h2
    rw [e, h1, h2]
    have hτg := hreg id
    simp only [id] at hτg
    simp only [mix, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [hτg, sum_shift hG1, sum_shift hG1]
    nlinarith
  · intro c
    have h := hcs (fun p => max (p.1 - c) 0 * (p.2 - p.1))
    simp only at h
    rw [h]
    set P := max (g K - c) 0
    have hP : 0 ≤ P := le_max_right _ _
    -- the moved part
    have b1 : ∀ j ∈ range (K + 1), ∀ y ∈ SG,
        -(P * (g K - g 0)) ≤ max (g j - c) 0 * (y + δ - g j) := by
      intro j hj y hy
      have hjK := Nat.lt_succ_iff.mp (mem_range.mp hj)
      obtain ⟨k, hk, hgk⟩ := hSG y hy
      have l1 := hg.monotone (Nat.zero_le k)
      have l2 := hg.monotone hjK
      have l3 := hg.monotone (Nat.zero_le j)
      have hm0 : 0 ≤ max (g j - c) 0 := le_max_right _ _
      have hmP : max (g j - c) 0 ≤ P := max_le_max (by linarith) le_rfl
      have : -(g K - g 0) ≤ y + δ - g j := by linarith
      nlinarith
    have s1 : -(P * (g K - g 0)) ≤
        ∑ j ∈ range (K + 1), a j * ∑ y ∈ SG, pG y * (max (g j - c) 0 * (y + δ - g j)) := by
      calc -(P * (g K - g 0)) = ∑ j ∈ range (K + 1), a j * ∑ y ∈ SG, pG y * (-(P * (g K - g 0))) := by
            rw [← sum_mul, ← sum_mul, hG1, ha]; ring
        _ ≤ _ := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (b1 j hj y hy) (hG0 y hy)) (ha0 j)
    -- the shifted part: the top atom alone
    have s2 : q * (P * d) ≤ ∑ y ∈ SG, pG y * (max (y + d - c) 0 * (y + δ - (y + d))) := by
      have : q * (P * d) = pG yb * (max (yb + d - c) 0 * (yb + δ - (yb + d))) := by
        have hP' : max (yb + d - c) 0 = P := by simp only [P, hgK]
        rw [hq, hP', hδ]; ring
      rw [this]
      refine single_le_sum (f := fun y => pG y * (max (y + d - c) 0 * (y + δ - (y + d))))
        (fun y hy => mul_nonneg (hG0 y hy) (mul_nonneg (le_max_right _ _) (by linarith))) hyb
    have k1 := mul_le_mul_of_nonneg_left s1 hη0
    have k2 := mul_le_mul_of_nonneg_left s2 (by linarith : (0:ℝ) ≤ 1 - η)
    have k3 : 0 ≤ P * ((1 - η) * d * q - η * (g K - g 0)) := mul_nonneg hP (by linarith)
    nlinarith

end

end RMReach2
