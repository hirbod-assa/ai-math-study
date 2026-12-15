/-
rdu:wmain, splitting criterion part 3: inserting a split atom (Lemma "splitting an atom in the
first-order problem", with the midpoint level), and the reduction to lists whose levels from
index 2 on lie in the band.
-/
import WSplit2

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain
open LPB1

def insX (i : ℕ) (x : ℕ → ℝ) (y0 y1 : ℝ) : ℕ → ℝ :=
  fun j => if j < i then x j else if j = i then y0 else if j = i+1 then y1 else x (j-1)
def insS (i : ℕ) (S : ℕ → ℝ) (s : ℝ) : ℕ → ℝ :=
  fun j => if j ≤ i then S j else if j = i+1 then s else S (j-1)

lemma Lam_ins (φ ψ : ℝ → ℝ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i + 1 < n) (x S : ℕ → ℝ)
    (y0 y1 s : ℝ) :
    Lam φ ψ (n+1) (insX i x y0 y1) (insS i S s) = Lam φ ψ n x S +
      (φ (S i) * (ψ y0 - ψ (x i)) + φ s * (ψ y1 - ψ y0) + φ (S (i+1)) * (ψ (x i) - ψ y1)) := by
  unfold Lam
  set T : ℕ → ℝ := fun j => φ (S j) * (ψ (x j) - ψ (x (j-1))) with hT
  have hlow : ∀ j ∈ Finset.Ico 1 i,
      φ (insS i S s j) * (ψ (insX i x y0 y1 j) - ψ (insX i x y0 y1 (j-1))) = T j := by
    intro j hj; have := Finset.mem_Ico.1 hj
    simp only [insX, insS, hT, if_pos this.2, if_pos (by omega : j ≤ i), if_pos (by omega : j - 1 < i)]
  have hhigh : ∀ j ∈ Finset.Ico (i+3) (n+1),
      φ (insS i S s j) * (ψ (insX i x y0 y1 j) - ψ (insX i x y0 y1 (j-1))) = T (j-1) := by
    intro j hj; have := Finset.mem_Ico.1 hj
    simp only [insX, insS, hT, if_neg (by omega : ¬ j < i), if_neg (by omega : ¬ j ≤ i),
      if_neg (by omega : ¬ j = i), if_neg (by omega : ¬ j = i + 1), if_neg (by omega : ¬ j - 1 < i),
      if_neg (by omega : ¬ j - 1 = i), if_neg (by omega : ¬ j - 1 = i + 1)]
  have t1 : φ (insS i S s i) * (ψ (insX i x y0 y1 i) - ψ (insX i x y0 y1 (i-1))) =
      φ (S i) * (ψ y0 - ψ (x (i-1))) := by
    simp only [insX, insS, le_refl, if_true, lt_irrefl, if_false, if_pos (by omega : i - 1 < i)]
  have t2 : φ (insS i S s (i+1)) * (ψ (insX i x y0 y1 (i+1)) - ψ (insX i x y0 y1 (i+1-1))) =
      φ s * (ψ y1 - ψ y0) := by
    simp only [insX, insS, Nat.add_sub_cancel, if_neg (by omega : ¬ i + 1 ≤ i),
      if_neg (by omega : ¬ i + 1 < i), if_neg (by omega : ¬ i + 1 = i), lt_irrefl, if_false,
      if_true]
  have t3 : φ (insS i S s (i+2)) * (ψ (insX i x y0 y1 (i+2)) - ψ (insX i x y0 y1 (i+2-1))) =
      φ (S (i+1)) * (ψ (x (i+1)) - ψ y1) := by
    have e : i + 2 - 1 = i + 1 := by omega
    rw [e]
    simp only [insX, insS, if_neg (by omega : ¬ i + 2 ≤ i), if_neg (by omega : ¬ i + 2 = i + 1),
      if_neg (by omega : ¬ i + 2 < i), if_neg (by omega : ¬ i + 2 = i),
      if_neg (by omega : ¬ i + 1 < i), if_neg (by omega : ¬ i + 1 = i), if_true]
    rw [e]
  rw [← Finset.sum_Ico_consecutive _ hi1 (by omega : i ≤ n + 1),
    ← Finset.sum_Ico_consecutive _ hi1 (by omega : i ≤ n),
    Finset.sum_congr rfl hlow,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : i < n + 1), t1,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : i + 1 < n + 1), t2,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : i + 1 + 1 < n + 1)]
  have e3 : i + 1 + 1 = i + 2 := by omega
  rw [e3, t3]
  have e4 : i + 2 + 1 = i + 3 := by omega
  rw [e4, Finset.sum_congr rfl hhigh,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : i < n),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : i + 1 < n)]
  have e5 : ∑ j ∈ Finset.Ico (i + 3) (n + 1), T (j - 1) = ∑ j ∈ Finset.Ico (i + 1 + 1) n, T j := by
    have := Finset.sum_Ico_add' (fun j => T (j - 1)) (i + 2) n 1
    simp only [Nat.add_sub_cancel] at this
    rw [show i + 1 + 1 = i + 2 by omega, this]
  rw [e5]
  simp only [hT, Nat.add_sub_cancel]
  ring

lemma IsLR_ins {B p ts : ℝ} (hp : 0 < p) (hpts : p < ts) (hts : ts < 1) {n i : ℕ} {x S : ℕ → ℝ}
    (h : IsLR B (Tset p ts) n x S) (hi1 : 1 ≤ i) (hin : i + 1 < n) (y0 y1 s : ℝ)
    (h0 : x (i-1) ≤ y0) (h01 : y0 ≤ y1) (h1 : y1 ≤ x (i+1)) (hs1 : s ≤ S i) (hs2 : S (i+1) ≤ s)
    (hs0 : 0 ≤ s) (hsp : s ≤ p) :
    IsLR B (Tset p ts) (n+1) (insX i x y0 y1) (insS i S s) := by
  have hxm := h.xmono
  have hx0 := (h.xmem (i-1) (by omega)).1
  have hxB := (h.xmem (i+1) hin).2
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    unfold insX
    by_cases a1 : j < i
    · rw [if_pos a1]; exact h.xmem j (by omega)
    · rw [if_neg a1]
      by_cases a2 : j = i
      · rw [if_pos a2]; exact ⟨by linarith, by linarith⟩
      · rw [if_neg a2]
        by_cases a3 : j = i + 1
        · rw [if_pos a3]; exact ⟨by linarith, by linarith⟩
        · rw [if_neg a3]; exact h.xmem (j-1) (by omega)
  · intro a b hab hb
    have key : ∀ j, j < n + 1 → x (i-1) ≤ insX i x y0 y1 j ∨ j < i := by
      intro j hj
      unfold insX
      by_cases a1 : j < i
      · right; exact a1
      · left; rw [if_neg a1]
        by_cases a2 : j = i
        · rw [if_pos a2]; exact h0
        · rw [if_neg a2]
          by_cases a3 : j = i + 1
          · rw [if_pos a3]; linarith
          · rw [if_neg a3]; exact hxm (i-1) (j-1) (by omega) (by omega)
    unfold insX
    by_cases b1 : b < i
    · rw [if_pos b1, if_pos (by omega)]; exact hxm a b hab (by omega)
    · rw [if_neg b1]
      by_cases a1 : a < i
      · rw [if_pos a1]
        have := hxm a (i-1) (by omega) (by omega)
        by_cases b2 : b = i
        · rw [if_pos b2]; linarith
        · rw [if_neg b2]
          by_cases b3 : b = i + 1
          · rw [if_pos b3]; linarith
          · rw [if_neg b3]; exact hxm a (b-1) (by omega) (by omega)
      · rw [if_neg a1]
        by_cases b2 : b = i
        · have : a = i := by omega
          rw [if_pos this, if_pos b2]
        · rw [if_neg b2]
          by_cases b3 : b = i + 1
          · rw [if_pos b3]
            by_cases a2 : a = i
            · rw [if_pos a2]; exact h01
            · rw [if_neg a2, if_pos (by omega)]
          · rw [if_neg b3]
            by_cases a2 : a = i
            · rw [if_pos a2]
              exact le_trans h01 (le_trans h1 (hxm (i+1) (b-1) (by omega) (by omega)))
            · rw [if_neg a2]
              by_cases a3 : a = i + 1
              · rw [if_pos a3]; exact le_trans h1 (hxm (i+1) (b-1) (by omega) (by omega))
              · rw [if_neg a3]; exact hxm (a-1) (b-1) (by omega) (by omega)
  · unfold insS; rw [if_pos (by omega)]; exact h.S0
  · intro j hj1 hj
    unfold insS
    by_cases a1 : j ≤ i
    · rw [if_pos a1]; exact h.Smem j hj1 (by omega)
    · rw [if_neg a1]
      by_cases a2 : j = i + 1
      · rw [if_pos a2]; exact Or.inl ⟨hs0, hsp⟩
      · rw [if_neg a2]; exact h.Smem (j-1) (by omega) (by omega)
  · intro j hj1 hj
    unfold insS
    by_cases a1 : j + 1 ≤ i
    · rw [if_pos a1, if_pos (by omega)]; exact h.Santi j hj1 (by omega)
    · rw [if_neg a1]
      by_cases a2 : j + 1 = i + 1
      · rw [if_pos a2, if_pos (by omega)]
        have : j = i := by omega
        rw [this]; exact hs1
      · rw [if_neg a2]
        by_cases a3 : j = i + 1
        · rw [if_neg (by omega : ¬ j ≤ i), if_pos a3]
          have : j + 1 - 1 = i + 1 := by omega
          rw [this]; exact hs2
        · rw [if_neg (by omega : ¬ j ≤ i), if_neg a3]
          have : j + 1 - 1 = j - 1 + 1 := by omega
          rw [this]; exact h.Santi (j-1) (by omega) (by omega)

/-- The splitting step: an atom with level in the band and open window can be split, increasing
`F` at fixed `W`. -/
theorem split_step {B p ts γ η cs L : ℝ} {g gd : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt g (gd x) x)
    (hlip : ∀ x ∈ Set.Icc 0 B, ∀ y ∈ Set.Icc 0 B, |gd x - gd y| ≤ L * |x - y|)
    (hp : 0 < p) (hpts : p < ts) (hts : ts < 1) (hη : 0 < η) (hL : 0 ≤ L)
    {n i : ℕ} {x S : ℕ → ℝ} (h : IsLR B (Tset p ts) n x S) (hi1 : 1 ≤ i) (hin : i + 1 < n)
    (hx1 : x (i-1) < x i) (hx2 : x i < x (i+1)) (hS : S (i+1) < S i) (hSp : S i ≤ p) :
    ∃ x' S' : ℕ → ℝ, IsLR B (Tset p ts) (n+1) x' S' ∧ Wf (n+1) x' S' = Wf n x S ∧
      S' n = S (n-1) ∧ Ff g (chat γ η cs ts) n x S < Ff g (chat γ η cs ts) (n+1) x' S' := by
  set z := x i with hz
  set d := S i - S (i+1) with hd'
  set s := (S i + S (i+1)) / 2 with hs
  have hd0 : 0 < d := by rw [hd']; linarith
  have hS0 : 0 ≤ S (i+1) := (Tset_sub hp hpts hts (h.Smem (i+1) (by omega) hin)).1
  set α := min (min (z - x (i-1)) (x (i+1) - z)) (η * d / (2 * (L + 1))) with hα
  have hα0 : 0 < α := by
    rw [hα]
    apply lt_min (lt_min (by linarith) (by linarith))
    apply div_pos (mul_pos hη hd0); linarith
  have hα1 : α ≤ z - x (i-1) := le_trans (min_le_left _ _) (min_le_left _ _)
  have hα2 : α ≤ x (i+1) - z := le_trans (min_le_left _ _) (min_le_right _ _)
  have hα3 : α ≤ η * d / (2 * (L + 1)) := min_le_right _ _
  refine ⟨insX i x (z - α) (z + α), insS i S s,
    IsLR_ins hp hpts hts h hi1 hin (z - α) (z + α) s (by linarith) (by linarith) (by linarith)
      (by rw [hs]; linarith) (by rw [hs]; linarith) (by rw [hs]; linarith) (by rw [hs]; linarith),
    ?_, ?_, ?_⟩
  · unfold Wf
    rw [Lam_ins id id hi1 hin x S (z - α) (z + α) s]
    simp only [id]; rw [hs]; ring
  · unfold insS; rw [if_neg (by omega), if_neg (by omega)]
  · have hW : Wf (n+1) (insX i x (z - α) (z + α)) (insS i S s) = Wf n x S := by
      unfold Wf
      rw [Lam_ins id id hi1 hin x S (z - α) (z + α) s]
      simp only [id]; rw [hs]; ring
    have hx0 : insX i x (z - α) (z + α) 0 = x 0 := by unfold insX; rw [if_pos (by omega)]
    have hne : ∀ t, t ≤ p → chat γ η cs ts t = γ * t + η * t ^ 2 := by
      intro t ht; unfold chat; rw [if_neg (by intro e; linarith)]
    have hzI : z ∈ Set.Icc 0 B := h.xmem i (by omega)
    have hxlo := h.xmem (i-1) (by omega)
    have hxhi := h.xmem (i+1) hin
    have hm : z - α ∈ Set.Icc 0 B := ⟨by linarith [hxlo.1], by linarith [hzI.2]⟩
    have hpl : z + α ∈ Set.Icc 0 B := ⟨by linarith [hzI.1], by linarith [hxhi.2]⟩
    have t1 := taylor_ge hd hlip z (z - α) hzI hm
    have t2 := taylor_ge hd hlip z (z + α) hzI hpl
    unfold Ff
    rw [hW, hx0, Lam_ins id g hi1 hin x S (z - α) (z + α) s,
      Lam_ins (chat γ η cs ts) id hi1 hin x S (z - α) (z + α) s,
      hne _ hSp, hne _ (by rw [hs]; linarith), hne _ (by linarith)]
    simp only [id]
    -- the change is (d/2)(g(z-α)+g(z+α)-2g z) + α η d²/2
    have hsq : (z - α - z) ^ 2 = α ^ 2 := by ring
    have hsq2 : (z + α - z) ^ 2 = α ^ 2 := by ring
    rw [hsq] at t1; rw [hsq2] at t2
    have hLα : L * α ≤ η * d / 2 := by
      have h1 : (L + 1) * α ≤ (L + 1) * (η * d / (2 * (L + 1))) :=
        mul_le_mul_of_nonneg_left hα3 (by linarith)
      have h2 : (L + 1) * (η * d / (2 * (L + 1))) = η * d / 2 := by field_simp
      have h3 : L * α ≤ (L + 1) * α := by nlinarith
      linarith
    have hX : g (z - α) + g (z + α) - 2 * g z ≥ -(L * α ^ 2) := by
      have e1 : gd z * (z - α - z) + gd z * (z + α - z) = 0 := by ring
      linarith
    have key : d / 2 * (g (z - α) + g (z + α) - 2 * g z) ≥ -(d / 2) * (L * α ^ 2) := by
      have := mul_le_mul_of_nonneg_left hX (by linarith : (0:ℝ) ≤ d / 2)
      linarith
    have key2 : -(d / 2) * (L * α ^ 2) + α * η * d ^ 2 / 2 > 0 := by
      have h1 : L * α ^ 2 ≤ α * (η * d / 2) := by
        have := mul_le_mul_of_nonneg_left hLα hα0.le
        calc L * α ^ 2 = α * (L * α) := by ring
          _ ≤ α * (η * d / 2) := this
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ d / 2)
      have h3 : 0 < α * η * d ^ 2 := by positivity
      have e : d / 2 * (α * (η * d / 2)) = α * η * d ^ 2 / 4 := by ring
      linarith
    have E : S i * (g (z - α) - g z) + s * (g (z + α) - g (z - α)) + S (i + 1) * (g z - g (z + α))
        - ((γ * S i + η * S i ^ 2) * (z - α - z) + (γ * s + η * s ^ 2) * (z + α - (z - α))
          + (γ * S (i + 1) + η * S (i + 1) ^ 2) * (z - (z + α)))
        = d / 2 * (g (z - α) + g (z + α) - 2 * g z) + α * η * d ^ 2 / 2 := by
      rw [hs, hd']; ring
    linarith [E, key, key2]

end WMain
