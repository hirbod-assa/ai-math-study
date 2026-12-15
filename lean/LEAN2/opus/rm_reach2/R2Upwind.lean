/-
# rm:prud:reach, first sentence: the mixture path and its upwind couplings
(Lemma `rmP:prud:upwind`)

Grid laws `a` (the layer law `A`) and `τ` (the law of `T`); the mixture with weight `η` on `a`
is `mix a τ η = η a + (1 - η) τ` (`η = 1 - s` in the proof text).  For a step
`η → η - Δ` with `0 ≤ Δ ≤ η α` (`α ≤` every mass of `a`) the upwind coupling moves mass
`Δ φ_j^+` from `g j` to `g (j+1)` and mass `Δ φ_j^-` from `g (j+1)` to `g j` and keeps the
rest; it is written as a finite joint pmf (`uw`, `upts` on the index set `UC K`).
Its two marginals are the two mixtures (`uw_fst`, `uw_snd`), `E[(V-c)_+ H] = Δ Q(c)`
(`uw_c`), and `upwind_step`: if `Q ≥ 0` and `E A ≤ E T` it is a ⊑-step.
-/
import R2Layer

namespace RMReach2

open MeasureTheory Finset RMPrudReach2

noncomputable section

def mix (a τ : ℕ → ℝ) (η : ℝ) (j : ℕ) : ℝ := η * a j + (1 - η) * τ j

def dn (a τ : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else max (-phi a τ (j - 1)) 0

def up (a τ : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else max (phi a τ (j - 1)) 0

/-- weights of the upwind coupling -/
def uw (a τ : ℕ → ℝ) (η Δ : ℝ) : ℕ ⊕ ℕ ⊕ ℕ → ℝ :=
  Sum.elim (fun j => mix a τ η j - Δ * (max (phi a τ j) 0 + dn a τ j))
    (Sum.elim (fun j => Δ * max (phi a τ j) 0) (fun j => Δ * max (-phi a τ j) 0))

/-- atoms of the upwind coupling -/
def upts (g : ℕ → ℝ) : ℕ ⊕ ℕ ⊕ ℕ → ℝ × ℝ :=
  Sum.elim (fun j => (g j, g j)) (Sum.elim (fun j => (g j, g (j + 1))) (fun j => (g (j + 1), g j)))

def UC (K : ℕ) : Finset (ℕ ⊕ ℕ ⊕ ℕ) := (range (K + 1)).disjSum ((range (K + 1)).disjSum (range (K + 1)))

theorem uw_sum (g a τ : ℕ → ℝ) (K : ℕ) (η Δ : ℝ) (F : ℝ × ℝ → ℝ) :
    ∑ i ∈ UC K, uw a τ η Δ i * F (upts g i) =
      ∑ j ∈ range (K + 1), ((mix a τ η j - Δ * (max (phi a τ j) 0 + dn a τ j)) * F (g j, g j) +
        Δ * max (phi a τ j) 0 * F (g j, g (j + 1)) +
        Δ * max (-phi a τ j) 0 * F (g (j + 1), g j)) := by
  unfold UC
  rw [sum_disjSum, sum_disjSum]
  simp only [uw, upts, Sum.elim_inl, Sum.elim_inr]
  rw [sum_add_distrib, sum_add_distrib, add_assoc]

theorem pos_sub_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem phi_last {a τ : ℕ → ℝ} {K : ℕ} (ha : ∑ k ∈ range (K + 1), a k = 1)
    (hτ : ∑ k ∈ range (K + 1), τ k = 1) : phi a τ K = 0 := by
  unfold phi cum; rw [ha, hτ]; ring

/-- index shift `Σ_j v_j f(g_{j+1}) = Σ_j v_{j-1} f(g_j)` when `v_K = 0` -/
theorem shift_sum (g v : ℕ → ℝ) (f : ℝ → ℝ) (K : ℕ) (hv : v K = 0) :
    ∑ j ∈ range (K + 1), v j * f (g (j + 1)) =
      ∑ j ∈ range (K + 1), (if j = 0 then 0 else v (j - 1)) * f (g j) := by
  rw [sum_range_succ, hv, zero_mul, add_zero, sum_range_succ']
  simp

theorem flux_identity (a τ : ℕ → ℝ) (j : ℕ) :
    -max (phi a τ j) 0 - dn a τ j + max (-phi a τ j) 0 + up a τ j = τ j - a j := by
  have h1 := pos_sub_neg (phi a τ j)
  cases j with
  | zero =>
    simp only [dn, up, ↓reduceIte]
    have : phi a τ 0 = a 0 - τ 0 := by simp [phi, cum]
    linarith
  | succ i =>
    simp only [dn, up, if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
    have h2 := pos_sub_neg (phi a τ i)
    have : phi a τ (i + 1) = phi a τ i + a (i + 1) - τ (i + 1) := by
      simp only [phi, cum]; rw [sum_range_succ a (i + 1), sum_range_succ τ (i + 1)]; ring
    linarith

section step

variable {g : ℕ → ℝ} {K : ℕ} {a τ : ℕ → ℝ} (hg : StrictMono g)
  (ha0 : ∀ k, 0 ≤ a k) (hτ0 : ∀ k, 0 ≤ τ k)
  (ha : ∑ k ∈ range (K + 1), a k = 1) (hτ : ∑ k ∈ range (K + 1), τ k = 1)
include ha hτ

theorem uw_fst (η Δ : ℝ) (f : ℝ → ℝ) :
    ∑ i ∈ UC K, uw a τ η Δ i * f (upts g i).1 = ∑ j ∈ range (K + 1), mix a τ η j * f (g j) := by
  rw [uw_sum g a τ K η Δ (fun p => f p.1)]
  simp only
  have hs := shift_sum g (fun j => max (-phi a τ j) 0) f K (by
    simp only [phi_last ha hτ, neg_zero, max_self])
  have e : ∀ j, (mix a τ η j - Δ * (max (phi a τ j) 0 + dn a τ j)) * f (g j) +
      Δ * max (phi a τ j) 0 * f (g j) = mix a τ η j * f (g j) - Δ * (dn a τ j * f (g j)) := by
    intro j; ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, hs]
  have : ∀ j ∈ range (K + 1), (if j = 0 then 0 else max (-phi a τ (j - 1)) 0) * f (g j) =
      dn a τ j * f (g j) := fun j _ => rfl
  rw [sum_congr rfl this]
  ring

theorem uw_snd (η Δ : ℝ) (f : ℝ → ℝ) :
    ∑ i ∈ UC K, uw a τ η Δ i * f (upts g i).2 =
      ∑ j ∈ range (K + 1), mix a τ (η - Δ) j * f (g j) := by
  rw [uw_sum g a τ K η Δ (fun p => f p.2)]
  simp only
  have hs := shift_sum g (fun j => max (phi a τ j) 0) f K (by
    simp only [phi_last ha hτ, max_self])
  have e : ∀ j, (mix a τ η j - Δ * (max (phi a τ j) 0 + dn a τ j)) * f (g j) +
      Δ * max (phi a τ j) 0 * f (g (j + 1)) + Δ * max (-phi a τ j) 0 * f (g j) =
      (mix a τ η j + Δ * (-max (phi a τ j) 0 - dn a τ j + max (-phi a τ j) 0)) * f (g j) +
        Δ * (max (phi a τ j) 0 * f (g (j + 1))) := by
    intro j; ring
  simp_rw [e, sum_add_distrib, ← mul_sum, hs]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hf := flux_identity a τ j
  have : (if j = 0 then 0 else max (phi a τ (j - 1)) 0) = up a τ j := rfl
  rw [this]
  unfold mix
  have : -max (phi a τ j) 0 - dn a τ j + max (-phi a τ j) 0 = τ j - a j - up a τ j := by linarith
  rw [this]; ring

theorem uw_c (η Δ c : ℝ) :
    ∑ i ∈ UC K, uw a τ η Δ i * (max ((upts g i).1 - c) 0 * ((upts g i).2 - (upts g i).1)) =
      Δ * Qf g a τ K c := by
  rw [uw_sum g a τ K η Δ (fun p => max (p.1 - c) 0 * (p.2 - p.1))]
  simp only
  rw [sum_range_succ, phi_last ha hτ]
  simp only [neg_zero, max_self, mul_zero, zero_mul, sub_self, add_zero, Qf, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

include hg ha0 hτ0

/-- **upwind step**: with `Q ≥ 0` the coupling realises a ⊑-step `μ_s → μ_{s'}`. -/
theorem upwind_step {α η Δ : ℝ} (hα : ∀ k ≤ K, α ≤ a k) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ η * α)
    (hmean : ∑ j ∈ range (K + 1), a j * g j ≤ ∑ j ∈ range (K + 1), τ j * g j)
    (hQ : ∀ c, 0 ≤ Qf g a τ K c) :
    SqStep (fmS (range (K + 1)) (mix a τ η) g) (fmS (range (K + 1)) (mix a τ (η - Δ)) g) := by
  have hmix0 : ∀ η', 0 ≤ η' → η' ≤ 1 → ∀ j, 0 ≤ mix a τ η' j := fun η' h0 h1 j => by
    unfold mix
    have := ha0 j; have := hτ0 j
    have : 0 ≤ 1 - η' := by linarith
    positivity
  have hαη : 0 ≤ η * α := hΔ0.trans hΔ
  -- the weights are non-negative
  have hw : ∀ i ∈ UC K, 0 ≤ uw a τ η Δ i := by
    intro i hi
    rcases i with j | j | j
    · have hj : j ≤ K := by
        simp only [UC, inl_mem_disjSum, mem_range] at hi; omega
      simp only [uw, Sum.elim_inl]
      -- `φ_j^+ + dn_j ≤ 1`
      have hpd : max (phi a τ j) 0 + dn a τ j ≤ 1 := by
        have hφj := abs_phi_le ha0 hτ0 ha hτ hj
        cases j with
        | zero =>
          simp only [dn, ↓reduceIte, add_zero]
          exact max_le (abs_le.mp hφj).2 zero_le_one
        | succ i =>
          simp only [dn, if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
          have hφi := abs_phi_le ha0 hτ0 ha hτ (j := i) (by omega)
          have hrec : phi a τ (i + 1) = phi a τ i + a (i + 1) - τ (i + 1) := by
            simp only [phi, cum]; rw [sum_range_succ a (i + 1), sum_range_succ τ (i + 1)]; ring
          have hai : a (i + 1) ≤ 1 := by
            rw [← ha]
            exact single_le_sum (fun k _ => ha0 k) (mem_range.mpr (by omega))
          have := hτ0 (i + 1)
          rcases le_total 0 (phi a τ (i + 1)) with h1 | h1 <;>
            rcases le_total 0 (phi a τ i) with h2 | h2
          · rw [max_eq_left h1, max_eq_right (by linarith : -phi a τ i ≤ 0)]
            linarith [(abs_le.mp hφj).2]
          · rw [max_eq_left h1, max_eq_left (by linarith : 0 ≤ -phi a τ i)]; linarith
          · rw [max_eq_right h1, max_eq_right (by linarith : -phi a τ i ≤ 0)]; linarith
          · rw [max_eq_right h1, max_eq_left (by linarith : 0 ≤ -phi a τ i)]
            linarith [(abs_le.mp hφi).1]
      have hm : η * α ≤ mix a τ η j := by
        unfold mix
        have := mul_le_mul_of_nonneg_left (hα j hj) hη0
        have := hτ0 j
        have : 0 ≤ (1 - η) * τ j := mul_nonneg (by linarith) (hτ0 j)
        linarith
      have : Δ * (max (phi a τ j) 0 + dn a τ j) ≤ Δ := by nlinarith
      linarith
    · simp only [uw, Sum.elim_inr, Sum.elim_inl]
      exact mul_nonneg hΔ0 (le_max_right _ _)
    · simp only [uw, Sum.elim_inr]
      exact mul_nonneg hΔ0 (le_max_right _ _)
  have hfst := uw_fst (g := g) ha hτ η Δ
  have hsnd := uw_snd (g := g) ha hτ η Δ
  have hmixsum : ∀ η', ∑ j ∈ range (K + 1), mix a τ η' j = 1 := fun η' => by
    simp only [mix, sum_add_distrib, ← mul_sum, ha, hτ]; ring
  refine sqStep_of_coupling (UC K) hw (upts g) ?_ ?_ ?_
    (fun j _ => hmix0 η hη0 hη1 j) (fun j _ => ?_) hfst hsnd
  · have := hfst (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hmixsum]
  · have e : ∑ i ∈ UC K, uw a τ η Δ i * ((upts g i).2 - (upts g i).1) =
        ∑ i ∈ UC K, uw a τ η Δ i * (upts g i).2 - ∑ i ∈ UC K, uw a τ η Δ i * (upts g i).1 := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    have h1 := hfst id
    have h2 := hsnd id
    simp only [id] at h1 h2
    rw [e, h1, h2]
    simp only [id, mix, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    nlinarith [mul_nonneg hΔ0 (sub_nonneg.mpr hmean)]
  · intro c
    rw [uw_c ha hτ η Δ c]
    exact mul_nonneg hΔ0 (hQ c)
  · -- the target mixture weight is non-negative
    have ha01 : a 0 ≤ 1 := by
      rw [← ha]; exact single_le_sum (fun k _ => ha0 k) (mem_range.mpr (by omega))
    have hα1 : α ≤ 1 := (hα 0 (Nat.zero_le K)).trans ha01
    have : Δ ≤ η := hΔ.trans (by nlinarith)
    exact hmix0 (η - Δ) (by linarith) (by linarith) j

end step

end

end RMReach2
