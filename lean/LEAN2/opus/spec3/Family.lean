/-
# rm:spec:thm -- the explicit finite-dimensional family F_{θ,t} of the lower bound.

Data: strictly increasing levels `α_0 < … < α_k` in (0,1) (the document's
α_1 < … < α_{k+1}), `u* = (α_k+1)/2`, a bound `B > 0`.
Parameters `(θ, t) ∈ ℝ^{k+1} × ℝ`. `F_{θ,t}` has the piecewise linear quantile
function through the nodes
  (0,0), (α_0,θ_0), …, (α_k,θ_k), (u*,t), (1,B),
built in the hinge basis (`plQ`, file Plq).  The open parameter set is
`V = {0 < θ_0 < … < θ_k < t < B}`.
-/

import Mathlib
import Core
import Plq

open Set Finset

namespace RMC

structure FamData (k : ℕ) where
  α : Fin (k+1) → ℝ
  hα : StrictMono α
  hα0 : 0 < α ⟨0, Nat.succ_pos k⟩
  hα1 : α (Fin.last k) < 1
  B : ℝ
  hB : 0 < B

noncomputable def th {k : ℕ} (θ : Fin (k+1) → ℝ) (i : ℕ) : ℝ :=
  if h : i < k+1 then θ ⟨i, h⟩ else 0

namespace FamData
variable {k : ℕ} (D : FamData k)

noncomputable def α' (i : ℕ) : ℝ := if h : i < k+1 then D.α ⟨i, h⟩ else 0

noncomputable def ustar : ℝ := (D.α (Fin.last k) + 1) / 2

/-- Breakpoints: 0, α_0, …, α_k, u*, 1, 2, 3, … -/
noncomputable def xs (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j ≤ k+1 then D.α' (j-1) else if j = k+2 then D.ustar
  else (j:ℝ) - (k+2)

/-- Node values: 0, θ_0, …, θ_k, t, B, B, … -/
noncomputable def Y (p : (Fin (k+1) → ℝ) × ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j ≤ k+1 then th p.1 (j-1) else if j = k+2 then p.2 else D.B

lemma α'_of_lt {i : ℕ} (h : i < k+1) : D.α' i = D.α ⟨i, h⟩ := by
  unfold α'; rw [dif_pos h]

lemma xs_zero : D.xs 0 = 0 := by simp [xs]

lemma xs_mid {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ k+1) : D.xs j = D.α' (j-1) := by
  have h0 : ¬ j = 0 := by omega
  simp [xs, h0, h2]

lemma xs_node' {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ k+1) : D.xs j = D.α ⟨j-1, by omega⟩ := by
  rw [D.xs_mid h1 h2, D.α'_of_lt (by omega)]

lemma xs_node (i : Fin (k+1)) : D.xs (i.1+1) = D.α i := by
  rw [D.xs_node' (j := i.1+1) (by omega) (by omega)]
  rfl

lemma xs_us : D.xs (k+2) = D.ustar := by
  have a1 : ¬ (k+2 ≤ k+1) := by omega
  simp [xs, a1]

lemma xs_big {j : ℕ} (h : k+3 ≤ j) : D.xs j = (j:ℝ) - (k+2) := by
  have a0 : ¬ j = 0 := by omega
  have a1 : ¬ j ≤ k+1 := by omega
  have a2 : ¬ j = k+2 := by omega
  simp [xs, a0, a1, a2]

lemma xs_one : D.xs (k+3) = 1 := by
  rw [D.xs_big (le_refl (k+3))]; push_cast; ring

lemma xs_k1 : D.xs (k+1) = D.α (Fin.last k) :=
  D.xs_node ⟨k, Nat.lt_succ_self k⟩

lemma ustar_lt_one : D.ustar < 1 := by
  have := D.hα1
  unfold ustar; linarith

lemma α_lt_ustar : D.α (Fin.last k) < D.ustar := by
  have := D.hα1
  unfold ustar; linarith

lemma xs_lt_succ (j : ℕ) : D.xs j < D.xs (j+1) := by
  have hcases : j = 0 ∨ (1 ≤ j ∧ j ≤ k) ∨ j = k+1 ∨ j = k+2 ∨ k+3 ≤ j := by omega
  rcases hcases with h | ⟨h1, h2⟩ | h | h | h
  · subst h
    rw [D.xs_zero, D.xs_node' (j := 0+1) (by omega) (by omega)]
    exact D.hα0
  · rw [D.xs_node' (j := j) h1 (by omega), D.xs_node' (j := j+1) (by omega) (by omega)]
    apply D.hα
    show j - 1 < j + 1 - 1
    omega
  · subst h
    rw [D.xs_k1, show k + 1 + 1 = k + 2 from rfl, D.xs_us]
    exact D.α_lt_ustar
  · subst h
    rw [D.xs_us, show k + 2 + 1 = k + 3 from rfl, D.xs_one]
    exact D.ustar_lt_one
  · rw [D.xs_big h, D.xs_big (j := j+1) (by omega)]
    push_cast
    linarith

lemma xs_strictMono : StrictMono D.xs := strictMono_nat_of_lt_succ D.xs_lt_succ

lemma Y_cont (j : ℕ) : Continuous (fun p : (Fin (k+1) → ℝ) × ℝ => D.Y p j) := by
  by_cases h0 : j = 0
  · have : (fun p : (Fin (k+1) → ℝ) × ℝ => D.Y p j) = fun _ => 0 := by
      funext p; simp [Y, h0]
    rw [this]; exact continuous_const
  · by_cases h1 : j ≤ k+1
    · have hj : j - 1 < k + 1 := by omega
      have : (fun p : (Fin (k+1) → ℝ) × ℝ => D.Y p j) = fun p => p.1 ⟨j-1, hj⟩ := by
        funext p; simp [Y, h0, h1, th, hj]
      rw [this]; exact (continuous_apply _).comp continuous_fst
    · by_cases h2 : j = k+2
      · have : (fun p : (Fin (k+1) → ℝ) × ℝ => D.Y p j) = fun p => p.2 := by
          funext p; simp [Y, h0, h1, h2]
        rw [this]; exact continuous_snd
      · have : (fun p : (Fin (k+1) → ℝ) × ℝ => D.Y p j) = fun _ => D.B := by
          funext p; simp [Y, h0, h1, h2]
        rw [this]; exact continuous_const

lemma Y_cont' : Continuous (fun p : (Fin (k+1) → ℝ) × ℝ => D.Y p) :=
  continuous_pi (fun j => D.Y_cont j)

/-- The open parameter set `0 < θ_0 < … < θ_k < t < B`. -/
def V : Set ((Fin (k+1) → ℝ) × ℝ) := {p | ∀ j < k+3, D.Y p j < D.Y p (j+1)}

lemma V_open : IsOpen D.V := by
  have : D.V = ⋂ j ∈ Finset.range (k+3), {p | D.Y p j < D.Y p (j+1)} := by
    ext p; simp [V]
  rw [this]
  exact isOpen_biInter_finset (fun j _ => isOpen_lt (D.Y_cont j) (D.Y_cont (j+1)))

lemma sl_pos {p : (Fin (k+1) → ℝ) × ℝ} (hp : p ∈ D.V) {i : ℕ} (hi : i < k+3) :
    0 < sl D.xs (D.Y p) i :=
  div_pos (sub_pos.2 (hp i hi)) (sub_pos.2 (D.xs_strictMono (Nat.lt_succ_self i)))

lemma Y_zero (p : (Fin (k+1) → ℝ) × ℝ) : D.Y p 0 = 0 := by simp [Y]

lemma Y_last (p : (Fin (k+1) → ℝ) × ℝ) : D.Y p (k+3) = D.B := by
  have a0 : ¬ (k+3 = 0) := by omega
  have a1 : ¬ (k+3 ≤ k+1) := by omega
  have a2 : ¬ (k+3 = k+2) := by omega
  simp [Y, a0, a1, a2]

lemma Y_mid (p : (Fin (k+1) → ℝ) × ℝ) (i : Fin (k+1)) : D.Y p (i.1+1) = p.1 i := by
  have a0 : ¬ (i.1+1 = 0) := by omega
  have a1 : i.1 + 1 ≤ k+1 := by omega
  have hi : i.1 < k+1 := i.2
  simp [Y, a0, a1, th, hi]

lemma Y_t (p : (Fin (k+1) → ℝ) × ℝ) : D.Y p (k+2) = p.2 := by
  have a0 : ¬ (k+2 = 0) := by omega
  have a1 : ¬ (k+2 ≤ k+1) := by omega
  simp [Y, a0, a1]

/-- The quantile function of `F_{p}` (defined for every parameter). -/
noncomputable def famQ (p : (Fin (k+1) → ℝ) × ℝ) (u : ℝ) : ℝ := plQ D.xs (D.Y p) (k+3) u

lemma famQ_cont : Continuous (fun q : ((Fin (k+1) → ℝ) × ℝ) × ℝ => D.famQ q.1 q.2) :=
  (plQ_continuous D.xs (k+3)).comp ((D.Y_cont'.comp continuous_fst).prodMk continuous_snd)

lemma famQ_contOn (p : (Fin (k+1) → ℝ) × ℝ) : ContinuousOn (D.famQ p) (Icc 0 1) :=
  (D.famQ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn

lemma famQ_zero (p : (Fin (k+1) → ℝ) × ℝ) : D.famQ p 0 = 0 := by
  have := plQ_node D.xs (D.Y p) D.xs_strictMono (k+3) 0 (Nat.zero_le _)
  rw [D.xs_zero, D.Y_zero] at this
  exact this

lemma famQ_one (p : (Fin (k+1) → ℝ) × ℝ) : D.famQ p 1 = D.B := by
  have := plQ_node D.xs (D.Y p) D.xs_strictMono (k+3) (k+3) (le_refl _)
  rw [D.xs_one, D.Y_last] at this
  exact this

lemma famQ_strictMonoOn {p : (Fin (k+1) → ℝ) × ℝ} (hp : p ∈ D.V) :
    StrictMonoOn (D.famQ p) (Icc 0 1) := by
  have := plQ_strictMono D.xs (D.Y p) D.xs_strictMono (k+3) (fun i hi => D.sl_pos hp hi)
  rw [D.xs_zero, D.xs_one] at this
  exact this

noncomputable def idMs : Ms := ⟨fun u => u, continuousOn_id, fun _ _ _ _ h => h, le_refl 0⟩

open Classical in
/-- The law `F_p` as an element of `M_s` (a harmless default outside `V`). -/
noncomputable def fam (p : (Fin (k+1) → ℝ) × ℝ) : Ms :=
  if h : p ∈ D.V then
    ⟨D.famQ p, D.famQ_contOn p, D.famQ_strictMonoOn h, (D.famQ_zero p).ge⟩
  else idMs

lemma fam_Q {p : (Fin (k+1) → ℝ) × ℝ} (hp : p ∈ D.V) : (D.fam p).Q = D.famQ p := by
  unfold fam; rw [dif_pos hp]

/-- VaR coordinates: `F_{θ,t}` has `VaR_{α_i} = θ_i`. -/
lemma fam_var {p : (Fin (k+1) → ℝ) × ℝ} (hp : p ∈ D.V) (i : Fin (k+1)) :
    (D.fam p).Q (D.α i) = p.1 i := by
  rw [D.fam_Q hp]
  have := plQ_node D.xs (D.Y p) D.xs_strictMono (k+3) (i.1+1) (by omega)
  rw [D.xs_node i, D.Y_mid p i] at this
  exact this

lemma famQ_bounds {p : (Fin (k+1) → ℝ) × ℝ} (hp : p ∈ D.V) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ D.famQ p u ∧ D.famQ p u ≤ D.B := by
  have hm := (D.famQ_strictMonoOn hp).monotoneOn
  constructor
  · have := hm ⟨le_refl 0, zero_le_one⟩ hu hu.1
    rwa [D.famQ_zero] at this
  · have := hm hu ⟨zero_le_one, le_refl 1⟩ hu.2
    rwa [D.famQ_one] at this

/-! ### Dependence on `t` -/

lemma Y_congr_le (θ : Fin (k+1) → ℝ) (t t' : ℝ) {j : ℕ} (hj : j ≤ k+1) :
    D.Y (θ, t') j = D.Y (θ, t) j := by
  simp only [Y]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma famQ_sub (θ : Fin (k+1) → ℝ) (t t' u : ℝ) :
    D.famQ (θ, t') u - D.famQ (θ, t) u =
      (t' - t) * (ramp (D.xs (k+1)) (D.xs (k+2)) u / (D.xs (k+2) - D.xs (k+1))
        - ramp (D.xs (k+2)) (D.xs (k+3)) u / (D.xs (k+3) - D.xs (k+2))) := by
  have e1 : ∀ y : ℕ → ℝ, plQ D.xs y (k+3) u = plQ D.xs y (k+2) u +
      sl D.xs y (k+2) * ramp (D.xs (k+2)) (D.xs (k+3)) u := fun y => plQ_succ D.xs y (k+2) u
  have e2 : ∀ y : ℕ → ℝ, plQ D.xs y (k+2) u = plQ D.xs y (k+1) u +
      sl D.xs y (k+1) * ramp (D.xs (k+1)) (D.xs (k+2)) u := fun y => plQ_succ D.xs y (k+1) u
  have hc : plQ D.xs (D.Y (θ, t')) (k+1) u = plQ D.xs (D.Y (θ, t)) (k+1) u :=
    plQ_congr D.xs _ _ (k+1) (fun i hi => D.Y_congr_le θ t t' hi) u
  have s1 : ∀ t0 : ℝ, sl D.xs (D.Y (θ, t0)) (k+1) =
      (t0 - D.Y (θ, t0) (k+1)) / (D.xs (k+2) - D.xs (k+1)) := by
    intro t0
    show (D.Y (θ, t0) (k+2) - D.Y (θ, t0) (k+1)) / (D.xs (k+2) - D.xs (k+1)) = _
    rw [D.Y_t]
  have s2 : ∀ t0 : ℝ, sl D.xs (D.Y (θ, t0)) (k+2) =
      (D.B - t0) / (D.xs (k+3) - D.xs (k+2)) := by
    intro t0
    show (D.Y (θ, t0) (k+3) - D.Y (θ, t0) (k+2)) / (D.xs (k+3) - D.xs (k+2)) = _
    rw [D.Y_last, D.Y_t]
  have hy1 : D.Y (θ, t') (k+1) = D.Y (θ, t) (k+1) := D.Y_congr_le θ t t' (le_refl (k+1))
  unfold famQ
  rw [e1, e2, e1, e2, hc, s1 t', s1 t, s2 t', s2 t, hy1]
  ring

lemma ramp_nonneg' (a b u : ℝ) : 0 ≤ ramp a b u := le_max_left _ _

/-- The bracket in `famQ_sub` is `≥ 0` on `[0,1]` and `> 0` on `(α_k, 1)`. -/
lemma bracket_nonneg {u : ℝ} (hu1 : u ≤ 1) :
    0 ≤ ramp (D.xs (k+1)) (D.xs (k+2)) u / (D.xs (k+2) - D.xs (k+1))
        - ramp (D.xs (k+2)) (D.xs (k+3)) u / (D.xs (k+3) - D.xs (k+2)) := by
  have has : D.xs (k+1) < D.xs (k+2) := D.xs_lt_succ (k+1)
  have hs1 : D.xs (k+2) < D.xs (k+3) := D.xs_lt_succ (k+2)
  have h1 := D.xs_one
  have hne : D.xs (k+2) - D.xs (k+1) ≠ 0 := sub_ne_zero.2 has.ne'
  rcases le_total u (D.xs (k+2)) with hu | hu
  · rw [ramp_eq_zero_of_le (D.xs (k+2)) (D.xs (k+3)) u hu, zero_div, sub_zero]
    exact div_nonneg (ramp_nonneg' _ _ _) (by linarith)
  · rw [ramp_eq_sub_of_ge (D.xs (k+1)) (D.xs (k+2)) u has.le hu,
      ramp_eq_sub_of_mem (D.xs (k+2)) (D.xs (k+3)) u hu (by rw [h1]; exact hu1),
      div_self hne]
    have : (u - D.xs (k+2)) / (D.xs (k+3) - D.xs (k+2)) ≤ 1 :=
      (div_le_one (by linarith)).2 (by rw [h1]; linarith)
    linarith

lemma bracket_pos {u : ℝ} (hu0 : D.xs (k+1) < u) (hu1 : u < 1) :
    0 < ramp (D.xs (k+1)) (D.xs (k+2)) u / (D.xs (k+2) - D.xs (k+1))
        - ramp (D.xs (k+2)) (D.xs (k+3)) u / (D.xs (k+3) - D.xs (k+2)) := by
  have has : D.xs (k+1) < D.xs (k+2) := D.xs_lt_succ (k+1)
  have hs1 : D.xs (k+2) < D.xs (k+3) := D.xs_lt_succ (k+2)
  have h1 := D.xs_one
  have hne : D.xs (k+2) - D.xs (k+1) ≠ 0 := sub_ne_zero.2 has.ne'
  rcases le_total u (D.xs (k+2)) with hu | hu
  · rw [ramp_eq_zero_of_le (D.xs (k+2)) (D.xs (k+3)) u hu, zero_div, sub_zero,
      ramp_eq_sub_of_mem (D.xs (k+1)) (D.xs (k+2)) u hu0.le hu]
    exact div_pos (by linarith) (by linarith)
  · rw [ramp_eq_sub_of_ge (D.xs (k+1)) (D.xs (k+2)) u has.le hu,
      ramp_eq_sub_of_mem (D.xs (k+2)) (D.xs (k+3)) u hu (by rw [h1]; exact hu1.le),
      div_self hne]
    have : (u - D.xs (k+2)) / (D.xs (k+3) - D.xs (k+2)) < 1 :=
      (div_lt_one (by linarith)).2 (by rw [h1]; linarith)
    linarith

lemma famQ_t_nonneg (θ : Fin (k+1) → ℝ) {t t' : ℝ} (htt : t ≤ t') {u : ℝ}
    (hu : u ≤ 1) : D.famQ (θ, t) u ≤ D.famQ (θ, t') u := by
  have := D.famQ_sub θ t t' u
  have hb := D.bracket_nonneg hu
  nlinarith [mul_nonneg (sub_nonneg.2 htt) hb]

lemma famQ_t_pos (θ : Fin (k+1) → ℝ) {t t' : ℝ} (htt : t < t') {u : ℝ}
    (hu0 : D.α (Fin.last k) < u) (hu1 : u < 1) : D.famQ (θ, t) u < D.famQ (θ, t') u := by
  have := D.famQ_sub θ t t' u
  rw [← D.xs_k1] at hu0
  have hb := D.bracket_pos hu0 hu1
  nlinarith [mul_pos (sub_pos.2 htt) hb]

end FamData

end RMC

#print axioms RMC.FamData.fam_var
#print axioms RMC.FamData.famQ_t_pos
#print axioms RMC.FamData.V_open
