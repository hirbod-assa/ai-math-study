/-
# rm:prud:reach, first sentence: the layer step (Lemma `rmP:prud:layer`)

Grid `g 0 < ... < g K` (`K > 0`); `X` has atoms `SF` (masses `pF`) on the grid, strictly
inside `(g 0, g K)`.  `Λ` is the uniform law on the grid, of mean `mG`; for an atom `x`,
`nu x = (1 - λ_x) Λ + λ_x δ_{g*}` has mean `x` and charges every grid point.  The layer law is
`A = (1 - ε) law(X) + ε Σ_x pF x nu x` with grid masses `aL`.

The coupling (a finite joint pmf, the finite form of `X + 1_E W`) keeps `x` with probability
`1 - ε` and moves it to `g j` with probability `ε nu x j`; `E[H | X] = 0`.  Proved:
`layer_step` (the ⊑-step `F → A`), and the bounds `layer_pi_le` (`π_A - π_X ≤ ε L^2`),
`layer_pi_top` (`π_A(c) ≤ ε (g K - c)^2` above `max X`), `layer_cum` (`F_A ≥ 1 - ε` above
`max X`), `layer_mean` (`E A = E X`), `layer_sum_one`, `layer_nonneg`, `layer_min`
(`aL j ≥ α > 0`).
-/
import R2Fin
import R2Grid

namespace RMReach2

open MeasureTheory Finset RMPrudReach2

noncomputable section

/-- grid masses of a finitely supported law whose atoms `z i` lie on the grid -/
def onGrid {ι : Type*} (S : Finset ι) (p : ι → ℝ) (z : ι → ℝ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ S, p i * (if z i = g j then 1 else 0)

theorem regrid {ι : Type*} {g : ℕ → ℝ} (hg : StrictMono g) {K : ℕ} (S : Finset ι)
    (p : ι → ℝ) (z : ι → ℝ) (hz : ∀ i ∈ S, ∃ j ≤ K, g j = z i) (f : ℝ → ℝ) :
    ∑ j ∈ range (K + 1), onGrid S p z g j * f (g j) = ∑ i ∈ S, p i * f (z i) := by
  unfold onGrid
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨j0, hj0, hgj⟩ := hz i hi
  rw [sum_eq_single j0]
  · rw [if_pos hgj.symm, ← hgj]; ring
  · intro j _ hj
    rw [if_neg]
    · ring
    · intro h; exact hj (hg.injective (h.symm.trans hgj.symm))
  · intro h; exact absurd (mem_range.mpr (by omega)) h

theorem onGrid_nonneg {ι : Type*} {S : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ S, 0 ≤ p i)
    (z : ι → ℝ) (g : ℕ → ℝ) (j : ℕ) : 0 ≤ onGrid S p z g j :=
  sum_nonneg fun i hi => mul_nonneg (hp i hi) (by split_ifs <;> norm_num)

/-- the distribution function as a test-function sum -/
theorem cum_eq_test {g : ℕ → ℝ} (hg : StrictMono g) (a : ℕ → ℝ) {K j : ℕ} (hj : j ≤ K) :
    cum a j = ∑ k ∈ range (K + 1), a k * (if g k ≤ g j then 1 else 0) := by
  unfold cum
  simp_rw [hg.le_iff_le, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  congr 1
  ext k; simp only [mem_range, mem_filter]; omega

/-- mean of the uniform law on the grid -/
def mG (g : ℕ → ℝ) (K : ℕ) : ℝ := (∑ j ∈ range (K + 1), g j) / (K + 1)

def lam (g : ℕ → ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  if mG g K ≤ x then (x - mG g K) / (g K - mG g K) else (mG g K - x) / (mG g K - g 0)

def star (g : ℕ → ℝ) (K : ℕ) (x : ℝ) : ℕ := if mG g K ≤ x then K else 0

/-- `nu x = (1 - λ_x) Λ + λ_x δ_{g*}` -/
def nu (g : ℕ → ℝ) (K : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  (1 - lam g K x) / (K + 1) + if j = star g K x then lam g K x else 0

/-- grid masses of the layer law `A` -/
def aL (g : ℕ → ℝ) (K : ℕ) (SF : Finset ℝ) (pF : ℝ → ℝ) (ε : ℝ) (j : ℕ) : ℝ :=
  (1 - ε) * onGrid SF pF id g j + ε * ∑ x ∈ SF, pF x * nu g K x j

/-- the tangent bound for `f = ((· - c)_+)^2` (`f'` is 2-Lipschitz) -/
theorem sq_tangent2 (a b c : ℝ) :
    (max (b - c) 0) ^ 2 ≤ (max (a - c) 0) ^ 2 + 2 * max (a - c) 0 * (b - a) + (b - a) ^ 2 := by
  rcases le_total (a - c) 0 with h1 | h1 <;> rcases le_total (b - c) 0 with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2] <;> nlinarith

/-- the layer coupling against a test function on ℝ × ℝ -/
theorem layer_coupling_sum {g : ℕ → ℝ} {K : ℕ} {SF : Finset ℝ} {pF : ℝ → ℝ} {ε : ℝ}
    (F : ℝ × ℝ → ℝ) :
    ∑ i ∈ SF.disjSum (SF ×ˢ range (K + 1)),
      (Sum.elim (fun x => (1 - ε) * pF x) (fun xj : ℝ × ℕ => ε * pF xj.1 * nu g K xj.1 xj.2) i) *
        F (Sum.elim (fun x => (x, x)) (fun xj : ℝ × ℕ => (xj.1, g xj.2)) i) =
      (1 - ε) * ∑ x ∈ SF, pF x * F (x, x) +
        ε * ∑ x ∈ SF, pF x * ∑ j ∈ range (K + 1), nu g K x j * F (x, g j) := by
  rw [sum_disjSum, sum_product]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [mul_sum, mul_sum]
  congr 1
  · exact sum_congr rfl fun x _ => by ring
  · refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by ring

section layer

variable {g : ℕ → ℝ} {K : ℕ} (hg : StrictMono g) (hK : 0 < K)
include hg hK

theorem mG_bounds : g 0 < mG g K ∧ mG g K < g K := by
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  have hKm : K ∈ range (K + 1) := mem_range.mpr (by omega)
  have s1 : ∑ j ∈ range (K + 1), g 0 < ∑ j ∈ range (K + 1), g j :=
    sum_lt_sum (fun j _ => hg.monotone (Nat.zero_le j)) ⟨K, hKm, hg hK⟩
  have s2 : ∑ j ∈ range (K + 1), g j < ∑ j ∈ range (K + 1), g K :=
    sum_lt_sum (fun j hj => hg.monotone (Nat.lt_succ_iff.mp (mem_range.mp hj)))
      ⟨0, mem_range.mpr (by omega), hg hK⟩
  simp only [sum_const, card_range, nsmul_eq_mul] at s1 s2
  push_cast at s1 s2
  unfold mG
  constructor
  · rw [lt_div_iff₀ hK1]; linarith
  · rw [div_lt_iff₀ hK1]; linarith

theorem lam_bounds {x : ℝ} (hx0 : g 0 < x) (hxK : x < g K) :
    0 ≤ lam g K x ∧ lam g K x < 1 := by
  obtain ⟨m0, m1⟩ := mG_bounds hg hK
  unfold lam
  split_ifs with h
  · refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]; linarith
  · push_neg at h
    refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]; linarith

theorem star_le (x : ℝ) : star g K x ≤ K := by
  unfold star; split_ifs <;> omega

theorem nu_ge {x : ℝ} (hx0 : g 0 < x) (hxK : x < g K) (j : ℕ) :
    (1 - lam g K x) / (K + 1) ≤ nu g K x j := by
  have := (lam_bounds hg hK hx0 hxK).1
  unfold nu
  have : 0 ≤ (if j = star g K x then lam g K x else 0) := by split_ifs <;> linarith
  linarith

theorem nu_nonneg {x : ℝ} (hx0 : g 0 < x) (hxK : x < g K) (j : ℕ) : 0 ≤ nu g K x j := by
  have := (lam_bounds hg hK hx0 hxK).2
  exact (div_nonneg (by linarith) (by positivity)).trans (nu_ge hg hK hx0 hxK j)

/-- `nu x` against a test function -/
theorem nu_sum (x : ℝ) (f : ℝ → ℝ) :
    ∑ j ∈ range (K + 1), nu g K x j * f (g j) =
      (1 - lam g K x) / (K + 1) * ∑ j ∈ range (K + 1), f (g j) +
        lam g K x * f (g (star g K x)) := by
  unfold nu
  simp_rw [add_mul, sum_add_distrib, ← mul_sum, ite_mul, zero_mul]
  rw [sum_ite_eq' (range (K + 1)) (star g K x), if_pos (mem_range.mpr (by
    have := star_le hg hK x; omega))]

theorem nu_total (x : ℝ) : ∑ j ∈ range (K + 1), nu g K x j = 1 := by
  have := nu_sum hg hK x (fun _ => 1)
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at this
  rw [this]; push_cast
  field_simp; ring

theorem nu_mean {x : ℝ} (hx0 : g 0 < x) (hxK : x < g K) :
    ∑ j ∈ range (K + 1), nu g K x j * g j = x := by
  have := nu_sum hg hK x id
  simp only [id] at this
  rw [this]
  have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
  have hm : (∑ j ∈ range (K + 1), g j) = (K + 1) * mG g K := by
    unfold mG; field_simp
  rw [hm]
  obtain ⟨m0, m1⟩ := mG_bounds hg hK
  unfold lam star
  split_ifs with h
  · field_simp
    try ring_nf
    try field_simp
    try ring
  · push_neg at h
    field_simp
    try ring_nf
    try field_simp
    try ring

theorem nu_centered {x : ℝ} (hx0 : g 0 < x) (hxK : x < g K) :
    ∑ j ∈ range (K + 1), nu g K x j * (g j - x) = 0 := by
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, nu_total hg hK, nu_mean hg hK hx0 hxK]
  ring

variable {SF : Finset ℝ} {pF : ℝ → ℝ} {ε : ℝ}
  (hSFg : ∀ x ∈ SF, ∃ j ≤ K, g j = x) (hSFin : ∀ x ∈ SF, g 0 < x ∧ x < g K)
include hSFg hSFin

/-- the layer law against a test function (second marginal of the layer coupling) -/
theorem layer_sum (f : ℝ → ℝ) :
    ∑ j ∈ range (K + 1), aL g K SF pF ε j * f (g j) =
      (1 - ε) * ∑ x ∈ SF, pF x * f x +
        ε * ∑ x ∈ SF, pF x * ∑ j ∈ range (K + 1), nu g K x j * f (g j) := by
  unfold aL
  simp_rw [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  rw [regrid hg SF pF id hSFg f]
  congr 2
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring

variable (hF : ∀ x ∈ SF, 0 ≤ pF x) (hF1 : ∑ x ∈ SF, pF x = 1)
include hF hF1

theorem layer_sum_one : ∑ j ∈ range (K + 1), aL g K SF pF ε j = 1 := by
  have := layer_sum hg hK hSFg hSFin (pF := pF) (ε := ε) (fun _ => 1)
  simp only [mul_one] at this
  have e : ∑ x ∈ SF, pF x * ∑ j ∈ range (K + 1), nu g K x j = 1 := by
    rw [sum_congr rfl fun x _ => by rw [nu_total hg hK x, mul_one]]; exact hF1
  rw [this, hF1, e]
  ring

theorem layer_mean : ∑ j ∈ range (K + 1), aL g K SF pF ε j * g j = ∑ x ∈ SF, pF x * x := by
  have := layer_sum hg hK hSFg hSFin (pF := pF) (ε := ε) id
  simp only [id] at this
  have e : ∑ x ∈ SF, pF x * ∑ j ∈ range (K + 1), nu g K x j * g j = ∑ x ∈ SF, pF x * x :=
    sum_congr rfl fun x hx => by rw [nu_mean hg hK (hSFin x hx).1 (hSFin x hx).2]
  rw [this, e]
  ring

omit hF1 in
theorem layer_nonneg (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (j : ℕ) : 0 ≤ aL g K SF pF ε j := by
  unfold aL
  have h1 := onGrid_nonneg hF id g j
  have h2 : 0 ≤ ∑ x ∈ SF, pF x * nu g K x j :=
    sum_nonneg fun x hx => mul_nonneg (hF x hx) (nu_nonneg hg hK (hSFin x hx).1 (hSFin x hx).2 j)
  have : 0 ≤ 1 - ε := by linarith
  positivity

omit hF1 in
theorem layer_min (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (j : ℕ) :
    ε * (∑ x ∈ SF, pF x * (1 - lam g K x)) / (K + 1) ≤ aL g K SF pF ε j := by
  unfold aL
  have h1 := onGrid_nonneg hF id g j
  have h2 : (∑ x ∈ SF, pF x * (1 - lam g K x)) / (K + 1) ≤ ∑ x ∈ SF, pF x * nu g K x j := by
    rw [sum_div]
    refine sum_le_sum fun x hx => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (nu_ge hg hK (hSFin x hx).1 (hSFin x hx).2 j) (hF x hx)
  have : 0 ≤ 1 - ε := by linarith
  have h3 : 0 ≤ (1 - ε) * onGrid SF pF id g j := mul_nonneg this h1
  have h4 := mul_le_mul_of_nonneg_left h2 hε0
  rw [mul_div_assoc]
  linarith

/-- `π_A - π_X ≤ ε L^2` -/
theorem layer_pi_le (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (c : ℝ) :
    piG g (aL g K SF pF ε) K c ≤
      ∑ x ∈ SF, pF x * (max (x - c) 0) ^ 2 + ε * (g K - g 0) ^ 2 := by
  unfold piG
  rw [layer_sum hg hK hSFg hSFin (fun z => (max (z - c) 0) ^ 2)]
  have key : ∀ x ∈ SF, ∑ j ∈ range (K + 1), nu g K x j * (max (g j - c) 0) ^ 2 ≤
      (max (x - c) 0) ^ 2 + (g K - g 0) ^ 2 := by
    intro x hx
    obtain ⟨hx0, hxK⟩ := hSFin x hx
    calc ∑ j ∈ range (K + 1), nu g K x j * (max (g j - c) 0) ^ 2
        ≤ ∑ j ∈ range (K + 1), nu g K x j * ((max (x - c) 0) ^ 2 +
            2 * max (x - c) 0 * (g j - x) + (g K - g 0) ^ 2) := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (nu_nonneg hg hK hx0 hxK j)
          have hjK := Nat.lt_succ_iff.mp (mem_range.mp hj)
          have l1 := hg.monotone (Nat.zero_le j)
          have l2 := hg.monotone hjK
          have : (g j - x) ^ 2 ≤ (g K - g 0) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          linarith [sq_tangent2 x (g j) c]
      _ = (max (x - c) 0) ^ 2 + (g K - g 0) ^ 2 := by
          simp_rw [mul_add, sum_add_distrib, ← sum_mul]
          rw [nu_total hg hK]
          have : ∑ j ∈ range (K + 1), nu g K x j * (2 * max (x - c) 0 * (g j - x)) = 0 := by
            simp_rw [mul_left_comm (nu g K x _), ← mul_sum, nu_centered hg hK hx0 hxK, mul_zero]
          rw [this]; ring
  have h2 : ∑ x ∈ SF, pF x * ∑ j ∈ range (K + 1), nu g K x j * (max (g j - c) 0) ^ 2 ≤
      ∑ x ∈ SF, pF x * ((max (x - c) 0) ^ 2 + (g K - g 0) ^ 2) :=
    sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (key x hx) (hF x hx)
  have e : ∑ x ∈ SF, pF x * ((max (x - c) 0) ^ 2 + (g K - g 0) ^ 2) =
      ∑ x ∈ SF, pF x * (max (x - c) 0) ^ 2 + (g K - g 0) ^ 2 := by
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, hF1, one_mul]
  rw [e] at h2
  have := mul_le_mul_of_nonneg_left h2 hε0
  nlinarith

/-- `π_A(c) ≤ ε (g K - c)^2` for `max X ≤ c ≤ g K` -/
theorem layer_pi_top (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {c : ℝ} (hc : ∀ x ∈ SF, x ≤ c)
    (hcK : c ≤ g K) : piG g (aL g K SF pF ε) K c ≤ ε * (g K - c) ^ 2 := by
  unfold piG
  rw [layer_sum hg hK hSFg hSFin (fun z => (max (z - c) 0) ^ 2)]
  have e1 : ∑ x ∈ SF, pF x * (max (x - c) 0) ^ 2 = 0 :=
    sum_eq_zero fun x hx => by rw [max_eq_right (by linarith [hc x hx])]; ring
  have key : ∀ x ∈ SF, ∑ j ∈ range (K + 1), nu g K x j * (max (g j - c) 0) ^ 2 ≤
      (g K - c) ^ 2 := by
    intro x hx
    obtain ⟨hx0, hxK⟩ := hSFin x hx
    calc ∑ j ∈ range (K + 1), nu g K x j * (max (g j - c) 0) ^ 2
        ≤ ∑ j ∈ range (K + 1), nu g K x j * (g K - c) ^ 2 := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (nu_nonneg hg hK hx0 hxK j)
          have l2 := hg.monotone (Nat.lt_succ_iff.mp (mem_range.mp hj))
          exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by linarith)) 2
      _ = (g K - c) ^ 2 := by rw [← sum_mul, nu_total hg hK, one_mul]
  have h2 : ∑ x ∈ SF, pF x * ∑ j ∈ range (K + 1), nu g K x j * (max (g j - c) 0) ^ 2 ≤
      ∑ x ∈ SF, pF x * (g K - c) ^ 2 :=
    sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (key x hx) (hF x hx)
  rw [← sum_mul, hF1, one_mul] at h2
  rw [e1]
  nlinarith

/-- `F_A(g j) ≥ 1 - ε` when `g j ≥ max X` -/
theorem layer_cum (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {j : ℕ} (hj : j ≤ K)
    (hxj : ∀ x ∈ SF, x ≤ g j) : 1 - ε ≤ cum (aL g K SF pF ε) j := by
  rw [cum_eq_test hg _ hj, layer_sum hg hK hSFg hSFin (fun z => if z ≤ g j then 1 else 0)]
  have e1 : ∑ x ∈ SF, pF x * (if x ≤ g j then (1 : ℝ) else 0) = 1 := by
    rw [sum_congr rfl fun x hx => by rw [if_pos (hxj x hx), mul_one]]; exact hF1
  rw [e1]
  have : 0 ≤ ∑ x ∈ SF, pF x * ∑ k ∈ range (K + 1), nu g K x k * (if g k ≤ g j then 1 else 0) :=
    sum_nonneg fun x hx => mul_nonneg (hF x hx) (sum_nonneg fun k _ =>
      mul_nonneg (nu_nonneg hg hK (hSFin x hx).1 (hSFin x hx).2 k) (by split_ifs <;> norm_num))
  nlinarith

/-- **layer step**: `F → A` is a ⊑-step (finite coupling form, bridged to `SqStep`). -/
theorem layer_step (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    SqStep (fmS SF pF id) (fmS (range (K + 1)) (aL g K SF pF ε) g) := by
  have hcs := layer_coupling_sum (g := g) (K := K) (SF := SF) (pF := pF) (ε := ε)
  have hnu1 : ∀ x ∈ SF, ∑ j ∈ range (K + 1), nu g K x j = 1 := fun x _ => nu_total hg hK x
  refine sqStep_of_coupling (SF.disjSum (SF ×ˢ range (K + 1)))
    (w := Sum.elim (fun x => (1 - ε) * pF x) (fun xj : ℝ × ℕ => ε * pF xj.1 * nu g K xj.1 xj.2))
    ?_ (Sum.elim (fun x => (x, x)) (fun xj : ℝ × ℕ => (xj.1, g xj.2))) ?_ ?_ ?_ hF
    (fun j _ => layer_nonneg hg hK hSFg hSFin hF hε0 hε1 j) ?_ ?_
  · intro i hi
    rcases i with x | ⟨x, j⟩
    · have hx : x ∈ SF := by simpa using hi
      simp only [Sum.elim_inl]
      exact mul_nonneg (by linarith) (hF x hx)
    · have hx : x ∈ SF := by simp at hi; exact hi.1
      simp only [Sum.elim_inr]
      exact mul_nonneg (mul_nonneg hε0 (hF x hx))
        (nu_nonneg hg hK (hSFin x hx).1 (hSFin x hx).2 j)
  · have h := hcs (fun _ => 1)
    simp only [mul_one] at h
    have e : ∑ x ∈ SF, pF x * ∑ j ∈ range (K + 1), nu g K x j = 1 := by
      rw [sum_congr rfl fun x hx => by rw [hnu1 x hx, mul_one]]; exact hF1
    rw [h, hF1, e]; ring
  · have h := hcs (fun p => p.2 - p.1)
    have e : ∑ x ∈ SF, pF x * ∑ j ∈ range (K + 1), nu g K x j * (g j - x) = 0 :=
      sum_eq_zero fun x hx => by rw [nu_centered hg hK (hSFin x hx).1 (hSFin x hx).2, mul_zero]
    simp only at h
    rw [h, e]
    simp
  · intro c
    have h := hcs (fun p => max (p.1 - c) 0 * (p.2 - p.1))
    have e : ∑ x ∈ SF, pF x * ∑ j ∈ range (K + 1), nu g K x j * (max (x - c) 0 * (g j - x)) = 0 :=
      sum_eq_zero fun x hx => by
        simp_rw [mul_left_comm (nu g K x _), ← mul_sum, nu_centered hg hK (hSFin x hx).1
          (hSFin x hx).2, mul_zero]
    simp only at h
    rw [h, e]
    simp
  · intro f
    have h := hcs (fun p => f p.1)
    have e : ∑ x ∈ SF, pF x * ∑ j ∈ range (K + 1), nu g K x j * f x = ∑ x ∈ SF, pF x * f x :=
      sum_congr rfl fun x hx => by rw [← sum_mul, hnu1 x hx, one_mul]
    simp only at h
    rw [h, e]
    simp only [id]
    ring
  · intro f
    have h := hcs (fun p => f p.2)
    simp only at h
    rw [h, layer_sum hg hK hSFg hSFin f]

end layer

end

end RMReach2
