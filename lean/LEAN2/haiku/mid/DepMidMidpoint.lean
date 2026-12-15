/-
dep:mid:midpoint (haiku/mid, 11 Dec 2026): the midpoint step (2) of dep:mid:thm, partial.

Target: for X = 2^K (1+U), K geometric with P(K=k) = 2^{-(k+1)}, U uniform on (0,1),
and X1, X2 i.i.d. copies, P((X1+X2)/2 > t) >= P(X > t) for all real t.

Proved here (all real-variable, from the tsum definition of lawTail; no hypotheses on the law):
  (a) self-similarity  lawTail x = (1/2) uTail 0 x + (1/2) lawTail (x/2)      -- lawTail_selfsim
  (b) doubling of the one-copy tail  lawTail (2t) = lawTail t / 2 for t >= 1   -- lawTail_double
  (c) lawTail t = (3 - t)/2 on [1,2)                                          -- lawTail_Ico
  (d) abstract doubling step D(2t) >= D(t)/4, D(t) = T(2t) - G(t)              -- doubling_step
  (e) iteration: D >= 0 on [1,2) implies D >= 0 on [1, inf)                   -- dyadic_iter
  (f) chain: decomposition + R-bound + base on [1,2) give the dominance         -- midpoint_chain
  (g) base case on [1,2) from the explicit two-copy values (two algebra lemmas) -- base_left, base_right

NOT proved here (the gap): the two-copy tail T(s) = P(X1+X2 > s) is not defined from the
product law in this file. Missing: (i) the decomposition T(2t) = R(t) + T(t)/4 with
R(t) = (1/4) P(V1+V2 > 2t) + (1/2) P(V + 2X' > 2t), V uniform on [1,2), X' ~ law of X;
(ii) the bound R(2t) >= G(2t)/2 for t >= 1; (iii) the values P(V1+V2 > 2t) and P(V+2X' > 2t)
on [1,2) that feed base_left / base_right, and T(t) = 1 for t in [1,2).
-/
import Mathlib

open Set MeasureTheory Filter Topology

namespace DepMidMid

/-! ### The mixture over K -/

/-- `P(K = k) = 2^{-(k+1)}` -/
noncomputable def pk (k : ℕ) : ℝ := (1/2 : ℝ)^(k+1)

lemma pk_nonneg (k : ℕ) : 0 ≤ pk k := by unfold pk; positivity

lemma pk_zero : pk 0 = 1/2 := by unfold pk; norm_num

lemma pk_succ (k : ℕ) : pk (k+1) = pk k / 2 := by
  unfold pk; rw [pow_succ]; ring

lemma summable_pk : Summable pk := by
  unfold pk
  have : (fun k : ℕ => (1/2 : ℝ)^(k+1)) = fun k => (1/2 : ℝ) * (1/2 : ℝ)^k := by
    funext k; rw [pow_succ]; ring
  rw [this]
  exact summable_geometric_two.mul_left _

lemma tsum_pk : ∑' k : ℕ, pk k = 1 := by
  unfold pk
  have : (fun k : ℕ => (1/2 : ℝ)^(k+1)) = fun k => (1/2 : ℝ) * (1/2 : ℝ)^k := by
    funext k; rw [pow_succ]; ring
  rw [this, tsum_mul_left, tsum_geometric_two]
  norm_num

/-- `P(X > x | K = k)`: Lebesgue measure of `u` in `(0,1)` with `x < 2^k (1+u)` -/
noncomputable def uTail (k : ℕ) (x : ℝ) : ℝ :=
  ((volume : Measure ℝ) {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)}).toReal

/-- `P(X > x) = sum_k P(K=k) P(X > x | K=k)` -/
noncomputable def lawTail (x : ℝ) : ℝ := ∑' k : ℕ, pk k * uTail k x

lemma uTail_nonneg (k : ℕ) (x : ℝ) : 0 ≤ uTail k x := ENNReal.toReal_nonneg

lemma uTail_le_one (k : ℕ) (x : ℝ) : uTail k x ≤ 1 := by
  unfold uTail
  have h : (volume : Measure ℝ) {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)}
      ≤ volume (Ioo (0:ℝ) 1) := measure_mono (fun u hu => hu.1)
  have h2 := ENNReal.toReal_mono (by simp) h
  simpa using h2

lemma uTail_summable (x : ℝ) : Summable (fun k : ℕ => pk k * uTail k x) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (pk_nonneg k) (uTail_nonneg k x))
    (fun k => mul_le_of_le_one_right (pk_nonneg k) (uTail_le_one k x)) summable_pk

/-- shifting the cell index by one halves the argument -/
lemma uTail_shift (k : ℕ) (x : ℝ) : uTail (k+1) x = uTail k (x/2) := by
  unfold uTail
  have hs : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^(k+1) * (1 + u)}
      = {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x/2 < (2:ℝ)^k * (1 + u)} := by
    ext u
    simp only [mem_setOf_eq]
    rw [pow_succ]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  rw [hs]

/-- for `x >= 2` the cell `k = 0` contributes nothing -/
lemma uTail_zero_of_le {x : ℝ} (hx : 2 ≤ x) : uTail 0 x = 0 := by
  unfold uTail
  have hs : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^0 * (1 + u)} = ∅ := by
    ext u
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hu1⟩, h⟩
    norm_num at h
    linarith
  rw [hs]
  simp

/-- for `1 <= t < 2` the cell `k = 0` gives `P(1+U > t) = 2 - t` -/
lemma uTail_zero_Ico {t : ℝ} (h1 : 1 ≤ t) (h2 : t < 2) : uTail 0 t = 2 - t := by
  unfold uTail
  have hs : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ t < (2:ℝ)^0 * (1 + u)} = Ioo (t-1) 1 := by
    ext u
    simp only [mem_setOf_eq, mem_Ioo, pow_zero, one_mul]
    constructor
    · rintro ⟨⟨_, h2'⟩, h3⟩; exact ⟨by linarith, h2'⟩
    · rintro ⟨h3, h4⟩; exact ⟨⟨by linarith, h4⟩, by linarith⟩
  rw [hs, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- for `x < 1` every cell is full, so `P(X > x) = 1` -/
lemma uTail_eq_one_of_lt_one {k : ℕ} {x : ℝ} (hx : x < 1) : uTail k x = 1 := by
  unfold uTail
  have hs : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)} = Ioo (0:ℝ) 1 := by
    ext u
    simp only [mem_setOf_eq]
    constructor
    · exact fun h => h.1
    · intro hu
      refine ⟨hu, ?_⟩
      have h2k : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      have : (0:ℝ) ≤ 2^k * u := mul_nonneg (by positivity) hu.1.le
      nlinarith
  rw [hs, Real.volume_Ioo]
  norm_num

/-- `P(X > x) = 1` for `x < 1` -/
lemma lawTail_eq_one_of_lt_one {x : ℝ} (hx : x < 1) : lawTail x = 1 := by
  unfold lawTail
  have : ∀ k : ℕ, pk k * uTail k x = pk k := fun k => by
    rw [uTail_eq_one_of_lt_one hx, mul_one]
  simp only [this]
  exact tsum_pk

/-! ### (a) self-similarity and doubling of the one-copy tail -/

/-- `P(X > x) = (1/2) P(1+U > x) + (1/2) P(X > x/2)`: the first draw of K is 0 or the rest -/
theorem lawTail_selfsim (x : ℝ) :
    lawTail x = (1/2) * uTail 0 x + (1/2) * lawTail (x/2) := by
  unfold lawTail
  rw [Summable.tsum_eq_zero_add (uTail_summable x)]
  have key : ∀ k : ℕ, pk (k+1) * uTail (k+1) x = (1/2) * (pk k * uTail k (x/2)) := by
    intro k
    rw [pk_succ, uTail_shift]
    ring
  simp only [key]
  rw [tsum_mul_left, pk_zero]

/-- (b) `P(X > 2t) = P(X > t) / 2` for `t >= 1` -/
theorem lawTail_double {t : ℝ} (ht : 1 ≤ t) : lawTail (2*t) = lawTail t / 2 := by
  have h := lawTail_selfsim (2*t)
  rw [show 2*t/2 = t by ring, uTail_zero_of_le (by linarith)] at h
  linarith

/-- (c) `P(X > t) = (3 - t)/2` on `[1, 2)` -/
theorem lawTail_Ico {t : ℝ} (h1 : 1 ≤ t) (h2 : t < 2) : lawTail t = (3 - t)/2 := by
  rw [lawTail_selfsim t, uTail_zero_Ico h1 h2, lawTail_eq_one_of_lt_one (x := t/2) (by linarith)]
  ring

/-! ### (d) abstract doubling step -/

/-- With `T` the two-copy tail `P(X1+X2 > .)`, `G` the one-copy tail and `R` the
cell-`0` contribution, the doubling inequality `D(2t) >= D(t)/4` for `D(t) = T(2t) - G(t)`. -/
theorem doubling_step {T G R : ℝ → ℝ}
    (hT : ∀ t, 1 ≤ t → T (2*t) = R t + T t / 4)
    (hR : ∀ t, 1 ≤ t → G (2*t) / 2 ≤ R (2*t))
    (hG : ∀ t, 1 ≤ t → G (2*t) = G t / 2)
    {t : ℝ} (ht : 1 ≤ t) :
    (T (2*t) - G t) / 4 ≤ T (2*(2*t)) - G (2*t) := by
  have h1 := hT (2*t) (by linarith)
  have h2 := hR t ht
  have h3 := hG t ht
  linarith

/-! ### (e) iteration over dyadic scales -/

/-- if `D(t)/4 <= D(2t)` for `t >= 1` and `D >= 0` on `[1,2)`, then `D >= 0` on `[1, 2^{n+1})` -/
theorem dyadic_iter {D : ℝ → ℝ} (hD : ∀ t, 1 ≤ t → D t / 4 ≤ D (2*t))
    (hbase : ∀ s, 1 ≤ s → s < 2 → 0 ≤ D s) :
    ∀ n : ℕ, ∀ t, 1 ≤ t → t < 2^(n+1) → 0 ≤ D t := by
  intro n
  induction n with
  | zero =>
    intro t h1 h2
    exact hbase t h1 (by norm_num at h2; linarith)
  | succ n ih =>
    intro t h1 h2
    by_cases h : t < 2^(n+1)
    · exact ih t h1 h
    · have hge : (2:ℝ)^(n+1) ≤ t := not_lt.mp h
      have h2le : (2:ℝ) ≤ 2^(n+1) := by
        calc (2:ℝ) = 2^1 := by norm_num
          _ ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hhalf : 1 ≤ t/2 := by linarith
      have hlt : t/2 < 2^(n+1) := by
        have e : (2:ℝ)^(n+1+1) = 2 * 2^(n+1) := by ring
        rw [e] at h2
        linarith
      have key := hD (t/2) hhalf
      rw [show 2*(t/2) = t by ring] at key
      have := ih (t/2) hhalf hlt
      linarith

/-! ### (f) chain -/

/-- Real-variable chain: the midpoint dominance `G t <= T (2t)` for all `t >= 1`, given the
decomposition `hT`, the cell-`0` bound `hR` and the base case on `[1,2)`. The one-copy
doubling is proved above (`lawTail_double`). -/
theorem midpoint_chain {T R : ℝ → ℝ}
    (hT : ∀ t, 1 ≤ t → T (2*t) = R t + T t / 4)
    (hR : ∀ t, 1 ≤ t → lawTail (2*t) / 2 ≤ R (2*t))
    (hbase : ∀ s, 1 ≤ s → s < 2 → 0 ≤ T (2*s) - lawTail s) :
    ∀ t, 1 ≤ t → lawTail t ≤ T (2*t) := by
  intro t ht
  have hD : ∀ s, 1 ≤ s → (T (2*s) - lawTail s) / 4 ≤ T (2*(2*s)) - lawTail (2*s) :=
    fun s hs => doubling_step (G := lawTail) hT hR (fun u hu => lawTail_double hu) hs
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
  have hn' : t < 2^(n+1) :=
    lt_of_lt_of_le hn (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  have := dyadic_iter (D := fun s => T (2*s) - lawTail s) hD hbase n t ht hn'
  linarith

/-! ### (g) base case on [1,2): the explicit two-copy values -/

/-- For `1 <= t <= 3/2`: with `A = P(V1+V2 > 2t) = 1 - (2t-2)^2/2`, `B = P(V+2X' > 2t) = 1`,
`T(2t) = A/4 + B/2 + 1/4` and `G t = (3-t)/2`, the base inequality holds. -/
theorem base_left {t A B Tv : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 3/2)
    (hTv : Tv = (1/4)*A + (1/2)*B + 1/4) (hA : A = 1 - (2*t-2)^2/2) (hB : B = 1) :
    0 ≤ Tv - (3 - t)/2 := by
  subst hTv hA hB
  nlinarith [mul_nonneg (show (0:ℝ) ≤ 2*t-2 by linarith) (show (0:ℝ) ≤ 1 - (2*t-2) by linarith),
    mul_nonneg (show (0:ℝ) ≤ 2*t-2 by linarith) (show (0:ℝ) ≤ 2*t-2 by linarith)]

/-- For `3/2 <= t < 2`: with `A = (4-2t)^2/2`, `B = 1 - (2t-3)^2/8`, the base inequality holds. -/
theorem base_right {t A B Tv : ℝ} (h1 : 3/2 ≤ t) (h2 : t < 2)
    (hTv : Tv = (1/4)*A + (1/2)*B + 1/4) (hA : A = (4-2*t)^2/2) (hB : B = 1 - (2*t-3)^2/8) :
    0 ≤ Tv - (3 - t)/2 := by
  subst hTv hA hB
  nlinarith [sq_nonneg (2*t-3), sq_nonneg (2*t-4)]

end DepMidMid

#print axioms DepMidMid.lawTail_selfsim
#print axioms DepMidMid.lawTail_double
#print axioms DepMidMid.lawTail_Ico
#print axioms DepMidMid.doubling_step
#print axioms DepMidMid.dyadic_iter
#print axioms DepMidMid.midpoint_chain
#print axioms DepMidMid.base_left
#print axioms DepMidMid.base_right
