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

STATUS (dep:mid:concrete, DepMidTwo.lean): the gap listed above is now closed.
Proved here from the product law lawMeas.prod lawMeas (no hypotheses on the law):
  T2 s = (tailProd s).toReal, tailProd s = P(X1+X2 > s)  (product measure, tailProd_formula)
  decomposition by the cells of K1, K2: tailProd_decomp, T2_decomp (case split K1=0/K2=0 etc.)
  exact pieces: cellD_one_one_val1/2 (P(V1+V2>s)), Mix_eq_one, Mix_val (P(V+2X>s)), T2_eq_one_of_lt
  bound: ofReal_lawTail_le_Mix (P(V+2X>s) >= P(X>s/2)), T2_hR, T2_base
  chain: midpoint_concrete : lawTail t <= T2 (2*t) for t >= 1, via midpoint_chain.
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

/-! ### (1) The product law: one-copy law as a measure, and the two-copy tail

`Kmeas`, `lawMeas` are copied from `DepMidTail.lean` (same definitions).
`lawMeas` is the law of `X = 2^K (1+U)`; `lawMeas.prod lawMeas` is the law of `(X1, X2)`
for independent copies. The two-copy tail `T s = P(X1 + X2 > s)` is read off that product. -/

noncomputable def Kmeas : Measure ℕ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (pk k) • Measure.dirac k

noncomputable def lawMeas : Measure ℝ :=
  Measure.map (fun p : ℕ × ℝ => (2:ℝ)^p.1 * (1 + p.2))
    (Kmeas.prod (volume.restrict (Ioo (0:ℝ) 1)))

lemma measurable_affine : Measurable (fun p : ℕ × ℝ => (2:ℝ)^p.1 * (1 + p.2)) := by
  fun_prop

/-- one-copy integration formula: `E g(X) = sum_k P(K=k) * int_0^1 g(2^k(1+u)) du` -/
theorem lintegral_lawMeas (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ x, g x ∂lawMeas
      = ∑' k : ℕ, ENNReal.ofReal (pk k) * ∫⁻ u in Ioo (0:ℝ) 1, g ((2:ℝ)^k * (1 + u)) := by
  unfold lawMeas
  rw [lintegral_map hg measurable_affine]
  have hm : Measurable (fun p : ℕ × ℝ => g ((2:ℝ)^p.1 * (1 + p.2))) := hg.comp measurable_affine
  rw [lintegral_prod _ hm.aemeasurable]
  unfold Kmeas
  rw [lintegral_sum_measure]
  congr 1
  funext k
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- total mass of `lawMeas` is one -/
theorem lawMeas_univ : lawMeas univ = 1 := by
  calc lawMeas univ = ∫⁻ x, (1:ENNReal) ∂lawMeas := by simp
    _ = ∑' k : ℕ, ENNReal.ofReal (pk k) * 1 := by
        rw [lintegral_lawMeas (fun _ : ℝ => (1:ENNReal)) measurable_const]
        congr 1; funext k; congr 1
        simp [lintegral_const, Real.volume_Ioo]
    _ = ENNReal.ofReal (∑' k : ℕ, pk k) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => pk_nonneg k) summable_pk]; simp
    _ = 1 := by rw [tsum_pk]; simp

instance : IsProbabilityMeasure lawMeas := ⟨lawMeas_univ⟩

/-- the two-copy tail as an iterated integral over the uniform parts:
`cellD a b s = Leb^2 {(u,v) in (0,1)^2 : s < a(1+u) + b(1+v)}` -/
noncomputable def cellD (a b s : ℝ) : ENNReal :=
  ∫⁻ u in Ioo (0:ℝ) 1, ∫⁻ v in Ioo (0:ℝ) 1, (if s < a*(1+u) + b*(1+v) then 1 else 0)

/-- `P(X1 + X2 > s)` for independent copies, as a measure of the product law -/
noncomputable def tailProd (s : ℝ) : ENNReal :=
  (lawMeas.prod lawMeas) {p : ℝ × ℝ | s < p.1 + p.2}

/-- the two-copy tail `T(s) = P(X1 + X2 > s)` (real-valued) -/
noncomputable def T2 (s : ℝ) : ℝ := (tailProd s).toReal

/-- Product formula: the two-copy tail is a double sum over the two K-cells -/
theorem tailProd_formula (s : ℝ) :
    tailProd s = ∑' j : ℕ, ∑' k : ℕ,
      ENNReal.ofReal (pk j) * ENNReal.ofReal (pk k) * cellD ((2:ℝ)^j) ((2:ℝ)^k) s := by
  set F : ℝ × ℝ → ENNReal := fun z => if s < z.1 + z.2 then 1 else 0 with hFdef
  have hset : MeasurableSet {p : ℝ × ℝ | s < p.1 + p.2} :=
    measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  have hF : Measurable F := Measurable.ite hset measurable_const measurable_const
  have h1 : tailProd s = ∫⁻ z, F z ∂(lawMeas.prod lawMeas) := by
    unfold tailProd
    rw [← lintegral_indicator_one hset]
    congr 1
  have hin : ∀ x : ℝ, ∫⁻ y, F (x, y) ∂lawMeas
      = ∑' k : ℕ, ENNReal.ofReal (pk k) * ∫⁻ v in Ioo (0:ℝ) 1, F (x, (2:ℝ)^k * (1+v)) :=
    fun x => lintegral_lawMeas _ (hF.comp measurable_prodMk_left)
  have hM : ∀ j k : ℕ, Measurable (fun u : ℝ =>
      ∫⁻ v in Ioo (0:ℝ) 1, F ((2:ℝ)^j * (1+u), (2:ℝ)^k * (1+v))) := by
    intro j k
    have : Measurable (fun p : ℝ × ℝ => F ((2:ℝ)^j * (1+p.1), (2:ℝ)^k * (1+p.2))) :=
      hF.comp (by fun_prop)
    exact this.lintegral_prod_right'
  rw [h1, lintegral_prod _ hF.aemeasurable, lintegral_lawMeas _ hF.lintegral_prod_right']
  simp only [hin]
  congr 1; funext j
  rw [lintegral_tsum (f := fun k u => ENNReal.ofReal (pk k) *
      ∫⁻ v in Ioo (0:ℝ) 1, F ((2:ℝ)^j * (1+u), (2:ℝ)^k * (1+v)))
      (fun k => (measurable_const.mul (hM j k)).aemeasurable)]
  rw [← ENNReal.tsum_mul_left]
  congr 1; funext k
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  rfl


/-! ### (2) Splitting the two-copy tail by the cell indices (K1, K2) -/

/-- swap the two copies in a cell: `cellD a b s = cellD b a s` -/
theorem cellD_symm (a b s : ℝ) : cellD a b s = cellD b a s := by
  unfold cellD
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr (fun v => lintegral_congr (fun u => ?_))
    rw [if_congr (show s < a*(1+u) + b*(1+v) ↔ s < b*(1+v) + a*(1+u) from by
      constructor <;> intro h <;> linarith) rfl rfl]
  · exact (Measurable.ite (measurableSet_lt measurable_const
      ((measurable_const.mul (measurable_const.add measurable_fst)).add
        (measurable_const.mul (measurable_const.add measurable_snd)))) measurable_const
      measurable_const).aemeasurable

/-- scaling both cells by 2 halves the threshold -/
theorem cellD_scale (a b s : ℝ) : cellD (a*2) (b*2) s = cellD a b (s/2) := by
  unfold cellD
  refine lintegral_congr (fun u => lintegral_congr (fun v => ?_))
  rw [if_congr (show s < a*2*(1+u) + b*2*(1+v) ↔ s/2 < a*(1+u) + b*(1+v) from by
    have e : a*2*(1+u) + b*2*(1+v) = 2*(a*(1+u) + b*(1+v)) := by ring
    rw [e]; constructor <;> intro h <;> linarith) rfl rfl]

/-- the cell-`0` mixed term: `Mix s = sum_k P(K=k) Leb^2{s < (1+u) + 2^{k+1}(1+v)}` -/
noncomputable def Mix (s : ℝ) : ENNReal :=
  ∑' k : ℕ, ENNReal.ofReal (pk k) * cellD 1 ((2:ℝ)^(k+1)) s

lemma ofReal_pk_zero : ENNReal.ofReal (pk 0) = ENNReal.ofReal (1/2) := by rw [pk_zero]

lemma pk_succ' (k : ℕ) : pk (k+1) = pk k * (1/2) := by unfold pk; ring

lemma ofReal_pk_succ (k : ℕ) :
    ENNReal.ofReal (pk (k+1)) = ENNReal.ofReal (pk k) * ENNReal.ofReal (1/2) := by
  rw [pk_succ', ENNReal.ofReal_mul (pk_nonneg k)]

lemma hh_half : ENNReal.ofReal (1/2) * ENNReal.ofReal (1/2) = ENNReal.ofReal (1/4) := by
  rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num

lemma hc_half : ENNReal.ofReal (1/2) = ENNReal.ofReal (1/4) + ENNReal.ofReal (1/4) := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- split of a double series over `ℕ × ℕ` at the first index `0` in each coordinate -/
theorem tsum_split2 (f : ℕ → ℕ → ENNReal) :
    ∑' j, ∑' k, f j k
      = f 0 0 + ∑' k, f 0 (k+1) + (∑' j, f (j+1) 0 + ∑' j, ∑' k, f (j+1) (k+1)) := by
  have h1 : ∀ g : ℕ → ENNReal, ∑' n, g n = g 0 + ∑' n, g (n+1) :=
    fun g => by
      have hs : Summable (fun n => g (n+1)) := ENNReal.summable
      exact tsum_eq_zero_add' hs
  have h2 : ∑' j, ∑' k, f (j+1) k = ∑' j, f (j+1) 0 + ∑' j, ∑' k, f (j+1) (k+1) := by
    rw [← ENNReal.tsum_add]; congr 1; funext j; exact h1 (fun k => f (j+1) k)
  rw [h1 (fun j => ∑' k, f j k), h1 (fun k => f 0 k), h2]

/-- Decomposition of the two-copy tail by the cells of the two copies:
`P(X1+X2 > s) = (1/4) P(V1+V2 > s) + (1/2) Mix(s) + (1/4) P(X1+X2 > s/2)`. -/
theorem tailProd_decomp (s : ℝ) :
    tailProd s = ENNReal.ofReal (1/4) * cellD 1 1 s + ENNReal.ofReal (1/2) * Mix s
      + ENNReal.ofReal (1/4) * tailProd (s/2) := by
  rw [tailProd_formula, tsum_split2]
  have e1 : ENNReal.ofReal (pk 0) * ENNReal.ofReal (pk 0) * cellD ((2:ℝ)^0) ((2:ℝ)^0) s
      = ENNReal.ofReal (1/4) * cellD 1 1 s := by
    rw [pow_zero, ofReal_pk_zero, hh_half]
  have e2 : ∑' k : ℕ, ENNReal.ofReal (pk 0) * ENNReal.ofReal (pk (k+1))
      * cellD ((2:ℝ)^0) ((2:ℝ)^(k+1)) s = ENNReal.ofReal (1/4) * Mix s := by
    unfold Mix
    rw [← ENNReal.tsum_mul_left]
    congr 1; funext k
    rw [ofReal_pk_zero, ofReal_pk_succ, pow_zero, ← hh_half]
    ring
  have e3 : ∑' j : ℕ, ENNReal.ofReal (pk (j+1)) * ENNReal.ofReal (pk 0)
      * cellD ((2:ℝ)^(j+1)) ((2:ℝ)^0) s = ENNReal.ofReal (1/4) * Mix s := by
    unfold Mix
    rw [← ENNReal.tsum_mul_left]
    congr 1; funext j
    rw [ofReal_pk_succ, ofReal_pk_zero, pow_zero, cellD_symm ((2:ℝ)^(j+1)) 1 s, ← hh_half]
    ring
  have e4 : ∑' j : ℕ, ∑' k : ℕ, ENNReal.ofReal (pk (j+1)) * ENNReal.ofReal (pk (k+1))
      * cellD ((2:ℝ)^(j+1)) ((2:ℝ)^(k+1)) s = ENNReal.ofReal (1/4) * tailProd (s/2) := by
    rw [tailProd_formula, ← ENNReal.tsum_mul_left]
    congr 1; funext j
    rw [← ENNReal.tsum_mul_left]
    congr 1; funext k
    rw [pow_succ, pow_succ, cellD_scale, ofReal_pk_succ, ofReal_pk_succ, ← hh_half]
    ring
  rw [e1, e2, e3, e4, hc_half]
  ring

open intervalIntegral

lemma ofReal_eq_max (x : ℝ) : ENNReal.ofReal x = ENNReal.ofReal (max x 0) := by
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (by positivity)]

lemma inner_eq (x : ℝ) :
    ∫⁻ v in Ioo (0:ℝ) 1, (if x < v then (1:ENNReal) else 0) = ENNReal.ofReal (1 - max x 0) := by
  have h1 : (fun v : ℝ => if x < v then (1:ENNReal) else 0) = (Ioi x).indicator 1 := by
    funext v; simp [Set.indicator_apply]
  rw [h1, lintegral_indicator_one measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi]
  have hs : Ioi x ∩ Ioo (0:ℝ) 1 = Ioo (max x 0) 1 := by
    ext v
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨max_lt h1 h2, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨lt_of_le_of_lt (le_max_left _ _) h1, lt_of_le_of_lt (le_max_right _ _) h1, h2⟩
  rw [hs, Real.volume_Ioo]

lemma lintegral_ofReal_Ioo01 {h : ℝ → ℝ} (hc : Continuous h) (hnn : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ h u) :
    ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (h u) = ENNReal.ofReal (∫ u in (0:ℝ)..1, h u) := by
  have hint : IntegrableOn h (Ioo (0:ℝ) 1) :=
    IntegrableOn.mono_set (hc.integrableOn_Icc (μ := volume)) Ioo_subset_Icc_self
  have hnn' : ∀ᵐ u ∂(volume.restrict (Ioo (0:ℝ) 1)), 0 ≤ h u :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall (fun u hu => hnn u (Ioo_subset_Icc_self hu)))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn']
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

lemma integral_lin (κ c : ℝ) (hκ : 0 < κ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hκ1 : κ ≤ 1) :
    ∫ u in (0:ℝ)..1, (1 - max (κ*(c-u)) 0) = 1 - κ*c^2/2 := by
  have hcont : Continuous (fun u : ℝ => 1 - max (κ*(c-u)) 0) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 c) (hcont.intervalIntegrable (μ := volume) c 1)
  rw [← hsplit]
  have e1 : ∫ u in (0:ℝ)..c, (1 - max (κ*(c-u)) 0) = ∫ u in (0:ℝ)..c, ((1 - κ*c) + κ*u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hc0] at hu
    obtain ⟨h1, h2⟩ := hu
    have hnn : 0 ≤ κ*(c-u) := mul_nonneg hκ.le (by linarith)
    simp only
    rw [max_eq_left hnn]; ring
  have e2 : ∫ u in c..1, (1 - max (κ*(c-u)) 0) = ∫ u in c..1, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hc1] at hu
    obtain ⟨h1, h2⟩ := hu
    have hnp : κ*(c-u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.le (by linarith)
    simp only
    rw [max_eq_right hnp]; ring
  have hadd : ∫ u in (0:ℝ)..c, ((1 - κ*c) + κ*u)
      = (∫ u in (0:ℝ)..c, (1 - κ*c)) + ∫ u in (0:ℝ)..c, κ*u :=
    intervalIntegral.integral_add (f := fun _ => 1 - κ*c) (g := fun u => κ*u) intervalIntegrable_const
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
  have hk : ∫ u in (0:ℝ)..c, κ*u = κ * (c^2/2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  rw [e1, e2, hadd, hk]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma integral_lin2 (c : ℝ) (h1 : 1 ≤ c) (h2 : c ≤ 2) :
    ∫ u in (0:ℝ)..1, max (1 - max (c-u) 0) 0 = (2-c)^2/2 := by
  have hcont : Continuous (fun u : ℝ => max (1 - max (c-u) 0) 0) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (c-1)) (hcont.intervalIntegrable (μ := volume) (c-1) 1)
  rw [← hsplit]
  have e1 : ∫ u in (0:ℝ)..(c-1), max (1 - max (c-u) 0) 0 = ∫ u in (0:ℝ)..(c-1), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    obtain ⟨hu1, hu2⟩ := hu
    have hm : max (c-u) 0 = c-u := max_eq_left (by linarith)
    simp only
    rw [hm]
    exact max_eq_right (by linarith)
  have e2 : ∫ u in (c-1)..1, max (1 - max (c-u) 0) 0 = ∫ u in (c-1)..1, (u - (c-1)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    obtain ⟨hu1, hu2⟩ := hu
    have hm : max (c-u) 0 = c-u := max_eq_left (by linarith)
    simp only
    rw [hm, max_eq_left (show (0:ℝ) ≤ 1 - (c-u) by linarith)]
    ring
  have hsub : ∫ u in (c-1)..1, (u - (c-1)) = (∫ u in (c-1)..1, u) - ∫ u in (c-1)..1, (c-1) :=
    intervalIntegral.integral_sub (f := fun u => u) (g := fun _ => c-1)
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const
  rw [e1, e2, hsub]
  simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id, intervalIntegral.integral_zero,
    zero_add]
  ring

lemma outer_le (κ c : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (1 - max (κ*(c-u)) 0)
      = ENNReal.ofReal (1 - κ*c^2/2) := by
  have hcont : Continuous (fun u : ℝ => 1 - max (κ*(c-u)) 0) := by fun_prop
  have hnn : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ 1 - max (κ*(c-u)) 0 := by
    intro u hu
    have hkc : κ*c ≤ 1 := by nlinarith
    have h1 : κ*(c-u) ≤ 1 := by nlinarith [mul_nonneg hκ.le hu.1]
    have h2 : max (κ*(c-u)) 0 ≤ 1 := max_le h1 zero_le_one
    linarith
  refine (lintegral_ofReal_Ioo01 hcont hnn).trans ?_
  rw [integral_lin κ c hκ hc0 hc1 hκ1]

lemma outer_ge (c : ℝ) (h1 : 1 ≤ c) (h2 : c ≤ 2) :
    ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (1 - max (c-u) 0) = ENNReal.ofReal ((2-c)^2/2) := by
  have hpt : ∀ u : ℝ, ENNReal.ofReal (1 - max (c-u) 0)
      = ENNReal.ofReal (max (1 - max (c-u) 0) 0) := fun u => ofReal_eq_max _
  have hcont : Continuous (fun u : ℝ => max (1 - max (c-u) 0) 0) := by fun_prop
  refine (lintegral_congr hpt).trans ?_
  refine (lintegral_ofReal_Ioo01 hcont (fun u _ => le_max_right _ _)).trans ?_
  rw [integral_lin2 c h1 h2]

/-! ### (2) Cell areas: exact values of the two-copy pieces -/

open intervalIntegral

lemma cellD_eq_one_of_forall (a b s : ℝ)
    (h : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, s < a*(1+u) + b*(1+v)) : cellD a b s = 1 := by
  unfold cellD
  have hin : ∀ u ∈ Ioo (0:ℝ) 1, ∫⁻ v in Ioo (0:ℝ) 1,
      (if s < a*(1+u) + b*(1+v) then (1:ENNReal) else 0) = 1 := by
    intro u hu
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1:ENNReal))
      (fun v hv => if_pos (h u hu v hv))]
    simp [Real.volume_Ioo]
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1:ENNReal)) (fun u hu => hin u hu)]
  simp [Real.volume_Ioo]

lemma cellD_eq_one_ge (b s B : ℝ) (hB : 0 ≤ B) (hb : B ≤ b) (hs : s ≤ 1 + B) :
    cellD 1 b s = 1 :=
  cellD_eq_one_of_forall 1 b s (fun u hu v hv => by
    have h1 : B*1 ≤ B*(1+v) := mul_le_mul_of_nonneg_left (by linarith [hv.1]) hB
    have h2 : B*(1+v) ≤ b*(1+v) := mul_le_mul_of_nonneg_right hb (by linarith [hv.1])
    linarith [hu.1, hv.1])

lemma cellD_eq_one_lt (a b s : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : s < 2) :
    cellD a b s = 1 :=
  cellD_eq_one_of_forall a b s (fun u hu v hv => by
    have h1 : 1*(1+u) ≤ a*(1+u) := mul_le_mul_of_nonneg_right ha (by linarith [hu.1])
    have h2 : 1*(1+v) ≤ b*(1+v) := mul_le_mul_of_nonneg_right hb (by linarith [hv.1])
    linarith [hu.1, hv.1])

lemma cellD_le_one (a b s : ℝ) : cellD a b s ≤ 1 := by
  unfold cellD
  calc ∫⁻ u in Ioo (0:ℝ) 1, ∫⁻ v in Ioo (0:ℝ) 1, (if s < a*(1+u) + b*(1+v) then (1:ENNReal) else 0)
      ≤ ∫⁻ u in Ioo (0:ℝ) 1, ∫⁻ v in Ioo (0:ℝ) 1, (1:ENNReal) :=
        lintegral_mono (fun u => lintegral_mono (fun v => by split_ifs <;> simp))
    _ = 1 := by simp [Real.volume_Ioo]

lemma cellD_one_one_eq (s : ℝ) :
    cellD 1 1 s = ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (1 - max (1*((s-2)-u)) 0) := by
  unfold cellD
  refine lintegral_congr (fun u => ?_)
  rw [lintegral_congr (fun v => if_congr (show s < 1*(1+u) + 1*(1+v) ↔ 1*((s-2)-u) < v from by
    constructor <;> intro h <;> linarith) rfl rfl)]
  exact inner_eq _

lemma cellD_one_two_eq (s : ℝ) :
    cellD 1 2 s = ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (1 - max ((1/2)*((s-3)-u)) 0) := by
  unfold cellD
  refine lintegral_congr (fun u => ?_)
  rw [lintegral_congr (fun v => if_congr (show s < 1*(1+u) + 2*(1+v) ↔ (1/2)*((s-3)-u) < v from by
    constructor <;> intro h <;> linarith) rfl rfl)]
  exact inner_eq _

/-- `Leb^2 {s < X1' + X2'} = 1 - (s-2)^2/2` on `[2,3]` (triangle near the corner) -/
lemma cellD_one_one_val1 (s : ℝ) (h1 : 2 ≤ s) (h2 : s ≤ 3) :
    cellD 1 1 s = ENNReal.ofReal (1 - (s-2)^2/2) := by
  rw [cellD_one_one_eq, outer_le 1 (s-2) one_pos le_rfl (by linarith) (by linarith)]
  congr 1; ring

/-- `Leb^2 {s < X1' + X2'} = (4-s)^2/2` on `[3,4]` -/
lemma cellD_one_one_val2 (s : ℝ) (h1 : 3 ≤ s) (h2 : s ≤ 4) :
    cellD 1 1 s = ENNReal.ofReal ((4-s)^2/2) := by
  rw [cellD_one_one_eq]
  simp only [one_mul]
  rw [outer_ge (s-2) (by linarith) (by linarith)]
  congr 1; ring

/-- the cell `(1, 2)` on `[3,4]`: `1 - (s-3)^2/4` -/
lemma cellD_one_two_val (s : ℝ) (h1 : 3 ≤ s) (h2 : s ≤ 4) :
    cellD 1 2 s = ENNReal.ofReal (1 - (s-3)^2/4) := by
  rw [cellD_one_two_eq, outer_le (1/2) (s-3) (by norm_num) (by norm_num) (by linarith) (by linarith)]
  congr 1; ring

lemma sum_pk_ofReal : ∑' k : ℕ, ENNReal.ofReal (pk k) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pk_nonneg k) summable_pk, tsum_pk,
    ENNReal.ofReal_one]

lemma Mix_le_one (s : ℝ) : Mix s ≤ 1 := by
  unfold Mix
  calc ∑' k : ℕ, ENNReal.ofReal (pk k) * cellD 1 ((2:ℝ)^(k+1)) s
      ≤ ∑' k : ℕ, ENNReal.ofReal (pk k) * 1 :=
        ENNReal.tsum_le_tsum (fun k => by gcongr; exact cellD_le_one _ _ _)
    _ = 1 := by simp only [mul_one]; exact sum_pk_ofReal

lemma Mix_ne_top (s : ℝ) : Mix s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Mix_le_one s)

lemma two_le_pow_succ (k : ℕ) : (2:ℝ) ≤ 2^(k+1) := by
  calc (2:ℝ) = 2^1 := by norm_num
    _ ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma four_le_pow_succ_succ (k : ℕ) : (4:ℝ) ≤ 2^(k+1+1) := by
  calc (4:ℝ) = 2^2 := by norm_num
    _ ≤ 2^(k+1+1) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- `P(V+2X > s) = 1` on `s <= 3` -/
lemma Mix_eq_one (s : ℝ) (hs : s ≤ 3) : Mix s = 1 := by
  unfold Mix
  have h : ∀ k : ℕ, cellD 1 ((2:ℝ)^(k+1)) s = 1 := fun k =>
    cellD_eq_one_ge _ s 2 (by norm_num) (two_le_pow_succ k) (by linarith)
  simp only [h, mul_one]
  exact sum_pk_ofReal

/-- `P(V+2X > s) = 1 - (s-3)^2/8` on `[3,4]` -/
lemma Mix_val (s : ℝ) (h1 : 3 ≤ s) (h2 : s ≤ 4) :
    Mix s = ENNReal.ofReal (1 - (s-3)^2/8) := by
  have hnn : 0 ≤ 1 - (s-3)^2/4 := by nlinarith
  have hk : ∀ k : ℕ, cellD 1 ((2:ℝ)^(k+1+1)) s = 1 := fun k =>
    cellD_eq_one_ge _ s 4 (by norm_num) (four_le_pow_succ_succ k) (by linarith)
  have htail : ∑' k : ℕ, ENNReal.ofReal (pk (k+1)) = ENNReal.ofReal (1/2) := by
    simp only [ofReal_pk_succ]
    rw [ENNReal.tsum_mul_right, sum_pk_ofReal, one_mul]
  unfold Mix
  rw [tsum_eq_zero_add' ENNReal.summable]
  have h0 : cellD 1 ((2:ℝ)^(0+1)) s = ENNReal.ofReal (1 - (s-3)^2/4) := by
    norm_num
    exact cellD_one_two_val s h1 h2
  simp only [hk, mul_one]
  rw [h0, htail, ofReal_pk_zero]
  rw [← ENNReal.ofReal_mul (show (0:ℝ) ≤ 1/2 by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hnn) (by norm_num)]
  congr 1; ring

/-! ### (3) The two-copy tail: values, decomposition, and the chain -/

lemma tailProd_eq_one_of_lt (t : ℝ) (ht : t < 2) : tailProd t = 1 := by
  rw [tailProd_formula]
  have h : ∀ j k : ℕ, cellD ((2:ℝ)^j) ((2:ℝ)^k) t = 1 := fun j k =>
    cellD_eq_one_lt _ _ t (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) ht
  simp only [h, mul_one]
  calc ∑' j : ℕ, ∑' k : ℕ, ENNReal.ofReal (pk j) * ENNReal.ofReal (pk k)
      = ∑' j : ℕ, ENNReal.ofReal (pk j) * ∑' k : ℕ, ENNReal.ofReal (pk k) := by
        congr 1; funext j; rw [ENNReal.tsum_mul_left]
    _ = 1 := by
        rw [sum_pk_ofReal]; simp only [mul_one]; exact sum_pk_ofReal

/-- `T(t) = P(X1 + X2 > t) = 1` for `t in [1,2)` (indeed for all `t < 2`) -/
lemma T2_eq_one_of_lt (t : ℝ) (ht : t < 2) : T2 t = 1 := by
  unfold T2; rw [tailProd_eq_one_of_lt t ht]; simp

/-- real decomposition: `T(s) = (1/4) P(V1+V2 > s) + (1/2) P(V+2X > s) + T(s/2)/4` -/
lemma T2_decomp (s : ℝ) :
    T2 s = (1/4) * (cellD 1 1 s).toReal + (1/2) * (Mix s).toReal + (1/4) * T2 (s/2) := by
  have hD : cellD 1 1 s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (cellD_le_one _ _ _)
  have hM : Mix s ≠ ⊤ := Mix_ne_top s
  have hP : tailProd (s/2) ≠ ⊤ := by unfold tailProd; exact measure_ne_top _ _
  have h1 : ENNReal.ofReal (1/4) * cellD 1 1 s ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
  have h2 : ENNReal.ofReal (1/2) * Mix s ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  have h3 : ENNReal.ofReal (1/4) * tailProd (s/2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP
  unfold T2
  rw [tailProd_decomp s, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) h3,
    ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1/4 by norm_num),
    ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1/2 by norm_num)]

lemma vol_uSet_ne_top (k : ℕ) (x : ℝ) :
    (volume : Measure ℝ) {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)} ≠ ⊤ := by
  refine ne_top_of_le_ne_top (?_ : (volume : Measure ℝ) (Ioo (0:ℝ) 1) ≠ ⊤)
    (measure_mono (fun u hu => hu.1))
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top

lemma vol_uSet_eq (k : ℕ) (x : ℝ) :
    (volume : Measure ℝ) {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)}
      = ENNReal.ofReal (uTail k x) := by
  unfold uTail
  rw [ENNReal.ofReal_toReal (vol_uSet_ne_top k x)]

lemma lawTail_nonneg' (x : ℝ) : 0 ≤ lawTail x :=
  tsum_nonneg (fun k => mul_nonneg (pk_nonneg k) (uTail_nonneg k x))

lemma ofReal_uTail_eq (k : ℕ) (x : ℝ) :
    ENNReal.ofReal (uTail k x)
      = ∫⁻ v in Ioo (0:ℝ) 1, (if x < (2:ℝ)^k * (1+v) then (1:ENNReal) else 0) := by
  rw [← vol_uSet_eq k x]
  have h1 : (fun v : ℝ => if x < (2:ℝ)^k * (1+v) then (1:ENNReal) else 0)
      = {v : ℝ | x < (2:ℝ)^k * (1+v)}.indicator 1 := by
    funext v; simp [Set.indicator_apply]
  have hm : MeasurableSet {v : ℝ | x < (2:ℝ)^k * (1+v)} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [h1, lintegral_indicator_one hm, Measure.restrict_apply hm]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_setOf_eq]
  tauto

/-- the cell `(1, 2^{k+1})` dominates the one-copy cell `k` at `s/2`: `P(X > s/2 | K=k)` -/
lemma ofReal_uTail_le_cellD (k : ℕ) (s : ℝ) :
    ENNReal.ofReal (uTail k (s/2)) ≤ cellD 1 ((2:ℝ)^(k+1)) s := by
  unfold cellD
  have hc : ∀ u ∈ Ioo (0:ℝ) 1, ENNReal.ofReal (uTail k (s/2)) ≤ ∫⁻ v in Ioo (0:ℝ) 1,
      (if s < 1*(1+u) + (2:ℝ)^(k+1)*(1+v) then (1:ENNReal) else 0) := by
    intro u hu
    rw [ofReal_uTail_eq k (s/2)]
    refine setLIntegral_mono' measurableSet_Ioo (fun v hv => ?_)
    by_cases h : s/2 < (2:ℝ)^k*(1+v)
    · have e : (2:ℝ)^(k+1)*(1+v) = 2*((2:ℝ)^k*(1+v)) := by rw [pow_succ]; ring
      have hc' : s < 1*(1+u) + (2:ℝ)^(k+1)*(1+v) := by
        rw [e]; linarith [hu.1]
      rw [if_pos h, if_pos hc']
    · simp [h]
  calc ENNReal.ofReal (uTail k (s/2))
      = ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (uTail k (s/2)) := by simp [Real.volume_Ioo]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hc

/-- `P(V + 2X > s) >= P(X > s/2)` as an `ENNReal` inequality -/
lemma ofReal_lawTail_le_Mix (s : ℝ) : ENNReal.ofReal (lawTail (s/2)) ≤ Mix s := by
  unfold Mix
  calc ENNReal.ofReal (lawTail (s/2))
      = ∑' k : ℕ, ENNReal.ofReal (pk k * uTail k (s/2)) := by
        unfold lawTail
        exact ENNReal.ofReal_tsum_of_nonneg
          (fun k => mul_nonneg (pk_nonneg k) (uTail_nonneg k _)) (uTail_summable _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (pk k) * cellD 1 ((2:ℝ)^(k+1)) s := by
        refine ENNReal.tsum_le_tsum (fun k => ?_)
        rw [ENNReal.ofReal_mul (pk_nonneg k)]
        gcongr
        exact ofReal_uTail_le_cellD k s

/-- the concrete first-coordinate term of the midpoint chain -/
noncomputable def RR (t : ℝ) : ℝ := (1/4) * (cellD 1 1 (2*t)).toReal + (1/2) * (Mix (2*t)).toReal

lemma T2_mid (t : ℝ) : T2 (2*t) = RR t + T2 t / 4 := by
  rw [T2_decomp (2*t), show 2*t/2 = t by ring]
  unfold RR; ring

lemma T2_hR (t : ℝ) (ht : 1 ≤ t) : lawTail (2*t) / 2 ≤ RR (2*t) := by
  have h1 : ENNReal.ofReal (lawTail (2*t)) ≤ Mix (2*(2*t)) := by
    have := ofReal_lawTail_le_Mix (2*(2*t))
    rwa [show 2*(2*t)/2 = 2*t by ring] at this
  have h2 : lawTail (2*t) ≤ (Mix (2*(2*t))).toReal := by
    have := ENNReal.toReal_mono (Mix_ne_top _) h1
    rwa [ENNReal.toReal_ofReal (lawTail_nonneg' _)] at this
  unfold RR
  have h3 : 0 ≤ (1/4:ℝ) * (cellD 1 1 (2*(2*t))).toReal :=
    mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  linarith

lemma T2_base (s : ℝ) (h1 : 1 ≤ s) (h2 : s < 2) : 0 ≤ T2 (2*s) - lawTail s := by
  have hT : T2 (2*s) = (1/4) * (cellD 1 1 (2*s)).toReal + (1/2) * (Mix (2*s)).toReal + 1/4 := by
    rw [T2_mid s, T2_eq_one_of_lt s h2]; unfold RR; ring
  rw [lawTail_Ico h1 h2]
  rcases le_total s (3/2) with hs | hs
  · have hA : (cellD 1 1 (2*s)).toReal = 1 - (2*s-2)^2/2 := by
      rw [cellD_one_one_val1 (2*s) (by linarith) (by linarith)]
      rw [ENNReal.toReal_ofReal]
      nlinarith
    have hB : (Mix (2*s)).toReal = 1 := by
      rw [Mix_eq_one (2*s) (by linarith), ENNReal.toReal_one]
    exact base_left h1 hs hT hA hB
  · have hA : (cellD 1 1 (2*s)).toReal = (4-2*s)^2/2 := by
      rw [cellD_one_one_val2 (2*s) (by linarith) (by linarith)]
      rw [ENNReal.toReal_ofReal (by positivity)]
    have hB : (Mix (2*s)).toReal = 1 - (2*s-3)^2/8 := by
      rw [Mix_val (2*s) (by linarith) (by linarith)]
      rw [ENNReal.toReal_ofReal]
      nlinarith
    exact base_right hs h2 hT hA hB

/-- **Concrete midpoint dominance.** For every `t >= 1`, `P(X > t) <= P(X1 + X2 > 2t)`,
with `T = T2` the two-copy tail computed from the product law; no decomposition assumed. -/
theorem midpoint_concrete : ∀ t : ℝ, 1 ≤ t → lawTail t ≤ T2 (2*t) :=
  midpoint_chain (T := T2) (R := RR) (fun t _ => T2_mid t) (fun t ht => T2_hR t ht)
    (fun s hs1 hs2 => T2_base s hs1 hs2)

end DepMidMid

#print axioms DepMidMid.cellD_one_one_val1
#print axioms DepMidMid.Mix_val
#print axioms DepMidMid.T2_decomp
#print axioms DepMidMid.T2_base
#print axioms DepMidMid.midpoint_concrete
#print axioms DepMidMid.tailProd_formula
#print axioms DepMidMid.lintegral_lawMeas
#print axioms DepMidMid.lawMeas_univ
#print axioms DepMidMid.T2_eq_one_of_lt
#print axioms DepMidMid.T2_hR
#print axioms DepMidMid.Mix_eq_one
#print axioms DepMidMid.cellD_one_one_val2
#print axioms DepMidMid.cellD_one_two_val
