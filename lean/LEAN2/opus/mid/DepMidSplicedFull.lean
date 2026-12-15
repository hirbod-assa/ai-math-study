/-
dep:mid:thm, full claim, including the midpoint dominance for the SPLICED law
(opus/mid, 11 Dec 2026).

This single file contains, verbatim (only `import` and `#print axioms` lines removed):
  * haiku/mid/DepMidTwo.lean      (namespace DepMidMid: staircase midpoint, `midpoint_concrete`)
  * haiku/mid/DepMidSpliced.lean  (namespace DepMidProb: laws, tails, densities, splice,
                                   `splMeas`, the two probabilities at 48 for both laws)
and new material:
  * namespace DepMidGen   : (a) stochastic dominance of one copy passes to the sum of two
                            independent copies (`prod_tail_mono`, Fubini twice);
                            (b) the large-t estimate `big_t`: for a law with tail G,
                            G 1 = 1, G 2 = 1/2, G x = (9/8)/x for x >= 384, and u >= 768,
                            P(X1 + X2 > u) >= (9/8)/(u/2), via a step-function lower bound
                            of x |-> P(X2 > u - x) on (1,2], (2,u-2], (u-2,u], (u,inf).
  * namespace DepMidFinal : the bridge DepMidMid.lawMeas = DepMidProb.lawMeas (rfl), the
                            midpoint for the staircase law for all real t, the midpoint for
                            the spliced law for all real t (t <= 384: dominance + staircase;
                            t > 384: big_t), and `dep_mid_full` collecting the whole claim.
-/
import Mathlib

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


/-
dep:mid:thm, probability, tail-identity and splice parts (haiku/mid, 11 Dec 2026).

Statement (APPROACH/claims/dep.tex, dep:mid:thm). X = 2^K (1+U), U uniform on (0,1) independent
of K, P(K=k) = 2^{-(k+1)}, k >= 0.

Proved in this file (all from the mixture definition, no document formula assumed):
  (a) P(X > 48) = 3/128                                   -- lawTail_48 (from DepMidProb part)
  (b) P(X1/4 + 3 X2/4 > 48) = 8903/393216 < 3/128         -- weightedProb_eq, weightedProb_lt_lawTail
  (c) density: stairDensity non-increasing on [1,inf)      -- stairDensity_noninc
  (1) tail identity: lawMeas (Ioi x) = integral over (x,inf) of dens, for all real x, where
      lawMeas is the law of 2^K (1+U) on R and dens is the staircase density (0 below 1)
                                                          -- tail_identity, lawTail_eq_lintegral
  (3) splice at 384 with tail (9/8)/x: spliceDens non-increasing on [1,inf) (spliceDens_noninc),
      spliced tail is regularly varying of index -1 (spliceTail_regvar), and the staircase tail
      is dominated by the spliced tail for x >= 1 (lawTail_le_spliceTail, via x lawTail x <= 9/8)

NOT in this file: the midpoint condition (X1+X2)/2 dominating X in the stochastic order
(claim symbol \depst, i.e. P((X1+X2)/2 > t) >= P(X > t) for all t; this is an inequality, not
equality in law), and the failure of weighted superadditivity for the spliced law (the staircase
failure is in DepMidProb).

Definitions and conventions: see the comments on each definition below.
No placeholder proofs and no unverified assumptions.
-/

open Set MeasureTheory intervalIntegral Filter Topology

namespace DepMidProb

/-- `tauF t = (t_+)^2 / 2`, the document's `tau` over the reals -/
noncomputable def tauF (t : ℝ) : ℝ := (max t 0)^2 / 2

lemma hasDerivAt_tauF_pos {t : ℝ} (ht : 0 < t) : HasDerivAt tauF t t := by
  have hev : tauF =ᶠ[nhds t] fun s => s^2 / 2 := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    simp [tauF, max_eq_left hs.le]
  have h : HasDerivAt (fun s : ℝ => s^2/2) t t := by
    have := (hasDerivAt_pow 2 t).div_const 2
    convert this using 1
    norm_num
  exact h.congr_of_eventuallyEq hev

lemma hasDerivAt_tauF_neg {t : ℝ} (ht : t < 0) : HasDerivAt tauF 0 t := by
  have hev : tauF =ᶠ[nhds t] fun _ => (0:ℝ) := by
    filter_upwards [eventually_lt_nhds ht] with s hs
    simp [tauF, max_eq_right hs.le]
  exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hev

lemma tauF_slope_bound (x : ℝ) (hx : x ≠ 0) : |slope tauF 0 x| ≤ |x| / 2 := by
  rw [slope_def_field]
  have h0 : tauF 0 = 0 := by simp [tauF]
  simp only [h0, sub_zero]
  rcases lt_or_gt_of_ne hx with h | h
  · have : tauF x / x = 0 := by
      simp only [tauF, max_eq_right h.le]
      simp
    rw [this]; simp only [abs_zero]; positivity
  · have : tauF x / x = x / 2 := by
      simp only [tauF, max_eq_left h.le]
      field_simp
    rw [this, abs_of_pos h, abs_div, abs_of_pos h]
    norm_num

lemma hasDerivAt_tauF_zero : HasDerivAt tauF 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun x : ℝ => |x| / 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => |x| / 2) (𝓝 0) (𝓝 0) := by
      have h := (continuous_abs.div_const (2:ℝ)).tendsto (0:ℝ)
      rw [abs_zero, zero_div] at h
      exact h
    exact this.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.norm_eq_abs]
  exact tauF_slope_bound x hx

lemma hasDerivAt_tauF (t : ℝ) : HasDerivAt tauF (max t 0) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [max_eq_right h.le]; exact hasDerivAt_tauF_neg h
  · subst h; simpa using hasDerivAt_tauF_zero
  · rw [max_eq_left h.le]; exact hasDerivAt_tauF_pos h

/-- `∫_0^1 (c - w x)_+ dx = (tau c - tau (c - w)) / w` for `w > 0` -/
lemma integral_max_lin (c w : ℝ) (hw : 0 < w) :
    ∫ x in (0:ℝ)..1, max (c - w*x) 0 = (tauF c - tauF (c - w)) / w := by
  have hF : ∀ x ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun x => -(tauF (c - w*x)) / w) (max (c - w*x) 0) x := by
    intro x _
    have hlin : HasDerivAt (fun x : ℝ => c - w*x) (-w) x := by
      simpa using ((hasDerivAt_id x).const_mul w).const_sub c
    have hcomp := (hasDerivAt_tauF (c - w*x)).comp x hlin
    have := (hcomp.neg).div_const w
    have e : -(max (c - w*x) 0 * -w) / w = max (c - w*x) 0 := by
      field_simp
    rw [e] at this
    exact this
  have hcont : Continuous fun x : ℝ => max (c - w*x) 0 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
  show -(tauF (c - w*1)) / w - -(tauF (c - w*0)) / w = _
  simp only [mul_one, mul_zero, sub_zero]
  ring


lemma clamp_eq (t w : ℝ) (hw : 0 < w) :
    min 1 (max 0 (t / w)) = (max t 0 - max (t - w) 0) / w := by
  rcases le_total t 0 with h | h
  · have h1 : t / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hw.le
    rw [max_eq_left h1, max_eq_right h, max_eq_right (by linarith : t - w ≤ 0)]
    simp
  rcases le_total t w with h' | h'
  · have h1 : 0 ≤ t / w := div_nonneg h hw.le
    have h2 : t / w ≤ 1 := (div_le_one hw).mpr h'
    rw [max_eq_right h1, min_eq_right h2, max_eq_left h, max_eq_right (by linarith : t - w ≤ 0)]
    simp
  · have h1 : 0 ≤ t / w := div_nonneg h hw.le
    have h2 : 1 ≤ t / w := (le_div_iff₀ hw).mpr (by linarith)
    rw [max_eq_right h1, min_eq_left h2, max_eq_left h, max_eq_left (by linarith : 0 ≤ t - w)]
    field_simp
    ring

/-- The probability that `w1 U1 + w2 U2 > z` for independent uniforms on `(0,1)`,
as the Lebesgue measure of the set in the unit square. -/
lemma sumTail_formula (w1 w2 z : ℝ) (h1 : 0 < w1) (h2 : 0 < w2) :
    ((volume : Measure (ℝ × ℝ))
        {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧ z < w1 * p.1 + w2 * p.2}).toReal
      = 1 - (tauF z - tauF (z - w1) - tauF (z - w2) + tauF (z - w2 - w1)) / (w1 * w2) := by
  set S := {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧ z < w1 * p.1 + w2 * p.2} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioo.preimage measurable_snd).inter
        (measurableSet_lt measurable_const
          ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))))
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      (Ioo (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - min 1 (max 0 ((z - w1*x)/w2)))) x := by
    intro x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' S = Ioo (max 0 ((z - w1*x)/w2)) 1 := by
        ext y
        simp only [hS, mem_preimage, mem_setOf_eq, mem_Ioo, max_lt_iff]
        constructor
        · rintro ⟨_, ⟨hy0, hy1⟩, hzy⟩
          refine ⟨⟨hy0, ?_⟩, hy1⟩
          rw [div_lt_iff₀ h2]; linarith
        · rintro ⟨⟨hy0, hq⟩, hy1⟩
          refine ⟨hx, ⟨hy0, hy1⟩, ?_⟩
          have := (div_lt_iff₀ h2).mp hq
          linarith
      rw [hpre, Real.volume_Ioo]
      rcases le_total (max 0 ((z - w1*x)/w2)) 1 with h | h
      · rw [min_eq_right h]
      · rw [min_eq_left h, sub_self, ENNReal.ofReal_zero,
          ENNReal.ofReal_of_nonpos (show 1 - max 0 ((z - w1*x)/w2) ≤ 0 by linarith)]
    · rw [indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [hS, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hx', _⟩
        exact hx hx'
      rw [hpre, measure_empty]
  have hcont : Continuous fun x : ℝ => 1 - min 1 (max 0 ((z - w1*x)/w2)) := by
    fun_prop
  have hnn : ∀ x : ℝ, 0 ≤ 1 - min 1 (max 0 ((z - w1*x)/w2)) := fun x => by
    have := min_le_left 1 (max 0 ((z - w1*x)/w2))
    linarith
  have hvol : (volume : Measure (ℝ × ℝ)) S
      = ENNReal.ofReal (∫ x in Ioo (0:ℝ) 1, (1 - min 1 (max 0 ((z - w1*x)/w2)))) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
    simp only [hslice]
    rw [lintegral_indicator measurableSet_Ioo]
    have hint : IntegrableOn (fun x : ℝ => 1 - min 1 (max 0 ((z - w1*x)/w2))) (Ioo (0:ℝ) 1) :=
      (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  rw [hvol, ENNReal.toReal_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hpt : ∀ x : ℝ, 1 - min 1 (max 0 ((z - w1*x)/w2))
        = (1 - (1/w2) * max (z - w1*x) 0) + (1/w2) * max (z - w2 - w1*x) 0 := by
      intro x
      rw [clamp_eq (z - w1*x) w2 h2]
      field_simp
      ring
    rw [intervalIntegral.integral_congr (fun x _ => hpt x)]
    have hA : IntervalIntegrable (fun x : ℝ => max (z - w1*x) 0) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ => max (z - w1*x) 0).intervalIntegrable 0 1
    have hB : IntervalIntegrable (fun x : ℝ => max (z - w2 - w1*x) 0) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ => max (z - w2 - w1*x) 0).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (intervalIntegrable_const.sub (hA.const_mul _))
      (hB.const_mul _), intervalIntegral.integral_sub intervalIntegrable_const (hA.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_max_lin z w1 h1, integral_max_lin (z - w2) w1 h1]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_smul]
    field_simp
    ring
  · exact setIntegral_nonneg measurableSet_Ioo (fun x _ => hnn x)


/-! ### The mixture over K -/

/-- `P(K = k) = 2^{-(k+1)}` -/
noncomputable def pk (k : ℕ) : ℝ := (1/2 : ℝ)^(k+1)

lemma pk_nonneg (k : ℕ) : 0 ≤ pk k := by unfold pk; positivity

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

/-- `P(X1/4 + 3X2/4 > 48 | K1 = j, K2 = k)`: Lebesgue measure of the set of
`(U1,U2)` in `(0,1)^2` where `2^j(1+U1)/4 + 3*2^k(1+U2)/4 > 48`. -/
noncomputable def cellTail (j k : ℕ) : ℝ :=
  ((volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧
      48 < (2:ℝ)^j * (1 + p.1) / 4 + 3 * (2:ℝ)^k * (1 + p.2) / 4}).toReal

/-- the cell conditional CDF of the document, `P(X1/4+3X2/4 <= 48 | K1=j,K2=k)`,
written as the convolution formula of `sumTail_formula` -/
lemma cellTail_formula (j k : ℕ) :
    cellTail j k = 1 - (tauF (48 - 2^j/4 - 3*2^k/4) - tauF (48 - 2^j/4 - 3*2^k/4 - 2^j/4)
      - tauF (48 - 2^j/4 - 3*2^k/4 - 3*2^k/4)
      + tauF (48 - 2^j/4 - 3*2^k/4 - 3*2^k/4 - 2^j/4)) / ((2^j/4) * (3*2^k/4)) := by
  unfold cellTail
  have hw1 : (0:ℝ) < 2^j/4 := by positivity
  have hw2 : (0:ℝ) < 3*2^k/4 := by positivity
  have hset : {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧
      48 < (2:ℝ)^j * (1 + p.1) / 4 + 3 * (2:ℝ)^k * (1 + p.2) / 4}
      = {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧
          (48 - 2^j/4 - 3*2^k/4) < (2^j/4) * p.1 + (3*2^k/4) * p.2} := by
    ext p
    simp only [mem_setOf_eq]
    have e : (2:ℝ)^j * (1 + p.1) / 4 + 3 * (2:ℝ)^k * (1 + p.2) / 4
        = (2^j/4) * p.1 + (3*2^k/4) * p.2 + (2^j/4 + 3*2^k/4) := by ring
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, b, by linarith⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, b, by linarith⟩
  rw [hset, sumTail_formula _ _ _ hw1 hw2]

lemma cellTail_eq_one_of_left {j k : ℕ} (hj : 8 ≤ j) : cellTail j k = 1 := by
  unfold cellTail
  have hbig : (256:ℝ) ≤ (2:ℝ)^j := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
    norm_num at this; linarith
  have hset : {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧
      48 < (2:ℝ)^j * (1 + p.1) / 4 + 3 * (2:ℝ)^k * (1 + p.2) / 4}
      = Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := by
    ext p
    simp only [mem_setOf_eq, mem_prod]
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      refine ⟨a, b, ?_⟩
      have h1 : (2:ℝ)^j * 1 ≤ (2:ℝ)^j * (1 + p.1) :=
        mul_le_mul_of_nonneg_left (by linarith [a.1]) (by positivity)
      have h2 : 0 ≤ 3 * (2:ℝ)^k * (1 + p.2) / 4 :=
        div_nonneg (mul_nonneg (by positivity) (by linarith [b.1])) (by norm_num)
      linarith
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  norm_num

lemma cellTail_eq_one_of_right {j k : ℕ} (hk : 8 ≤ k) : cellTail j k = 1 := by
  unfold cellTail
  have hbig : (256:ℝ) ≤ (2:ℝ)^k := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    norm_num at this; linarith
  have hset : {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧
      48 < (2:ℝ)^j * (1 + p.1) / 4 + 3 * (2:ℝ)^k * (1 + p.2) / 4}
      = Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := by
    ext p
    simp only [mem_setOf_eq, mem_prod]
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      refine ⟨a, b, ?_⟩
      have h1 : 0 ≤ (2:ℝ)^j * (1 + p.1) / 4 :=
        div_nonneg (mul_nonneg (by positivity) (by linarith [a.1])) (by norm_num)
      have h2 : 3 * (2:ℝ)^k * 1 ≤ 3 * (2:ℝ)^k * (1 + p.2) :=
        mul_le_mul_of_nonneg_left (by linarith [b.1]) (by positivity)
      have h3 : (3:ℝ) * 256 ≤ 3 * (2:ℝ)^k := by linarith
      linarith
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  norm_num

/-- the weighted probability `P(X1/4 + 3 X2/4 > 48)`, conditioning on `(K1, K2)` -/
noncomputable def weightedProb : ℝ := ∑' j : ℕ, ∑' k : ℕ, pk j * pk k * cellTail j k

/-- the finite-sum reduction: only the 64 cells with `K1, K2 < 8` contribute a deficit -/
lemma weightedProb_reduce :
    weightedProb = 1 - ∑ j ∈ Finset.range 8, ∑ k ∈ Finset.range 8,
      pk j * pk k * (1 - cellTail j k) := by
  set d : ℕ → ℕ → ℝ := fun j k => pk j * pk k * (1 - cellTail j k) with hd
  have hd0 : ∀ j k, (8 ≤ j ∨ 8 ≤ k) → d j k = 0 := by
    intro j k h
    rcases h with h | h
    · simp [hd, cellTail_eq_one_of_left h]
    · simp [hd, cellTail_eq_one_of_right h]
  have hdsum : ∀ j, Summable (fun k => d j k) := fun j =>
    summable_of_ne_finset_zero (s := Finset.range 8) (fun k hk => hd0 j k (Or.inr (by
      simp only [Finset.mem_range, not_lt] at hk; exact hk)))
  have hinner : ∀ j, (∑' k, pk j * pk k * cellTail j k) = pk j - ∑ k ∈ Finset.range 8, d j k := by
    intro j
    have e : (fun k => pk j * pk k * cellTail j k) = fun k => pk j * pk k - d j k := by
      funext k; simp only [hd]; ring
    rw [e, (summable_pk.mul_left (pk j)).tsum_sub (hdsum j), tsum_mul_left, tsum_pk, mul_one]
    congr 1
    exact tsum_eq_sum (fun k hk => hd0 j k (Or.inr (by
      simp only [Finset.mem_range, not_lt] at hk; exact hk)))
  unfold weightedProb
  simp_rw [hinner]
  have hjs : Summable (fun j => ∑ k ∈ Finset.range 8, d j k) :=
    summable_of_ne_finset_zero (s := Finset.range 8) (fun j hj => Finset.sum_eq_zero (fun k _ =>
      hd0 j k (Or.inl (by simp only [Finset.mem_range, not_lt] at hj; exact hj))))
  rw [summable_pk.tsum_sub hjs, tsum_pk]
  congr 1
  exact tsum_eq_sum (fun j hj => Finset.sum_eq_zero (fun k _ =>
    hd0 j k (Or.inl (by simp only [Finset.mem_range, not_lt] at hj; exact hj))))

/-- `P(X1/4 + 3X2/4 > 48) = 8903/393216` -/
theorem weightedProb_eq : weightedProb = 8903 / 393216 := by
  rw [weightedProb_reduce]
  simp only [cellTail_formula]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pk, tauF, max_def]
  norm_num

/-! ### The law of X = 2^K (1+U) and its tail at 48 -/

/-- `P(X > x | K = k) = P(U > x/2^k - 1)`: Lebesgue measure in `(0,1)` -/
noncomputable def uTail (k : ℕ) (x : ℝ) : ℝ :=
  ((volume : Measure ℝ) {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)}).toReal

/-- `P(X > x) = sum_k P(K=k) P(X > x | K=k)` -/
noncomputable def lawTail (x : ℝ) : ℝ := ∑' k : ℕ, pk k * uTail k x

lemma uTail_eq_one_of_lt {k : ℕ} {x : ℝ} (hx : x < (2:ℝ)^k) : uTail k x = 1 := by
  unfold uTail
  have hs : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)} = Ioo (0:ℝ) 1 := by
    ext u
    simp only [mem_setOf_eq]
    constructor
    · exact fun h => h.1
    · intro hu
      refine ⟨hu, lt_of_lt_of_le hx ?_⟩
      have : (0:ℝ) ≤ 2^k * u := mul_nonneg (by positivity) hu.1.le
      nlinarith
  rw [hs, Real.volume_Ioo]
  norm_num

lemma uTail_eq_zero_of_le {k : ℕ} {x : ℝ} (hx : (2:ℝ)^k * 2 ≤ x) : uTail k x = 0 := by
  unfold uTail
  have hs : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)} = ∅ := by
    ext u
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hu
    have h2 : (0:ℝ) ≤ 2^k := by positivity
    nlinarith [hu.2]
  rw [hs]
  simp

lemma uTail_five : uTail 5 48 = 1/2 := by
  unfold uTail
  have hs : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ (48:ℝ) < (2:ℝ)^5 * (1 + u)} = Ioo (1/2 : ℝ) 1 := by
    ext u
    simp only [mem_setOf_eq, mem_Ioo]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; norm_num at c; exact ⟨by linarith, b⟩
    · rintro ⟨a, b⟩; refine ⟨⟨by linarith, b⟩, ?_⟩; norm_num; linarith
  rw [hs, Real.volume_Ioo]
  norm_num

lemma pk_tail_six : (∑' k : ℕ, pk (k + 6)) = (1/64 : ℝ) := by
  unfold pk
  have hfun : (fun k : ℕ => (1/2 : ℝ)^(k+6+1)) = fun k => ((1/2 : ℝ)^7 * (1/2 : ℝ)^k) := by
    funext k
    rw [show k + 6 + 1 = 7 + k by ring, pow_add]
  rw [hfun, tsum_mul_left, tsum_geometric_two]
  norm_num

/-- P(X > 48) = 3/128 from the series over K -/
theorem lawTail_48 : lawTail 48 = 3/128 := by
  unfold lawTail
  have hsum : Summable (fun k : ℕ => pk k * uTail k 48) := by
    rw [← summable_nat_add_iff 6]
    have : (fun k : ℕ => pk (k+6) * uTail (k+6) 48) = fun k => pk (k+6) := by
      funext k
      rw [uTail_eq_one_of_lt (by
        have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 6 ≤ k + 6 by omega)
        norm_num at this; linarith), mul_one]
    rw [this]
    exact (summable_nat_add_iff 6).mpr summable_pk
  rw [← hsum.sum_add_tsum_nat_add 6]
  have htail : (∑' k : ℕ, pk (k+6) * uTail (k+6) 48) = 1/64 := by
    have : (fun k : ℕ => pk (k+6) * uTail (k+6) 48) = fun k => pk (k+6) := by
      funext k
      rw [uTail_eq_one_of_lt (by
        have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 6 ≤ k + 6 by omega)
        norm_num at this; linarith), mul_one]
    rw [this, pk_tail_six]
  rw [htail]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [uTail_eq_zero_of_le (by norm_num), uTail_eq_zero_of_le (by norm_num),
    uTail_eq_zero_of_le (by norm_num), uTail_eq_zero_of_le (by norm_num),
    uTail_eq_zero_of_le (by norm_num), uTail_five]
  simp only [pk]
  norm_num


/-- `P(X1/4 + 3X2/4 > 48) < P(X > 48)`, from the two exact values -/
theorem weightedProb_lt_lawTail : weightedProb < lawTail 48 := by
  rw [weightedProb_eq, lawTail_48]; norm_num

/-! ### The density, piece by piece -/

lemma uTail_cell {k : ℕ} {x : ℝ} (h1 : (2:ℝ)^k ≤ x) (h2 : x < (2:ℝ)^(k+1)) :
    uTail k x = 2 - x / 2^k := by
  unfold uTail
  have hpos : (0:ℝ) < 2^k := by positivity
  have hx1 : 1 ≤ x / 2^k := (one_le_div hpos).mpr h1
  have hx2 : x / 2^k < 2 := by
    rw [div_lt_iff₀ hpos]; rw [pow_succ] at h2; linarith
  have hs : {u : ℝ | u ∈ Ioo (0:ℝ) 1 ∧ x < (2:ℝ)^k * (1 + u)} = Ioo (x / 2^k - 1) 1 := by
    ext u
    simp only [mem_setOf_eq, mem_Ioo]
    constructor
    · rintro ⟨⟨_, b⟩, c⟩
      have : x / 2^k < 1 + u := (div_lt_iff₀ hpos).mpr (by linarith)
      exact ⟨by linarith, b⟩
    · rintro ⟨a, b⟩
      have hu : x / 2^k < 1 + u := by linarith
      have hc : x < (1 + u) * 2^k := (div_lt_iff₀ hpos).mp hu
      refine ⟨⟨by linarith, b⟩, by linarith⟩
  rw [hs, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- the density of the mixture on the dyadic cell `[2^k, 2^{k+1})`, written as in the document -/
noncomputable def stairDensity (x : ℝ) : ℝ :=
  (1/2) * ((1/4 : ℝ) ^ (Nat.log 2 (Nat.floor x)))

lemma stairDensity_cell (k : ℕ) {x : ℝ} (h1 : (2:ℝ)^k ≤ x) (h2 : x < (2:ℝ)^(k+1)) :
    stairDensity x = (1/2) * ((1/4 : ℝ)^k) := by
  unfold stairDensity
  have hx0 : 0 ≤ x := (by positivity : (0:ℝ) ≤ (2:ℝ)^k).trans h1
  have hfloor1 : 2^k ≤ Nat.floor x := by
    apply Nat.le_floor
    simpa [Nat.cast_pow] using h1
  have hfloor2 : Nat.floor x < 2^(k+1) := by
    rw [Nat.floor_lt hx0]
    simpa [Nat.cast_pow] using h2
  have hlog : Nat.log 2 (Nat.floor x) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow hfloor1 hfloor2
  rw [hlog]

lemma sum_pk_range (k : ℕ) : ∑ j ∈ Finset.range (k+1), pk j = 1 - (1/2 : ℝ)^(k+1) := by
  induction k with
  | zero => norm_num [pk]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold pk
    ring

/-- `P(X > x) = (1/2)^{k+1} (3 - x/2^k)` on the cell `[2^k, 2^{k+1})` -/
lemma lawTail_cell {k : ℕ} {x : ℝ} (h1 : (2:ℝ)^k ≤ x) (h2 : x < (2:ℝ)^(k+1)) :
    lawTail x = (1/2 : ℝ)^(k+1) * (3 - x / 2^k) := by
  have hpos : (0:ℝ) < 2^k := by positivity
  set ite1 : ℕ → ℝ := fun j => if k < j then pk j else 0 with hite1
  set ite2 : ℕ → ℝ := fun j => if j = k then pk k * (2 - x / 2^k) else 0 with hite2
  have hpt : ∀ j, pk j * uTail j x = ite1 j + ite2 j := by
    intro j
    rcases lt_trichotomy j k with h | h | h
    · have hu : uTail j x = 0 := by
        apply uTail_eq_zero_of_le
        have : (2:ℝ)^(j+1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ] at this; linarith
      have hn : ¬ k < j := by omega
      have hne : j ≠ k := by omega
      simp [hu, hite1, hite2, hn, hne]
    · subst h
      rw [uTail_cell h1 h2]
      simp [hite1, hite2, pk]
    · have hu : uTail j x = 1 := by
        apply uTail_eq_one_of_lt
        have : (2:ℝ)^(k+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hne : j ≠ k := by omega
      simp [hu, hite1, hite2, h, hne]
  have hs1 : Summable ite1 := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) summable_pk
    · simp only [hite1]; split_ifs
      · exact pk_nonneg j
      · exact le_refl _
    · simp only [hite1]; split_ifs
      · exact le_refl _
      · exact pk_nonneg j
  have hs2 : Summable ite2 := summable_of_ne_finset_zero (s := {k}) (fun j hj => by
    simp only [Finset.mem_singleton] at hj
    simp [hite2, hj])
  have hlaw : lawTail x = ∑' j, (ite1 j + ite2 j) := by
    unfold lawTail
    exact tsum_congr hpt
  rw [hlaw, hs1.tsum_add hs2]
  have h2v : ∑' j, ite2 j = pk k * (2 - x / 2^k) := by
    simp only [hite2]
    exact tsum_ite_eq k _
  have h1v : ∑' j, ite1 j = (1/2 : ℝ)^(k+1) := by
    have hfull : ∑' j, pk j = ∑' j, (ite1 j + (if j < k+1 then pk j else 0)) := by
      congr 1; funext j
      simp only [hite1]
      rcases lt_trichotomy j k with h | h | h
      · simp [show j < k + 1 by omega, show ¬ k < j by omega]
      · subst h; simp
      · simp [show ¬ j < k + 1 by omega, show k < j by omega]
    have hs3 : Summable (fun j => if j < k+1 then pk j else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (k+1)) (fun j hj => by
        simp only [Finset.mem_range, not_lt] at hj
        simp [show ¬ j < k+1 by omega])
    have h3 : ∑' j, (if j < k+1 then pk j else 0) = ∑ j ∈ Finset.range (k+1), pk j := by
      rw [tsum_eq_sum (s := Finset.range (k+1)) (fun j hj => by
        simp only [Finset.mem_range, not_lt] at hj
        simp [show ¬ j < k+1 by omega])]
      exact Finset.sum_congr rfl (fun j hj => by
        simp only [Finset.mem_range] at hj
        simp [hj])
    rw [hs1.tsum_add hs3, h3, sum_pk_range, tsum_pk] at hfull
    linarith
  rw [h1v, h2v]
  unfold pk
  ring

/-- the cell formula gives `P(X > 1) = 1` -/
lemma lawTail_one : lawTail 1 = 1 := by
  rw [lawTail_cell (k := 0) (x := 1) (by norm_num) (by norm_num)]
  norm_num

/-- on the open cell the survival function has derivative minus the density -/
lemma lawTail_hasDerivAt {k : ℕ} {x : ℝ} (h1 : (2:ℝ)^k < x) (h2 : x < (2:ℝ)^(k+1)) :
    HasDerivAt lawTail (-stairDensity x) x := by
  rw [stairDensity_cell k (le_of_lt h1) h2]
  have hev : lawTail =ᶠ[nhds x] fun y => (1/2:ℝ)^(k+1) * (3 - y / 2^k) := by
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    exact lawTail_cell hy.1.le hy.2
  have hd : HasDerivAt (fun y : ℝ => (1/2:ℝ)^(k+1) * (3 - y / 2^k))
      ((1/2:ℝ)^(k+1) * (-(1 / 2^k))) x := by
    have := (((hasDerivAt_id x).div_const ((2:ℝ)^k)).const_sub (3:ℝ)).const_mul ((1/2:ℝ)^(k+1))
    convert this using 1
    simp
  have h := hd.congr_of_eventuallyEq hev
  convert h using 1
  have e : (1/4:ℝ)^k = (1/2)^k * (1/2)^k := by rw [← mul_pow]; norm_num
  rw [e, pow_succ, one_div_pow]
  ring

/-- the staircase density is non-increasing on `[1, ∞)` -/
theorem stairDensity_noninc {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    stairDensity y ≤ stairDensity x := by
  unfold stairDensity
  have hf := Nat.floor_mono hxy
  have hl := Nat.log_mono_right (b := 2) hf
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 1) hl
  nlinarith


/-! ### (1) The tail identity `P(X > x) = ∫_{(x,∞)} density`

`lawMeas` is the law of `X = 2^K (1+U)` as a measure on `ℝ`: the image of
`P_K ⊗ Leb|_(0,1)` under `(k,u) ↦ 2^k (1+u)`. `dens` is its density (zero below 1). -/

/-- the density of `X` (value `0` below `1`) -/
noncomputable def dens (y : ℝ) : ENNReal :=
  (Ici (1:ℝ)).indicator (fun y => ENNReal.ofReal (stairDensity y)) y

/-- the law of `K`: mass `pk k` at `k` -/
noncomputable def Kmeas : Measure ℕ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (pk k) • Measure.dirac k

/-- the law of `X = 2^K (1+U)` on `ℝ` -/
noncomputable def lawMeas : Measure ℝ :=
  Measure.map (fun p : ℕ × ℝ => (2:ℝ)^p.1 * (1 + p.2))
    (Kmeas.prod (volume.restrict (Ioo (0:ℝ) 1)))

lemma measurable_affine : Measurable (fun p : ℕ × ℝ => (2:ℝ)^p.1 * (1 + p.2)) := by
  fun_prop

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

lemma uTail_nonneg' (k : ℕ) (x : ℝ) : 0 ≤ uTail k x := ENNReal.toReal_nonneg

lemma uTail_le_one' (k : ℕ) (x : ℝ) : uTail k x ≤ 1 := by
  unfold uTail
  calc _ ≤ ((volume : Measure ℝ) (Ioo (0:ℝ) 1)).toReal :=
        ENNReal.toReal_mono (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          (measure_mono (fun u hu => hu.1))
    _ = 1 := by rw [Real.volume_Ioo]; simp

lemma summable_pk_uTail (x : ℝ) : Summable (fun k : ℕ => pk k * uTail k x) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pk_nonneg k) (uTail_nonneg' k x))
    (fun k => ?_) summable_pk
  have := uTail_le_one' k x
  have := pk_nonneg k
  nlinarith

/-- `P(X > x) = sum_k P(K=k) P(X>x | K=k)` as an `ENNReal` identity -/
lemma lawMeas_Ioi (x : ℝ) : lawMeas (Ioi x) = ENNReal.ofReal (lawTail x) := by
  unfold lawMeas
  rw [Measure.map_apply measurable_affine measurableSet_Ioi]
  rw [Measure.prod_apply (measurable_affine measurableSet_Ioi)]
  unfold Kmeas
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  unfold lawTail
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (pk_nonneg k) (uTail_nonneg' k x))
    (summable_pk_uTail x)]
  congr 1
  ext k
  have hmeas : MeasurableSet (Prod.mk k ⁻¹' ((fun p : ℕ × ℝ => (2:ℝ)^p.1 * (1 + p.2)) ⁻¹' Ioi x)) :=
    (measurable_affine measurableSet_Ioi).preimage measurable_prodMk_left
  rw [ENNReal.ofReal_mul (pk_nonneg k), smul_eq_mul, Measure.restrict_apply hmeas]
  congr 1
  rw [← vol_uSet_eq k x]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_setOf_eq]
  tauto

/-- the dyadic cells `[2^k, 2^{k+1})` cover `[1, ∞)` -/
lemma exists_cell {y : ℝ} (hy : 1 ≤ y) : ∃ k : ℕ, (2:ℝ)^k ≤ y ∧ y < (2:ℝ)^(k+1) := by
  have hn : 1 ≤ Nat.floor y := Nat.le_floor (by simpa using hy)
  refine ⟨Nat.log 2 (Nat.floor y), ?_, ?_⟩
  · have h1 : 2 ^ Nat.log 2 (Nat.floor y) ≤ Nat.floor y := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2:ℝ)^(Nat.log 2 (Nat.floor y)) ≤ (Nat.floor y : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le (by linarith))
  · have h1 : Nat.floor y < 2 ^ (Nat.log 2 (Nat.floor y) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : ((Nat.floor y : ℕ) : ℝ) + 1 ≤ (2:ℝ)^(Nat.log 2 (Nat.floor y) + 1) := by
      exact_mod_cast Nat.succ_le_of_lt h1
    exact (Nat.lt_floor_add_one y).trans_le h2

lemma cell_pairwise_disjoint :
    Pairwise fun i j : ℕ => Disjoint (Ico ((2:ℝ)^i) ((2:ℝ)^(i+1))) (Ico ((2:ℝ)^j) ((2:ℝ)^(j+1))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro y hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have : (2:ℝ)^(i+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) h
    linarith [hi.2, hj.1]
  · have : (2:ℝ)^(j+1) ≤ 2^i := pow_le_pow_right₀ (by norm_num) h
    linarith [hj.2, hi.1]

/-- per-cell mass: `Leb((x,∞) ∩ [2^k,2^{k+1})) = 2^k P(X > x | K=k)` -/
lemma cell_vol (k : ℕ) (x : ℝ) :
    (volume : Measure ℝ) (Ioi x ∩ Ico ((2:ℝ)^k) ((2:ℝ)^(k+1)))
      = ENNReal.ofReal ((2:ℝ)^k * uTail k x) := by
  have hpos : (0:ℝ) < 2^k := by positivity
  rcases lt_or_ge x ((2:ℝ)^k) with h | h
  · rw [uTail_eq_one_of_lt h, mul_one]
    have hs : Ioi x ∩ Ico ((2:ℝ)^k) ((2:ℝ)^(k+1)) = Ico ((2:ℝ)^k) ((2:ℝ)^(k+1)) := by
      ext y
      constructor
      · rintro ⟨_, hy⟩; exact hy
      · intro hy; exact ⟨lt_of_lt_of_le h hy.1, hy⟩
    rw [hs, Real.volume_Ico]
    congr 1
    rw [pow_succ]; ring
  · rcases lt_or_ge x ((2:ℝ)^(k+1)) with h2 | h2
    · rw [uTail_cell h h2]
      have hs : Ioi x ∩ Ico ((2:ℝ)^k) ((2:ℝ)^(k+1)) = Ioo x ((2:ℝ)^(k+1)) := by
        ext y
        constructor
        · rintro ⟨hy1, _, hy3⟩; exact ⟨hy1, hy3⟩
        · rintro ⟨hy1, hy3⟩
          exact ⟨hy1, h.trans hy1.le, hy3⟩
      rw [hs, Real.volume_Ioo]
      congr 1
      field_simp
      ring
    · rw [uTail_eq_zero_of_le (by rw [← pow_succ]; exact h2), mul_zero, ENNReal.ofReal_zero]
      have hs : Ioi x ∩ Ico ((2:ℝ)^k) ((2:ℝ)^(k+1)) = ∅ := by
        ext y
        constructor
        · rintro ⟨hy1, _, hy3⟩
          have hx' : x < y := hy1
          linarith
        · intro hy; exact hy.elim
      rw [hs, measure_empty]

/-- `∫_{(x,∞)} dens` as a sum over the dyadic cells -/
lemma lintegral_dens_Ioi (x : ℝ) :
    ∫⁻ y in Ioi x, dens y
      = ∑' k : ℕ, ENNReal.ofReal ((1/2:ℝ) * (1/4:ℝ)^k)
          * (volume : Measure ℝ) (Ioi x ∩ Ico ((2:ℝ)^k) ((2:ℝ)^(k+1))) := by
  unfold dens
  rw [setLIntegral_indicator measurableSet_Ici]
  have hU : Ici (1:ℝ) ∩ Ioi x = ⋃ k : ℕ, (Ioi x ∩ Ico ((2:ℝ)^k) ((2:ℝ)^(k+1))) := by
    ext y
    constructor
    · rintro ⟨hy2, hy1⟩
      obtain ⟨k, hk1, hk2⟩ := exists_cell (hy2 : (1:ℝ) ≤ y)
      exact mem_iUnion.mpr ⟨k, hy1, hk1, hk2⟩
    · intro hy
      obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      have h1 : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      exact ⟨le_trans h1 hk.2.1, hk.1⟩
  rw [hU, lintegral_iUnion (fun k => measurableSet_Ioi.inter measurableSet_Ico)]
  · congr 1
    ext k
    rw [setLIntegral_congr_fun (measurableSet_Ioi.inter measurableSet_Ico)
      (g := fun _ => ENNReal.ofReal ((1/2:ℝ) * (1/4:ℝ)^k))]
    · rw [setLIntegral_const]
    · intro y hy
      have hy1 : (2:ℝ)^k ≤ y := hy.2.1
      have hy2 : y < (2:ℝ)^(k+1) := hy.2.2
      simp only [mem_Ici]
      rw [stairDensity_cell k hy1 hy2]
  · intro i j hij
    exact (cell_pairwise_disjoint hij).mono inter_subset_right inter_subset_right

/-- the tail identity, in the form of `lawTail` -/
lemma lawTail_eq_lintegral (x : ℝ) :
    ENNReal.ofReal (lawTail x) = ∫⁻ y in Ioi x, dens y := by
  rw [lintegral_dens_Ioi]
  unfold lawTail
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (pk_nonneg k) (uTail_nonneg' k x))
    (summable_pk_uTail x)]
  congr 1
  ext k
  rw [cell_vol, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e : (1/4:ℝ)^k * 2^k = (1/2)^k := by rw [← mul_pow]; norm_num
  unfold pk
  rw [pow_succ]
  calc (1/2:ℝ)^k * (1/2) * uTail k x = (1/2) * ((1/4:ℝ)^k * 2^k) * uTail k x := by rw [e]; ring
    _ = _ := by ring

/-- **Tail identity.** `P(X > x) = ∫_{(x,∞)} f(y) dy` for every real `x`, where `f = dens`
is the staircase density `(1/2) 4^{-k}` on `[2^k, 2^{k+1})`, zero below `1`. -/
theorem tail_identity (x : ℝ) : lawMeas (Ioi x) = ∫⁻ y in Ioi x, dens y := by
  rw [lawMeas_Ioi, lawTail_eq_lintegral]

/-! ### (3) The splice at 384 with tail `(9/8)/x`, and regular variation -/

/-- tail of the spliced law: the staircase tail up to `384`, then `(9/8)/x` -/
noncomputable def spliceTail (x : ℝ) : ℝ := if x ≤ 384 then lawTail x else (9/8) / x

/-- density of the spliced law: the staircase density up to `384`, then `(9/8)/x^2` -/
noncomputable def spliceDens (y : ℝ) : ℝ := if y ≤ 384 then stairDensity y else (9/8) / y^2

lemma lawTail_384 : lawTail 384 = (9/8) / 384 := by
  rw [lawTail_cell (k := 8) (x := 384) (by norm_num) (by norm_num)]; norm_num

lemma stairDensity_384 : stairDensity 384 = (9/8) / 384^2 := by
  rw [stairDensity_cell 8 (x := 384) (by norm_num) (by norm_num)]; norm_num

/-- the two pieces agree at `384` (the tail and the density) -/
lemma spliceTail_of_ge {x : ℝ} (hx : 384 ≤ x) : spliceTail x = (9/8) / x := by
  unfold spliceTail
  by_cases h : x ≤ 384
  · have hx384 : x = 384 := le_antisymm h hx
    subst hx384
    rw [if_pos le_rfl, lawTail_384]
  · rw [if_neg h]

/-- the spliced density is non-increasing on `[1, ∞)` -/
theorem spliceDens_noninc {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    spliceDens y ≤ spliceDens x := by
  unfold spliceDens
  by_cases hy : y ≤ 384
  · have hx' : x ≤ 384 := hxy.trans hy
    rw [if_pos hy, if_pos hx']
    exact stairDensity_noninc hx hxy
  · rw [if_neg hy]
    have hy' : (384:ℝ) < y := lt_of_not_ge hy
    by_cases hx2 : x ≤ 384
    · rw [if_pos hx2]
      have h1 : stairDensity 384 ≤ stairDensity x := stairDensity_noninc hx hx2
      rw [stairDensity_384] at h1
      have h2 : (9/8:ℝ) / y^2 ≤ (9/8) / 384^2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      linarith
    · rw [if_neg hx2]
      have hx' : (384:ℝ) < x := lt_of_not_ge hx2
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)

/-- regular variation of index `-1`: `spliceTail (l x) / spliceTail x → 1/l` for each `l > 0` -/
theorem spliceTail_regvar {l : ℝ} (hl : 0 < l) :
    Tendsto (fun x => spliceTail (l * x) / spliceTail x) atTop (𝓝 (1 / l)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (384:ℝ), eventually_ge_atTop (384 / l)] with x hx1 hx2
  have hlx : (384:ℝ) ≤ l * x := by
    have := (div_le_iff₀ hl).mp hx2
    linarith
  have hxpos : x ≠ 0 := by intro h; rw [h] at hx1; norm_num at hx1
  rw [spliceTail_of_ge hlx, spliceTail_of_ge hx1]
  have hlne : l ≠ 0 := ne_of_gt hl
  field_simp

/-- `x * P(X > x) <= 9/8` for `x >= 1` (the staircase tail is dominated by `(9/8)/x`) -/
lemma x_mul_lawTail_le {x : ℝ} (hx : 1 ≤ x) : x * lawTail x ≤ 9/8 := by
  obtain ⟨k, hk1, hk2⟩ := exists_cell hx
  rw [lawTail_cell hk1 hk2]
  have hpos : (0:ℝ) < 2^k := by positivity
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x / 2^k := ⟨_, rfl⟩
  have hxy : y * 2^k = x := by rw [hy]; exact div_mul_cancel₀ x (ne_of_gt hpos)
  rw [← hy, ← hxy]
  have e : (1/2:ℝ)^(k+1) * 2^k = 1/2 := by
    rw [show (1/2:ℝ)^(k+1) * 2^k = (1/2) * ((1/2:ℝ)*2)^k by rw [pow_succ, mul_pow]; ring]
    norm_num
  have : y * 2^k * ((1/2:ℝ)^(k+1) * (3 - y)) = (y * (3 - y)) * ((1/2:ℝ)^(k+1) * 2^k) := by ring
  rw [this, e]
  nlinarith [sq_nonneg (y - 3/2)]

/-- the staircase tail is below the spliced tail for `x >= 1` -/
lemma lawTail_le_spliceTail {x : ℝ} (hx : 1 ≤ x) : lawTail x ≤ spliceTail x := by
  unfold spliceTail
  split_ifs with h
  · exact le_rfl
  · have hx0 : (0:ℝ) < x := by linarith
    rw [le_div_iff₀ hx0]
    linarith [x_mul_lawTail_le hx, mul_comm x (lawTail x)]


/-! ### (4) dep:mid:spliced, step 1: the spliced law as a measure and its tail identity

Everything above (lines 1-836) is `DepMidTail.lean` verbatim. The spliced law is defined from
`spliceDens` (restricted to `[1, inf)`), not assumed. -/

/-- density of the spliced law on `ℝ`: `spliceDens` on `[1, inf)`, zero below `1` -/
noncomputable def splDens (y : ℝ) : ENNReal :=
  (Ici (1:ℝ)).indicator (fun y => ENNReal.ofReal (spliceDens y)) y

/-- the spliced law `X_s`: the measure with density `splDens` -/
noncomputable def splMeas : Measure ℝ := volume.withDensity splDens

lemma splDens_eq_dens_of_le {y : ℝ} (hy : y ≤ 384) : splDens y = dens y := by
  unfold splDens dens
  simp only [Set.indicator_apply, spliceDens, if_pos hy]

lemma splDens_of_gt {y : ℝ} (hy : 384 < y) : splDens y = ENNReal.ofReal ((9/8) / y^2) := by
  have h1 : y ∈ Ici (1:ℝ) := Set.mem_Ici.mpr (by linarith)
  unfold splDens
  rw [Set.indicator_of_mem h1]
  simp only [spliceDens, if_neg (not_le.mpr hy)]

/-- `∫_{(c,∞)} (9/8)/y^2 dy = (9/8)/c` as an `ENNReal` identity, for `c > 0` -/
lemma lint_sq_tail {c : ℝ} (hc : 0 < c) :
    ∫⁻ y in Ioi c, ENNReal.ofReal ((9/8) / y^2) = ENNReal.ofReal ((9/8) / c) := by
  have h2 : ∫⁻ y in Ioi c, ENNReal.ofReal ((9/8) / y^2)
      = ∫⁻ y in Ioi c, ENNReal.ofReal ((9/8) * y^(-2:ℝ)) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy0 : 0 < y := hc.trans hy
    dsimp only
    rw [Real.rpow_neg hy0.le, Real.rpow_two]
    congr 1
  have hint : IntegrableOn (fun y : ℝ => (9/8:ℝ) * y^(-2:ℝ)) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hc).const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi c)] (fun y : ℝ => (9/8:ℝ) * y^(-2:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hc.trans hy).le _)
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal hint hnn, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hc]
  congr 1
  rw [show (-2:ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

/-- the spliced tail: `∫_{(x,∞)} splDens = spliceTail x` for every real `x` -/
lemma splDens_lintegral_Ioi (x : ℝ) :
    ∫⁻ y in Ioi x, splDens y = ENNReal.ofReal (spliceTail x) := by
  by_cases hx : x ≤ 384
  · -- split at 384
    have hsplit : Ioi x = Ioc x 384 ∪ Ioi 384 := (Set.Ioc_union_Ioi_eq_Ioi hx).symm
    have hdisj : Disjoint (Ioc x 384) (Ioi (384:ℝ)) := by
      refine Set.disjoint_left.mpr (fun y h1 h2 => ?_)
      have := h1.2
      have := Set.mem_Ioi.mp h2
      linarith
    have hA : ∫⁻ y in Ioi x, splDens y
        = (∫⁻ y in Ioc x 384, splDens y) + (∫⁻ y in Ioi (384:ℝ), splDens y) := by
      rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    have hD : ∫⁻ y in Ioi x, dens y
        = (∫⁻ y in Ioc x 384, dens y) + (∫⁻ y in Ioi (384:ℝ), dens y) := by
      rw [show Ioi x = Ioc x 384 ∪ Ioi 384 from hsplit, lintegral_union measurableSet_Ioi hdisj]
    have hB : ∫⁻ y in Ioc x 384, splDens y = ∫⁻ y in Ioc x 384, dens y := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro y hy
      exact splDens_eq_dens_of_le hy.2
    have hT : ∫⁻ y in Ioi (384:ℝ), splDens y = ∫⁻ y in Ioi (384:ℝ), dens y := by
      rw [← lawTail_eq_lintegral (384:ℝ), lawTail_384]
      have h1 : ∫⁻ y in Ioi (384:ℝ), splDens y
          = ∫⁻ y in Ioi (384:ℝ), ENNReal.ofReal ((9/8) / y^2) :=
        setLIntegral_congr_fun measurableSet_Ioi (fun y hy => splDens_of_gt (Set.mem_Ioi.mp hy))
      rw [h1, lint_sq_tail (c := 384) (by norm_num)]
    have hlaw : ENNReal.ofReal (lawTail x) = ∫⁻ y in Ioi x, dens y := lawTail_eq_lintegral x
    have hsp : spliceTail x = lawTail x := by unfold spliceTail; rw [if_pos hx]
    rw [hsp, hlaw, hA, hD, hB, hT]
  · -- x > 384: the tail is (9/8)/x
    have hx' : (384:ℝ) < x := lt_of_not_ge hx
    have h1 : ∫⁻ y in Ioi x, splDens y = ∫⁻ y in Ioi x, ENNReal.ofReal ((9/8) / y^2) :=
      setLIntegral_congr_fun measurableSet_Ioi
        (fun y hy => splDens_of_gt (lt_trans hx' (Set.mem_Ioi.mp hy)))
    rw [h1, lint_sq_tail (c := x) (by linarith), spliceTail_of_ge hx'.le]

/-- the spliced law as a measure: `P(X_s > x) = spliceTail x` for every real `x` -/
lemma splMeas_Ioi (x : ℝ) : splMeas (Ioi x) = ENNReal.ofReal (spliceTail x) := by
  unfold splMeas
  rw [withDensity_apply _ measurableSet_Ioi]
  exact splDens_lintegral_Ioi x

lemma lawTail_zero : lawTail 0 = 1 := by
  unfold lawTail
  have h : ∀ k : ℕ, uTail k 0 = 1 := fun k => uTail_eq_one_of_lt (by positivity)
  simp only [h, mul_one]
  exact tsum_pk

lemma splMeas_Iic_zero : splMeas (Iic (0:ℝ)) = 0 := by
  unfold splMeas
  rw [withDensity_apply _ measurableSet_Iic]
  have h0 : ∫⁻ y in Iic (0:ℝ), splDens y = ∫⁻ y in Iic (0:ℝ), (0:ENNReal) := by
    apply setLIntegral_congr_fun measurableSet_Iic
    intro y hy
    unfold splDens
    rw [Set.indicator_apply, if_neg]
    intro h
    have := Set.mem_Ici.mp h
    have := Set.mem_Iic.mp hy
    linarith
  rw [h0, lintegral_zero]

/-- total mass of the spliced law is one -/
theorem splMeas_univ : splMeas univ = 1 := by
  have hdisj : Disjoint (Iic (0:ℝ)) (Ioi (0:ℝ)) := by
    refine Set.disjoint_left.mpr (fun y h1 h2 => ?_)
    have := Set.mem_Iic.mp h1
    have := Set.mem_Ioi.mp h2
    linarith
  rw [← Set.Iic_union_Ioi (a := (0:ℝ)), measure_union hdisj measurableSet_Ioi,
    splMeas_Iic_zero, zero_add, splMeas_Ioi]
  unfold spliceTail
  rw [if_pos (by norm_num : (0:ℝ) ≤ 384), lawTail_zero, ENNReal.ofReal_one]

instance : IsProbabilityMeasure splMeas := ⟨splMeas_univ⟩


/-! ### (5) dep:mid:spliced, step 2: `P((1/4)X1 + (3/4)X2 > 48)` for the spliced law

Strategy: (i) the spliced law and the staircase law are both `Leb.withDensity` of their
densities (`splDens`, `dens`); (ii) they give the same integral against the event, because they
agree on `[1, 384]` and have the same tail at `384`; (iii) the staircase integral is evaluated
through the `K`-cells (as in `DepMidProb.weightedProb`), giving `weightedProb = 8903/393216`. -/

lemma measurable_stairDensity : Measurable stairDensity := by
  unfold stairDensity
  exact ((measurable_from_nat (f := fun n : ℕ => (1/4:ℝ)^(Nat.log 2 n))).comp
    Nat.measurable_floor).const_mul (1/2)

lemma measurable_spliceDens : Measurable spliceDens := by
  unfold spliceDens
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_stairDensity
    (by fun_prop)

lemma measurable_splDens : Measurable splDens := by
  unfold splDens
  exact (ENNReal.measurable_ofReal.comp measurable_spliceDens).indicator measurableSet_Ici

lemma measurable_dens : Measurable dens := by
  unfold dens
  exact (ENNReal.measurable_ofReal.comp measurable_stairDensity).indicator measurableSet_Ici

lemma splDens_eq_zero {y : ℝ} (hy : y < 1) : splDens y = 0 := by
  have hnot : y ∉ Ici (1:ℝ) := fun h => absurd (Set.mem_Ici.mp h) (not_le.mpr hy)
  unfold splDens
  rw [Set.indicator_apply, if_neg hnot]

lemma dens_eq_zero {y : ℝ} (hy : y < 1) : dens y = 0 := by
  have hnot : y ∉ Ici (1:ℝ) := fun h => absurd (Set.mem_Ici.mp h) (not_le.mpr hy)
  unfold dens
  rw [Set.indicator_apply, if_neg hnot]

lemma spliceTail_eq_lawTail {z : ℝ} (hz : z ≤ 384) : spliceTail z = lawTail z := by
  unfold spliceTail; rw [if_pos hz]

lemma lawTail_eq_one_of_lt_one {z : ℝ} (hz : z < 1) : lawTail z = 1 := by
  unfold lawTail
  have h : ∀ k : ℕ, uTail k z = 1 := fun k =>
    uTail_eq_one_of_lt (lt_of_lt_of_le hz (one_le_pow₀ (by norm_num)))
  simp only [h, mul_one]
  exact tsum_pk

/-- antitone tails give measurability -/
lemma spliceTail_ofReal_antitone :
    Antitone (fun z : ℝ => ENNReal.ofReal (spliceTail z)) := by
  intro a b hab
  show ENNReal.ofReal (spliceTail b) ≤ ENNReal.ofReal (spliceTail a)
  rw [← splMeas_Ioi b, ← splMeas_Ioi a]
  exact measure_mono (Set.Ioi_subset_Ioi hab)

lemma lawTail_ofReal_antitone :
    Antitone (fun z : ℝ => ENNReal.ofReal (lawTail z)) := by
  intro a b hab
  show ENNReal.ofReal (lawTail b) ≤ ENNReal.ofReal (lawTail a)
  rw [← lawMeas_Ioi b, ← lawMeas_Ioi a]
  exact measure_mono (Set.Ioi_subset_Ioi hab)

/-- `lawMeas` has total mass one -/
lemma lintegral_lawMeas (g : ℝ → ENNReal) (hg : Measurable g) :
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

lemma lawMeas_univ : lawMeas univ = 1 := by
  calc lawMeas univ = ∫⁻ x, (1:ENNReal) ∂lawMeas := by simp
    _ = ∑' k : ℕ, ENNReal.ofReal (pk k) * 1 := by
        rw [lintegral_lawMeas (fun _ : ℝ => (1:ENNReal)) measurable_const]
        congr 1; funext k; congr 1
        simp [lintegral_const, Real.volume_Ioo]
    _ = ENNReal.ofReal (∑' k : ℕ, pk k) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => pk_nonneg k) summable_pk]; simp
    _ = 1 := by rw [tsum_pk]; simp

instance : IsProbabilityMeasure lawMeas := ⟨lawMeas_univ⟩

/-- the event `(1/4) x + (3/4) y > 48` -/
lemma event_measurable : MeasurableSet {p : ℝ × ℝ | 48 < p.1 / 4 + 3 * p.2 / 4} :=
  measurableSet_lt measurable_const (by fun_prop)

/-- layer cake for the event: the first coordinate is integrated against `μ` -/
lemma prod_event_eq (μ : Measure ℝ) [SFinite μ] :
    (μ.prod μ) {p : ℝ × ℝ | 48 < p.1 / 4 + 3 * p.2 / 4}
      = ∫⁻ x, μ (Ioi (64 - x / 3)) ∂μ := by
  rw [Measure.prod_apply event_measurable]
  refine lintegral_congr (fun x => ?_)
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Ioi]
  constructor <;> intro h <;> linarith

lemma spl_event_eq_lint :
    (splMeas.prod splMeas) {p : ℝ × ℝ | 48 < p.1 / 4 + 3 * p.2 / 4}
      = ∫⁻ x, ENNReal.ofReal (spliceTail (64 - x / 3)) ∂splMeas := by
  rw [prod_event_eq]
  exact lintegral_congr (fun x => by rw [splMeas_Ioi])

lemma lawMeas_event_eq_lint :
    (lawMeas.prod lawMeas) {p : ℝ × ℝ | 48 < p.1 / 4 + 3 * p.2 / 4}
      = ∫⁻ x, ENNReal.ofReal (lawTail (64 - x / 3)) ∂lawMeas := by
  rw [prod_event_eq]
  exact lintegral_congr (fun x => by rw [lawMeas_Ioi])


/-- the staircase law is the Lebesgue density `dens` (the two tails agree on every `Ioi a`) -/
lemma dens_Iic_zero : (volume : Measure ℝ).withDensity dens (Iic 0) = 0 := by
  rw [withDensity_apply _ measurableSet_Iic]
  have h0 : ∫⁻ y in Iic (0:ℝ), dens y = ∫⁻ y in Iic (0:ℝ), (0:ENNReal) :=
    setLIntegral_congr_fun measurableSet_Iic
      (fun y hy => dens_eq_zero (lt_of_le_of_lt (Set.mem_Iic.mp hy) one_pos))
  rw [h0, lintegral_zero]

lemma dens_univ : (volume : Measure ℝ).withDensity dens univ = 1 := by
  have h := measure_add_measure_compl (μ := (volume : Measure ℝ).withDensity dens)
    (measurableSet_Iic (a := (0:ℝ)))
  rw [Set.compl_Iic, dens_Iic_zero, zero_add, withDensity_apply _ measurableSet_Ioi,
    ← lawTail_eq_lintegral, lawTail_zero, ENNReal.ofReal_one] at h
  exact h.symm

lemma lawMeas_eq_withDensity : lawMeas = (volume : Measure ℝ).withDensity dens := by
  refine Measure.ext_of_Iic lawMeas _ (fun a => ?_)
  have h1 := measure_add_measure_compl (μ := lawMeas) (measurableSet_Ioi (a := a))
  have h2 := measure_add_measure_compl (μ := (volume : Measure ℝ).withDensity dens)
    (measurableSet_Ioi (a := a))
  rw [Set.compl_Ioi, lawMeas_univ, lawMeas_Ioi] at h1
  rw [Set.compl_Ioi, dens_univ, withDensity_apply _ measurableSet_Ioi,
    ← lawTail_eq_lintegral] at h2
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (h1.trans h2.symm)

/-- the spliced law is the density `splDens` (definitional) -/
lemma splMeas_eq_withDensity : splMeas = (volume : Measure ℝ).withDensity splDens := rfl

/-- **Step 2a.** the two integrals against the event agree: the spliced law and the staircase
law give the same value of `P((1/4)X1 + (3/4)X2 > 48)` (through the tail `(9/8)/x` above `384`
that never enters: the event only sees `X1 <= 189` or `X1 > 189` with tail equal to `1`). -/
lemma spl_lint_eq_law_lint :
    ∫⁻ x, ENNReal.ofReal (spliceTail (64 - x / 3)) ∂splMeas
      = ∫⁻ x, ENNReal.ofReal (lawTail (64 - x / 3)) ∂lawMeas := by
  have haff : Measurable (fun x : ℝ => (64 - x / 3 : ℝ)) := by fun_prop
  have hφs : Measurable (fun x : ℝ => ENNReal.ofReal (spliceTail (64 - x / 3))) :=
    spliceTail_ofReal_antitone.measurable.comp haff
  have hφl : Measurable (fun x : ℝ => ENNReal.ofReal (lawTail (64 - x / 3))) :=
    lawTail_ofReal_antitone.measurable.comp haff
  rw [splMeas_eq_withDensity, lawMeas_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ measurable_splDens hφs,
    lintegral_withDensity_eq_lintegral_mul _ measurable_dens hφl]
  -- split the integral at 189
  have key : ∀ (f g : ℝ → ENNReal), (∀ y ∈ Iic (189:ℝ), f y = g y) →
      ∫⁻ y in Ioi (189:ℝ), f y = ∫⁻ y in Ioi (189:ℝ), g y →
      ∫⁻ y, f y = ∫⁻ y, g y := by
    intro f g h1 h2
    calc ∫⁻ y, f y = (∫⁻ y in Iic (189:ℝ), f y) + (∫⁻ y in (Iic (189:ℝ))ᶜ, f y) :=
          (lintegral_add_compl f measurableSet_Iic).symm
      _ = (∫⁻ y in Iic (189:ℝ), g y) + (∫⁻ y in (Iic (189:ℝ))ᶜ, g y) := by
          congr 1
          · exact setLIntegral_congr_fun measurableSet_Iic h1
          · rw [Set.compl_Iic]; exact h2
      _ = ∫⁻ y, g y := lintegral_add_compl g measurableSet_Iic
  refine key _ _ (fun y hy => ?_) ?_
  · -- y <= 189
    simp only [Pi.mul_apply]
    by_cases hy1 : y < 1
    · rw [splDens_eq_zero hy1, dens_eq_zero hy1, zero_mul, zero_mul]
    · have hy1' : 1 ≤ y := not_lt.mp hy1
      have hy2 : y ≤ 384 := by have := Set.mem_Iic.mp hy; linarith
      rw [splDens_eq_dens_of_le hy2, spliceTail_eq_lawTail (z := 64 - y / 3) (by linarith)]
  · -- y > 189: the tails are both one
    have hone_s : ∀ y ∈ Ioi (189:ℝ), ENNReal.ofReal (spliceTail (64 - y / 3)) = 1 := by
      intro y hy
      have hy' : 189 < y := Set.mem_Ioi.mp hy
      have hz : 64 - y / 3 < 1 := by linarith
      rw [spliceTail_eq_lawTail (z := 64 - y / 3) (by linarith), lawTail_eq_one_of_lt_one hz,
    ENNReal.ofReal_one]
    have hone_l : ∀ y ∈ Ioi (189:ℝ), ENNReal.ofReal (lawTail (64 - y / 3)) = 1 := by
      intro y hy
      have hy' : 189 < y := Set.mem_Ioi.mp hy
      have hz : 64 - y / 3 < 1 := by linarith
      rw [lawTail_eq_one_of_lt_one hz, ENNReal.ofReal_one]
    have e1 : ∫⁻ y in Ioi (189:ℝ), (splDens * fun x => ENNReal.ofReal (spliceTail (64 - x / 3))) y
        = ∫⁻ y in Ioi (189:ℝ), splDens y := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp only [Pi.mul_apply]
      rw [hone_s y hy, mul_one]
    have e2 : ∫⁻ y in Ioi (189:ℝ), (dens * fun x => ENNReal.ofReal (lawTail (64 - x / 3))) y
        = ∫⁻ y in Ioi (189:ℝ), dens y := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp only [Pi.mul_apply]
      rw [hone_l y hy, mul_one]
    refine (e1.trans ?_).trans e2.symm
    rw [splDens_lintegral_Ioi, ← lawTail_eq_lintegral, spliceTail_eq_lawTail (z := 189) (by norm_num)]

/-- the cell set of `(X1, X2)` in the `(K1, K2) = (j, k)` cell, the same set as in `cellTail` -/
noncomputable def cellSet (j k : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧
      48 < (2:ℝ)^j * (1 + p.1) / 4 + 3 * (2:ℝ)^k * (1 + p.2) / 4}

lemma cellSet_measurable (j k : ℕ) : MeasurableSet (cellSet j k) := by
  unfold cellSet
  have hthird : MeasurableSet
      {p : ℝ × ℝ | 48 < (2:ℝ)^j * (1 + p.1) / 4 + 3 * (2:ℝ)^k * (1 + p.2) / 4} :=
    measurableSet_lt measurable_const (by fun_prop)
  exact (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_Ioo.preimage measurable_snd).inter hthird)

lemma cellTail_def (j k : ℕ) :
    cellTail j k = ((volume : Measure (ℝ × ℝ)) (cellSet j k)).toReal := rfl

lemma box_volume : (volume : Measure (ℝ × ℝ)) (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) = 1 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; norm_num

lemma cellSet_le_one (j k : ℕ) : (volume : Measure (ℝ × ℝ)) (cellSet j k) ≤ 1 := by
  have hsub : cellSet j k ⊆ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := fun p hp => ⟨hp.1, hp.2.1⟩
  exact (measure_mono hsub).trans box_volume.le

lemma cellSet_ne_top (j k : ℕ) : (volume : Measure (ℝ × ℝ)) (cellSet j k) ≠ ⊤ :=
  ne_top_of_le_ne_top (by norm_num) (cellSet_le_one j k)

lemma cellTail_nonneg' (j k : ℕ) : 0 ≤ cellTail j k := ENNReal.toReal_nonneg

lemma cellTail_le_one' (j k : ℕ) : cellTail j k ≤ 1 := by
  rw [cellTail_def]
  have h := cellSet_le_one j k
  have : ENNReal.ofReal ((volume : Measure (ℝ × ℝ)) (cellSet j k)).toReal ≤ 1 := by
    rw [ENNReal.ofReal_toReal (cellSet_ne_top j k)]; exact h
  exact ENNReal.ofReal_le_one.mp this

lemma vol_cellSet_eq (j k : ℕ) :
    (volume : Measure (ℝ × ℝ)) (cellSet j k) = ENNReal.ofReal (cellTail j k) := by
  rw [cellTail_def, ENNReal.ofReal_toReal (cellSet_ne_top j k)]

/-- the fibre of `cellSet` over `u in (0,1)` is the one-copy set appearing in `lawTail` -/
lemma fiber_eq (j k : ℕ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    (volume : Measure ℝ) (Prod.mk u ⁻¹' cellSet j k)
      = (volume : Measure ℝ) {v : ℝ | v ∈ Ioo (0:ℝ) 1 ∧
          (64 - (2:ℝ)^j * (1 + u) / 3) < (2:ℝ)^k * (1 + v)} := by
  congr 1
  ext v
  simp only [cellSet, Set.mem_preimage, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, hv, h⟩; exact ⟨hv, by linarith⟩
  · rintro ⟨hv, h⟩; exact ⟨hu, hv, by linarith⟩

/-- `P(X > z)` as a sum over `K` of one-copy cell volumes -/
lemma ofReal_lawTail_eq_sum (z : ℝ) :
    ENNReal.ofReal (lawTail z) = ∑' k : ℕ,
      ENNReal.ofReal (pk k) * (volume : Measure ℝ) {v : ℝ | v ∈ Ioo (0:ℝ) 1 ∧
        z < (2:ℝ)^k * (1 + v)} := by
  unfold lawTail
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (pk_nonneg k) (uTail_nonneg' k z))
    (summable_pk_uTail z)]
  apply tsum_congr
  intro k
  rw [ENNReal.ofReal_mul (pk_nonneg k), vol_uSet_eq k z]

lemma fiber_measurable (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    Measurable (fun u : ℝ => (volume : Measure ℝ) (Prod.mk u ⁻¹' S)) :=
  measurable_measure_prodMk_left hS

/-- Fubini: the cell volume is the integral of the fibres over `u in (0,1)` -/
lemma cellSet_volume_eq_lint (j k : ℕ) :
    (volume : Measure (ℝ × ℝ)) (cellSet j k)
      = ∫⁻ u in Ioo (0:ℝ) 1, (volume : Measure ℝ) (Prod.mk u ⁻¹' cellSet j k) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (cellSet_measurable j k),
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr (fun u => ?_)
  by_cases hu : u ∈ Ioo (0:ℝ) 1
  · rw [Set.indicator_of_mem hu]
  · rw [Set.indicator_apply, if_neg hu]
    have : Prod.mk u ⁻¹' cellSet j k = ∅ := by
      ext v
      simp only [cellSet, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false,
        iff_false]
      intro h
      exact hu h.1
    rw [this, measure_empty]

/-- the `j`-th block of the staircase event -/
lemma lint_cell_j (j : ℕ) :
    ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (lawTail (64 - (2:ℝ)^j * (1 + u) / 3))
      = ∑' k : ℕ, ENNReal.ofReal (pk k) * (volume : Measure (ℝ × ℝ)) (cellSet j k) := by
  calc ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (lawTail (64 - (2:ℝ)^j * (1 + u) / 3))
      = ∫⁻ u in Ioo (0:ℝ) 1, ∑' k : ℕ, ENNReal.ofReal (pk k) *
          (volume : Measure ℝ) (Prod.mk u ⁻¹' cellSet j k) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro u hu
        show ENNReal.ofReal (lawTail (64 - (2:ℝ)^j * (1 + u) / 3))
          = ∑' k : ℕ, ENNReal.ofReal (pk k) * (volume : Measure ℝ) (Prod.mk u ⁻¹' cellSet j k)
        rw [ofReal_lawTail_eq_sum]
        exact tsum_congr (fun k => by rw [fiber_eq j k hu])
    _ = ∑' k : ℕ, ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (pk k) *
          (volume : Measure ℝ) (Prod.mk u ⁻¹' cellSet j k) :=
        lintegral_tsum (fun k => ((fiber_measurable (cellSet j k) (cellSet_measurable j k)).const_mul
          (ENNReal.ofReal (pk k))).aemeasurable)
    _ = ∑' k : ℕ, ENNReal.ofReal (pk k) * (volume : Measure (ℝ × ℝ)) (cellSet j k) := by
        apply tsum_congr
        intro k
        rw [lintegral_const_mul _ (fiber_measurable (cellSet j k) (cellSet_measurable j k)),
          cellSet_volume_eq_lint]

lemma lawMeas_event_value :
    (lawMeas.prod lawMeas) {p : ℝ × ℝ | 48 < p.1 / 4 + 3 * p.2 / 4}
      = ENNReal.ofReal weightedProb := by
  have haff : Measurable (fun x : ℝ => (64 - x / 3 : ℝ)) := by fun_prop
  have hφl : Measurable (fun x : ℝ => ENNReal.ofReal (lawTail (64 - x / 3))) :=
    lawTail_ofReal_antitone.measurable.comp haff
  rw [lawMeas_event_eq_lint, lintegral_lawMeas _ hφl]
  have hterm : ∀ j : ℕ, ENNReal.ofReal (pk j) *
      ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (lawTail (64 - (2:ℝ)^j * (1 + u) / 3))
      = ∑' k : ℕ, ENNReal.ofReal (pk j * pk k * cellTail j k) := by
    intro j
    rw [lint_cell_j j, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro k
    rw [vol_cellSet_eq j k, ENNReal.ofReal_mul (mul_nonneg (pk_nonneg j) (pk_nonneg k)),
      ENNReal.ofReal_mul (pk_nonneg j)]
    ring
  have hsum_k : ∀ j : ℕ, Summable (fun k : ℕ => pk j * pk k * cellTail j k) := fun j =>
    Summable.of_nonneg_of_le (fun k => mul_nonneg (mul_nonneg (pk_nonneg j) (pk_nonneg k))
      (cellTail_nonneg' j k))
      (fun k => mul_le_of_le_one_right (mul_nonneg (pk_nonneg j) (pk_nonneg k))
        (cellTail_le_one' j k))
      ((summable_pk).mul_left (pk j))
  have hle_j : ∀ j : ℕ, ∑' k : ℕ, pk j * pk k * cellTail j k ≤ pk j := by
    intro j
    calc ∑' k : ℕ, pk j * pk k * cellTail j k ≤ ∑' k : ℕ, pk j * pk k :=
          Summable.tsum_le_tsum (fun k => mul_le_of_le_one_right
            (mul_nonneg (pk_nonneg j) (pk_nonneg k)) (cellTail_le_one' j k))
          (hsum_k j) ((summable_pk).mul_left (pk j))
      _ = pk j := by rw [tsum_mul_left, tsum_pk, mul_one]
  have hsum_j : Summable (fun j : ℕ => ∑' k : ℕ, pk j * pk k * cellTail j k) :=
    Summable.of_nonneg_of_le (fun j => tsum_nonneg (fun k =>
      mul_nonneg (mul_nonneg (pk_nonneg j) (pk_nonneg k)) (cellTail_nonneg' j k)))
      hle_j summable_pk
  rw [tsum_congr hterm, weightedProb, ENNReal.ofReal_tsum_of_nonneg
    (fun j => tsum_nonneg (fun k =>
      mul_nonneg (mul_nonneg (pk_nonneg j) (pk_nonneg k)) (cellTail_nonneg' j k))) hsum_j]
  exact tsum_congr (fun j => (ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (mul_nonneg (pk_nonneg j) (pk_nonneg k)) (cellTail_nonneg' j k))
    (hsum_k j)).symm)

/-- **Step 2 (spliced).** `P((1/4)X1 + (3/4)X2 > 48) = 8903/393216` for the spliced law -/
theorem spl_weighted_eq :
    (splMeas.prod splMeas) {p : ℝ × ℝ | 48 < p.1 / 4 + 3 * p.2 / 4}
      = ENNReal.ofReal (8903 / 393216) := by
  rw [spl_event_eq_lint, spl_lint_eq_law_lint, ← lawMeas_event_eq_lint, lawMeas_event_value,
    weightedProb_eq]

/-- **Step 2 (spliced), the 48-failure.** `P((1/4)X1 + (3/4)X2 > 48) < P(X > 48)` for the
spliced law, where `P(X > 48) = 3/128`. -/
theorem spl_weighted_lt_tail :
    (splMeas.prod splMeas) {p : ℝ × ℝ | 48 < p.1 / 4 + 3 * p.2 / 4} < splMeas (Ioi (48:ℝ)) := by
  rw [spl_weighted_eq, splMeas_Ioi, spliceTail_eq_lawTail (by norm_num), lawTail_48]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)


end DepMidProb


open Set MeasureTheory Filter Topology

namespace DepMidGen

lemma fiber_eq (s x : ℝ) :
    Prod.mk x ⁻¹' {p : ℝ × ℝ | s < p.1 + p.2} = Ioi (s - x) := by
  ext y; simp only [mem_preimage, Set.mem_ofPred_eq, mem_Ioi]; constructor <;> intro h <;> linarith

lemma fiber_eq' (s y : ℝ) :
    (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | s < p.1 + p.2} = Ioi (s - y) := by
  ext x; simp only [mem_preimage, Set.mem_ofPred_eq, mem_Ioi]; constructor <;> intro h <;> linarith

lemma sumSet_meas (s : ℝ) : MeasurableSet {p : ℝ × ℝ | s < p.1 + p.2} :=
  measurableSet_lt measurable_const (by fun_prop)

/-- the two-copy tail as an integral of the one-copy tail -/
lemma prod_sum_eq (μ : Measure ℝ) [SFinite μ] (s : ℝ) :
    (μ.prod μ) {p : ℝ × ℝ | s < p.1 + p.2} = ∫⁻ x, μ (Ioi (s - x)) ∂μ := by
  rw [Measure.prod_apply (sumSet_meas s)]
  exact lintegral_congr (fun x => by rw [fiber_eq])

/-- stochastic dominance passes to the sum of two independent copies -/
theorem prod_tail_mono (μ μ' : Measure ℝ) [SFinite μ] [SFinite μ']
    (h : ∀ a, μ (Ioi a) ≤ μ' (Ioi a)) (s : ℝ) :
    (μ.prod μ) {p : ℝ × ℝ | s < p.1 + p.2} ≤ (μ'.prod μ') {p : ℝ × ℝ | s < p.1 + p.2} := by
  calc (μ.prod μ) {p : ℝ × ℝ | s < p.1 + p.2}
      = ∫⁻ x, μ (Ioi (s - x)) ∂μ := prod_sum_eq μ s
    _ ≤ ∫⁻ x, μ' (Ioi (s - x)) ∂μ := lintegral_mono (fun x => h _)
    _ = (μ.prod μ') {p : ℝ × ℝ | s < p.1 + p.2} := by
        rw [Measure.prod_apply (sumSet_meas s)]
        exact lintegral_congr (fun x => by rw [fiber_eq])
    _ = ∫⁻ y, μ (Ioi (s - y)) ∂μ' := by
        rw [Measure.prod_apply_symm (sumSet_meas s)]
        exact lintegral_congr (fun y => by rw [fiber_eq'])
    _ ≤ ∫⁻ y, μ' (Ioi (s - y)) ∂μ' := lintegral_mono (fun y => h _)
    _ = (μ'.prod μ') {p : ℝ × ℝ | s < p.1 + p.2} := (prod_sum_eq μ' s).symm

/-- `μ(a,b] = G a - G b` from the tail function -/
lemma Ioc_eq (μ : Measure ℝ) (G : ℝ → ℝ) (hG : ∀ x, μ (Ioi x) = ENNReal.ofReal (G x))
    {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ G b) :
    μ (Ioc a b) = ENNReal.ofReal (G a - G b) := by
  have hu : μ (Ioi a) = μ (Ioc a b) + μ (Ioi b) := by
    rw [← measure_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Set.Ioc_union_Ioi_eq_Ioi hab]
  rw [ENNReal.ofReal_sub _ hb, ← hG a, ← hG b]
  exact ENNReal.eq_sub_of_add_eq (by rw [hG b]; exact ENNReal.ofReal_ne_top) hu.symm

lemma real_ineq (u : ℝ) (hu : 768 ≤ u) :
    (9/8) / (u/2) ≤ (9/8) / (u-1) * (1 - 1/2) + (9/8) / u * (1/2 - (9/8)/(u-2))
      + 1/2 * ((9/8)/(u-2) - (9/8)/u) + 1 * ((9/8)/u) := by
  have h1 : 0 < u - 2 := by linarith
  have h2 : 0 < u - 1 := by linarith
  have h3 : 0 < u := by linarith
  rw [← sub_nonneg]
  have key : (9/8:ℝ) / (u-1) * (1 - 1/2) + (9/8) / u * (1/2 - (9/8)/(u-2))
      + 1/2 * ((9/8)/(u-2) - (9/8)/u) + 1 * ((9/8)/u) - (9/8)/(u/2)
      = (9/64) * (3*u - 7) / (u * (u-1) * (u-2)) := by
    field_simp; ring
  rw [key]
  apply div_nonneg
  · nlinarith
  · positivity

/-- pointwise lower bound of the fibre tail by a step function -/
lemma step_le (μ : Measure ℝ) (u : ℝ) (hu : 768 ≤ u) (x : ℝ) :
    (Ioc (1:ℝ) 2).indicator (fun _ => μ (Ioi (u-1))) x
      + (Ioc (2:ℝ) (u-2)).indicator (fun _ => μ (Ioi u)) x
      + (Ioc (u-2) u).indicator (fun _ => μ (Ioi (2:ℝ))) x
      + (Ioi u).indicator (fun _ => μ (Ioi (1:ℝ))) x ≤ μ (Ioi (u - x)) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [indicator_of_notMem (fun h => by linarith [h.1]),
      indicator_of_notMem (fun h => by linarith [h.1]),
      indicator_of_notMem (fun h => by linarith [h.1]),
      indicator_of_notMem (fun h => by linarith [show u < x from h])]
    simp
  rcases le_or_gt x 2 with hx2 | hx2
  · rw [indicator_of_mem (show x ∈ Ioc (1:ℝ) 2 from ⟨hx1, hx2⟩),
      indicator_of_notMem (fun h => by linarith [h.1]),
      indicator_of_notMem (fun h => by linarith [h.1]),
      indicator_of_notMem (fun h => by linarith [show u < x from h])]
    simp only [add_zero]
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  rcases le_or_gt x (u-2) with hx3 | hx3
  · rw [indicator_of_notMem (fun h => by linarith [h.2]),
      indicator_of_mem (show x ∈ Ioc (2:ℝ) (u-2) from ⟨hx2, hx3⟩),
      indicator_of_notMem (fun h => by linarith [h.1]),
      indicator_of_notMem (fun h => by linarith [show u < x from h])]
    simp only [add_zero, zero_add]
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  rcases le_or_gt x u with hx4 | hx4
  · rw [indicator_of_notMem (fun h => by linarith [h.2]),
      indicator_of_notMem (fun h => by linarith [h.2]),
      indicator_of_mem (show x ∈ Ioc (u-2) u from ⟨hx3, hx4⟩),
      indicator_of_notMem (fun h => by linarith [show u < x from h])]
    simp only [add_zero, zero_add]
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  · rw [indicator_of_notMem (fun h => by linarith [h.2]),
      indicator_of_notMem (fun h => by linarith [h.2]),
      indicator_of_notMem (fun h => by linarith [h.2]),
      indicator_of_mem (show x ∈ Ioi u from hx4)]
    simp only [zero_add]
    exact measure_mono (Ioi_subset_Ioi (by linarith))

/-- **Large-t midpoint estimate.** If the one-copy tail `G` has `G 1 = 1`, `G 2 = 1/2` and
`G x = (9/8)/x` for `x >= 384`, then for `u >= 768`,
`P(X1 + X2 > u) >= (9/8)/(u/2) = G(u/2)`. -/
theorem big_t (μ : Measure ℝ) [SFinite μ] (G : ℝ → ℝ)
    (hG : ∀ x, μ (Ioi x) = ENNReal.ofReal (G x)) (h1 : G 1 = 1) (h2 : G 2 = 1/2)
    (hc : ∀ x, 384 ≤ x → G x = (9/8) / x) (u : ℝ) (hu : 768 ≤ u) :
    ENNReal.ofReal ((9/8) / (u/2)) ≤ (μ.prod μ) {p : ℝ × ℝ | u < p.1 + p.2} := by
  rw [prod_sum_eq]
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 := by linarith
  have hu2 : 0 < u - 2 := by linarith
  have hm : ∀ (s : Set ℝ) (hs : MeasurableSet s) (c : ENNReal),
      Measurable (s.indicator (fun _ : ℝ => c)) := fun s hs c => measurable_const.indicator hs
  have hint : ∫⁻ x, ((Ioc (1:ℝ) 2).indicator (fun _ => μ (Ioi (u-1))) x
      + (Ioc (2:ℝ) (u-2)).indicator (fun _ => μ (Ioi u)) x
      + (Ioc (u-2) u).indicator (fun _ => μ (Ioi (2:ℝ))) x
      + (Ioi u).indicator (fun _ => μ (Ioi (1:ℝ))) x) ∂μ
      = μ (Ioi (u-1)) * μ (Ioc (1:ℝ) 2) + μ (Ioi u) * μ (Ioc (2:ℝ) (u-2))
        + μ (Ioi (2:ℝ)) * μ (Ioc (u-2) u) + μ (Ioi (1:ℝ)) * μ (Ioi u) := by
    rw [lintegral_add_right _ (hm _ measurableSet_Ioi _),
      lintegral_add_right _ (hm _ measurableSet_Ioc _),
      lintegral_add_right _ (hm _ measurableSet_Ioc _),
      lintegral_indicator_const measurableSet_Ioc, lintegral_indicator_const measurableSet_Ioc,
      lintegral_indicator_const measurableSet_Ioc, lintegral_indicator_const measurableSet_Ioi]
  have v1 : μ (Ioi (u-1)) = ENNReal.ofReal ((9/8) / (u-1)) := by
    rw [hG, hc _ (by linarith)]
  have v2 : μ (Ioi u) = ENNReal.ofReal ((9/8) / u) := by rw [hG, hc _ (by linarith)]
  have v3 : μ (Ioi (2:ℝ)) = ENNReal.ofReal (1/2) := by rw [hG, h2]
  have v4 : μ (Ioi (1:ℝ)) = ENNReal.ofReal 1 := by rw [hG, h1]
  have w1 : μ (Ioc (1:ℝ) 2) = ENNReal.ofReal (1 - 1/2) := by
    rw [Ioc_eq μ G hG (by norm_num) (by rw [h2]; norm_num), h1, h2]
  have w2 : μ (Ioc (2:ℝ) (u-2)) = ENNReal.ofReal (1/2 - (9/8)/(u-2)) := by
    rw [Ioc_eq μ G hG (by linarith) (by rw [hc _ (by linarith)]; positivity), h2,
      hc _ (by linarith)]
  have w3 : μ (Ioc (u-2) u) = ENNReal.ofReal ((9/8)/(u-2) - (9/8)/u) := by
    rw [Ioc_eq μ G hG (by linarith) (by rw [hc _ (by linarith)]; positivity),
      hc _ (by linarith), hc _ (by linarith)]
  set a := (9/8:ℝ) / (u-1) * (1 - 1/2)
  set b := (9/8:ℝ) / u * (1/2 - (9/8)/(u-2))
  set c := (1/2:ℝ) * ((9/8)/(u-2) - (9/8)/u)
  set d := (1:ℝ) * ((9/8)/u)
  have e1 := ENNReal.ofReal_add_le (p := a + b + c) (q := d)
  have e2 := ENNReal.ofReal_add_le (p := a + b) (q := c)
  have e3 := ENNReal.ofReal_add_le (p := a) (q := b)
  calc ENNReal.ofReal ((9/8) / (u/2)) ≤ ENNReal.ofReal (a + b + c + d) :=
        ENNReal.ofReal_le_ofReal (real_ineq u hu)
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c + ENNReal.ofReal d :=
        e1.trans (add_le_add (e2.trans (add_le_add e3 le_rfl)) le_rfl)
    _ = μ (Ioi (u-1)) * μ (Ioc (1:ℝ) 2) + μ (Ioi u) * μ (Ioc (2:ℝ) (u-2))
        + μ (Ioi (2:ℝ)) * μ (Ioc (u-2) u) + μ (Ioi (1:ℝ)) * μ (Ioi u) := by
        rw [v1, v2, v3, v4, w1, w2, w3, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ = _ := hint.symm
    _ ≤ ∫⁻ x, μ (Ioi (u - x)) ∂μ := lintegral_mono (fun x => step_le μ u hu x)

end DepMidGen

namespace DepMidFinal

open DepMidProb

/-- the two copies of the staircase law are the same measure -/
lemma lawMeas_same : DepMidMid.lawMeas = DepMidProb.lawMeas := rfl

lemma lawTail_same (x : ℝ) : DepMidMid.lawTail x = DepMidProb.lawTail x := rfl

lemma half_set (t : ℝ) :
    {p : ℝ × ℝ | t < (p.1 + p.2) / 2} = {p : ℝ × ℝ | 2 * t < p.1 + p.2} := by
  ext p; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith

/-- staircase midpoint, all real `t`: `P(X > t) <= P(X1 + X2 > 2t)` -/
theorem stair_mid2 (t : ℝ) :
    DepMidProb.lawMeas (Ioi t)
      ≤ (DepMidProb.lawMeas.prod DepMidProb.lawMeas) {p : ℝ × ℝ | 2 * t < p.1 + p.2} := by
  have hreal : DepMidProb.lawTail t ≤ DepMidMid.T2 (2 * t) := by
    by_cases ht : 1 ≤ t
    · rw [← lawTail_same]; exact DepMidMid.midpoint_concrete t ht
    · have ht' : t < 1 := lt_of_not_ge ht
      rw [DepMidProb.lawTail_eq_one_of_lt_one ht', DepMidMid.T2_eq_one_of_lt _ (by linarith)]
  have hT : ENNReal.ofReal (DepMidMid.T2 (2 * t))
      = (DepMidProb.lawMeas.prod DepMidProb.lawMeas) {p : ℝ × ℝ | 2 * t < p.1 + p.2} := by
    unfold DepMidMid.T2 DepMidMid.tailProd
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _), lawMeas_same]
  rw [DepMidProb.lawMeas_Ioi, ← hT]
  exact ENNReal.ofReal_le_ofReal hreal

/-- the spliced law dominates the staircase law in the usual stochastic order -/
lemma law_le_spl (a : ℝ) : DepMidProb.lawMeas (Ioi a) ≤ splMeas (Ioi a) := by
  rw [DepMidProb.lawMeas_Ioi, splMeas_Ioi]
  apply ENNReal.ofReal_le_ofReal
  by_cases ha : a ≤ 384
  · rw [spliceTail_eq_lawTail ha]
  · exact lawTail_le_spliceTail (by linarith [lt_of_not_ge ha])

lemma spliceTail_one : spliceTail 1 = 1 := by
  rw [spliceTail_eq_lawTail (by norm_num), lawTail_one]

lemma spliceTail_two : spliceTail 2 = 1/2 := by
  rw [spliceTail_eq_lawTail (by norm_num),
    lawTail_cell (k := 1) (x := 2) (by norm_num) (by norm_num)]
  norm_num

/-- **Spliced midpoint, all real `t`:** `P(X_s > t) <= P(X_s1 + X_s2 > 2t)` -/
theorem spl_mid2 (t : ℝ) :
    splMeas (Ioi t) ≤ (splMeas.prod splMeas) {p : ℝ × ℝ | 2 * t < p.1 + p.2} := by
  by_cases ht : t ≤ 384
  · rw [splMeas_Ioi, spliceTail_eq_lawTail ht, ← DepMidProb.lawMeas_Ioi]
    exact (stair_mid2 t).trans (DepMidGen.prod_tail_mono _ _ law_le_spl _)
  · have ht' : 384 < t := lt_of_not_ge ht
    have h := DepMidGen.big_t splMeas spliceTail splMeas_Ioi spliceTail_one spliceTail_two
      (fun x hx => spliceTail_of_ge hx) (2 * t) (by linarith)
    rw [show 2 * t / 2 = t by ring] at h
    rw [splMeas_Ioi, spliceTail_of_ge ht'.le]
    exact h

theorem stair_midpoint (t : ℝ) :
    DepMidProb.lawMeas (Ioi t)
      ≤ (DepMidProb.lawMeas.prod DepMidProb.lawMeas) {p : ℝ × ℝ | t < (p.1 + p.2) / 2} := by
  rw [half_set]; exact stair_mid2 t

theorem spl_midpoint (t : ℝ) :
    splMeas (Ioi t) ≤ (splMeas.prod splMeas) {p : ℝ × ℝ | t < (p.1 + p.2) / 2} := by
  rw [half_set]; exact spl_mid2 t

lemma spliceTail_nonneg (y : ℝ) : 0 ≤ spliceTail y := by
  unfold spliceTail
  split_ifs with h
  · exact tsum_nonneg (fun k => mul_nonneg (pk_nonneg k) (uTail_nonneg' k y))
  · have : (0:ℝ) < y := by linarith [lt_of_not_ge h]
    positivity

lemma spl_toReal (y : ℝ) : (splMeas (Ioi y)).toReal = spliceTail y := by
  rw [splMeas_Ioi, ENNReal.toReal_ofReal (spliceTail_nonneg y)]

/-- **dep:mid:thm, the whole claim, for both laws.**
Staircase law `X = 2^K (1+U)` (`lawMeas`): density `dens` (staircase `stairDensity` on
`[1,inf)`), non-increasing on `[1,inf)`; midpoint `(X1+X2)/2 >=_st X`;
`P(X1/4 + 3X2/4 > 48) = 8903/393216 < 3/128 = P(X > 48)`.
Spliced law (`splMeas`, density `splDens`): same tail up to `384`, tail `(9/8)/x` from `384`;
density non-increasing on `[1,inf)`; midpoint; the same two values at `48` and the strict
inequality; the tail is regularly varying with index `-1`. -/
theorem dep_mid_full :
    -- staircase law
    (DepMidProb.lawMeas = (volume : Measure ℝ).withDensity dens ∧
      (∀ x y : ℝ, 1 ≤ x → x ≤ y → stairDensity y ≤ stairDensity x) ∧
      (∀ t : ℝ, DepMidProb.lawMeas (Ioi t)
        ≤ (DepMidProb.lawMeas.prod DepMidProb.lawMeas) {p : ℝ × ℝ | t < (p.1 + p.2) / 2}) ∧
      (DepMidProb.lawMeas.prod DepMidProb.lawMeas) {p : ℝ × ℝ | 48 < p.1 / 4 + 3 * p.2 / 4}
        = ENNReal.ofReal (8903 / 393216) ∧
      DepMidProb.lawMeas (Ioi (48:ℝ)) = ENNReal.ofReal (3 / 128) ∧
      (DepMidProb.lawMeas.prod DepMidProb.lawMeas) {p : ℝ × ℝ | 48 < p.1 / 4 + 3 * p.2 / 4}
        < DepMidProb.lawMeas (Ioi (48:ℝ))) ∧
    -- spliced law
    (splMeas = (volume : Measure ℝ).withDensity splDens ∧
      IsProbabilityMeasure splMeas ∧
      (∀ x y : ℝ, 1 ≤ x → x ≤ y → spliceDens y ≤ spliceDens x) ∧
      (∀ x : ℝ, x ≤ 384 → splMeas (Ioi x) = DepMidProb.lawMeas (Ioi x)) ∧
      (∀ x : ℝ, 384 ≤ x → splMeas (Ioi x) = ENNReal.ofReal ((9/8) / x)) ∧
      (∀ t : ℝ, splMeas (Ioi t)
        ≤ (splMeas.prod splMeas) {p : ℝ × ℝ | t < (p.1 + p.2) / 2}) ∧
      (splMeas.prod splMeas) {p : ℝ × ℝ | 48 < p.1 / 4 + 3 * p.2 / 4}
        = ENNReal.ofReal (8903 / 393216) ∧
      splMeas (Ioi (48:ℝ)) = ENNReal.ofReal (3 / 128) ∧
      (splMeas.prod splMeas) {p : ℝ × ℝ | 48 < p.1 / 4 + 3 * p.2 / 4}
        < splMeas (Ioi (48:ℝ)) ∧
      (∀ l : ℝ, 0 < l → Tendsto (fun x => (splMeas (Ioi (l * x))).toReal
        / (splMeas (Ioi x)).toReal) atTop (𝓝 (1 / l)))) := by
  have h48 : DepMidProb.lawMeas (Ioi (48:ℝ)) = ENNReal.ofReal (3 / 128) := by
    rw [DepMidProb.lawMeas_Ioi, lawTail_48]
  have hw : (DepMidProb.lawMeas.prod DepMidProb.lawMeas)
      {p : ℝ × ℝ | 48 < p.1 / 4 + 3 * p.2 / 4} = ENNReal.ofReal (8903 / 393216) := by
    rw [lawMeas_event_value, weightedProb_eq]
  have hs48 : splMeas (Ioi (48:ℝ)) = ENNReal.ofReal (3 / 128) := by
    rw [splMeas_Ioi, spliceTail_eq_lawTail (by norm_num), lawTail_48]
  refine ⟨⟨lawMeas_eq_withDensity, fun x y hx hxy => stairDensity_noninc hx hxy,
    stair_midpoint, hw, h48, ?_⟩,
    ⟨rfl, inferInstance, fun x y hx hxy => spliceDens_noninc hx hxy, ?_, ?_, spl_midpoint,
      spl_weighted_eq, hs48, spl_weighted_lt_tail, ?_⟩⟩
  · rw [hw, h48]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  · intro x hx
    rw [splMeas_Ioi, DepMidProb.lawMeas_Ioi, spliceTail_eq_lawTail hx]
  · intro x hx
    rw [splMeas_Ioi, spliceTail_of_ge hx]
  · intro l hl
    simp only [spl_toReal]
    exact spliceTail_regvar hl

end DepMidFinal

#print axioms DepMidGen.prod_tail_mono
#print axioms DepMidGen.big_t
#print axioms DepMidFinal.stair_mid2
#print axioms DepMidFinal.spl_mid2
#print axioms DepMidFinal.spl_midpoint
#print axioms DepMidFinal.stair_midpoint
#print axioms DepMidFinal.dep_mid_full
