/-
StackMajor: the majorisation inequality used for the middle pieces of the stacking construction
(eq:ups:stack, eq:ups:RA2, eq:ups:centre, eq:ups:aw), in an abstract "stop-loss" form.

On a finite measure space `(X, ν)` let `ψ, S : X → [0,1]` be measurable with
* equal integrals `∫ ψ = ∫ S`, and
* `∫ (ψ - t)_+ ≤ ∫ (S - t)_+` for every `t ∈ [0,1]` (stop-loss dominance).
Then for every function `g` concave on `[0,1]` (no continuity, no measurability, no sign assumed):
`g ∘ ψ` and `g ∘ S` are integrable and `∫ g(S) ≤ ∫ g(ψ)`.

Proof (no rearrangements): `g` is the pointwise limit on `[0,1]` of its piecewise-linear interpolants
`kN g N` on the grid `j/(N+1)` (continuity of a concave function on `(0,1)` is Mathlib's
`ConcaveOn.continuousOn_interior`; the interpolant is exact at `0` and `1`).  Each interpolant is
`g 0 + Σ_j c_j ((x - t_j)_+ - (x - t_{j+1})_+)` with nonincreasing slopes `c_j`; an Abel summation turns
`∫ kN(ψ) - ∫ kN(S)` into `Σ (c_{j+1} - c_j) e_{j+1}` with `e_j = ∫(ψ - t_j)_+ - ∫(S - t_j)_+ ≤ 0`,
so it is `≥ 0`.  Dominated convergence (concave functions are bounded on `[0,1]`) passes to the limit.
-/
import Mathlib

open MeasureTheory Set Filter Topology

namespace StackMajor

/-- positive part -/
noncomputable def pp (y : ℝ) : ℝ := max y 0

lemma pp_of_nonneg {y : ℝ} (h : 0 ≤ y) : pp y = y := max_eq_left h
lemma pp_of_nonpos {y : ℝ} (h : y ≤ 0) : pp y = 0 := max_eq_right h
lemma pp_nonneg (y : ℝ) : 0 ≤ pp y := le_max_right _ _
lemma continuous_pp : Continuous pp := continuous_id.max continuous_const

/-- grid size as a real number -/
noncomputable def gK (N : ℕ) : ℝ := (N:ℝ) + 1

lemma gK_pos (N : ℕ) : 0 < gK N := by unfold gK; positivity

/-- slope of `g` on the `j`-th grid cell -/
noncomputable def slope (g : ℝ → ℝ) (N j : ℕ) : ℝ :=
  gK N * (g (((j:ℝ)+1)/gK N) - g ((j:ℝ)/gK N))

/-- piecewise-linear interpolant of `g` on the grid `j/(N+1)`, `j = 0..N+1` -/
noncomputable def kN (g : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  g 0 + ∑ j ∈ Finset.range (N+1),
    slope g N j * (pp (x - (j:ℝ)/gK N) - pp (x - ((j:ℝ)+1)/gK N))

lemma continuous_kN (g : ℝ → ℝ) (N : ℕ) : Continuous (kN g N) := by
  unfold kN
  refine continuous_const.add (continuous_finsetSum _ fun j _ => continuous_const.mul ?_)
  exact (continuous_pp.comp (continuous_id.sub continuous_const)).sub
    (continuous_pp.comp (continuous_id.sub continuous_const))

/-- value of the interpolant on the cell `[m/K, (m+1)/K]` -/
lemma kN_eval (g : ℝ → ℝ) (N m : ℕ) (hm : m ≤ N) {x : ℝ}
    (h1 : (m:ℝ)/gK N ≤ x) (h2 : x ≤ ((m:ℝ)+1)/gK N) :
    kN g N x = g ((m:ℝ)/gK N) + gK N * (x - (m:ℝ)/gK N) *
      (g (((m:ℝ)+1)/gK N) - g ((m:ℝ)/gK N)) := by
  have hK := gK_pos N
  set K := gK N with hKdef
  set T : ℕ → ℝ := fun j => slope g N j * (pp (x - (j:ℝ)/K) - pp (x - ((j:ℝ)+1)/K)) with hT
  have below : ∀ L, L ≤ m → ∑ j ∈ Finset.range L, T j = g ((L:ℝ)/K) - g 0 := by
    intro L
    induction L with
    | zero => intro _; simp
    | succ L ih =>
      intro hL
      rw [Finset.sum_range_succ, ih (by omega)]
      have hLm : ((L:ℝ)+1) ≤ (m:ℝ) := by exact_mod_cast hL
      have hx1 : ((L:ℝ)+1)/K ≤ x :=
        le_trans (div_le_div_of_nonneg_right hLm hK.le) h1
      have hx0 : (L:ℝ)/K ≤ ((L:ℝ)+1)/K := div_le_div_of_nonneg_right (by linarith) hK.le
      have p1 : pp (x - (L:ℝ)/K) = x - (L:ℝ)/K := pp_of_nonneg (by linarith)
      have p2 : pp (x - ((L:ℝ)+1)/K) = x - ((L:ℝ)+1)/K := pp_of_nonneg (by linarith)
      have hd : K * ((x - (L:ℝ)/K) - (x - ((L:ℝ)+1)/K)) = 1 := by field_simp; ring
      simp only [hT, slope, p1, p2]
      push_cast
      linear_combination (g (((L:ℝ)+1)/K) - g ((L:ℝ)/K)) * hd
  have atm : ∑ j ∈ Finset.range (m+1), T j =
      g ((m:ℝ)/K) - g 0 + K * (x - (m:ℝ)/K) * (g (((m:ℝ)+1)/K) - g ((m:ℝ)/K)) := by
    rw [Finset.sum_range_succ, below m le_rfl]
    have p1 : pp (x - (m:ℝ)/K) = x - (m:ℝ)/K := pp_of_nonneg (by linarith)
    have p2 : pp (x - ((m:ℝ)+1)/K) = 0 := pp_of_nonpos (by linarith)
    simp only [hT, slope, p1, p2]
    ring
  have above : ∀ k, ∑ j ∈ Finset.range (m+1+k), T j = ∑ j ∈ Finset.range (m+1), T j := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← add_assoc, Finset.sum_range_succ, ih]
      have hk1 : ((m:ℝ)+1)/K ≤ ((((m+1+k : ℕ)) : ℝ))/K := by
        apply div_le_div_of_nonneg_right _ hK.le; push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      have hk2 : ((((m+1+k : ℕ)) : ℝ))/K ≤ ((((m+1+k : ℕ)) : ℝ) + 1)/K :=
        div_le_div_of_nonneg_right (by linarith) hK.le
      have p1 : pp (x - (((m+1+k : ℕ)) : ℝ)/K) = 0 := pp_of_nonpos (by linarith)
      have p2 : pp (x - ((((m+1+k : ℕ)) : ℝ) + 1)/K) = 0 := pp_of_nonpos (by linarith)
      simp only [hT, p1, p2, sub_zero, mul_zero, add_zero]
  have hN : N + 1 = m + 1 + (N - m) := by omega
  unfold kN
  show g 0 + ∑ j ∈ Finset.range (N+1), T j = _
  rw [hN, above, atm]
  ring

/-- every point of `[0,1]` lies in some grid cell -/
lemma locate (N : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    ∃ m : ℕ, m ≤ N ∧ (m:ℝ)/gK N ≤ y ∧ y ≤ ((m:ℝ)+1)/gK N := by
  have hK := gK_pos N
  rcases eq_or_lt_of_le hy.2 with h | h
  · refine ⟨N, le_rfl, ?_, ?_⟩
    · rw [h, div_le_one hK]; unfold gK; linarith
    · rw [h, show ((N:ℝ)+1)/gK N = 1 from div_self hK.ne']
  · have hyK : 0 ≤ y * gK N := mul_nonneg hy.1 hK.le
    refine ⟨⌊y * gK N⌋₊, ?_, ?_, ?_⟩
    · have h1 : ((⌊y * gK N⌋₊ : ℕ) : ℝ) < (N:ℝ) + 1 := by
        calc ((⌊y * gK N⌋₊ : ℕ) : ℝ) ≤ y * gK N := Nat.floor_le hyK
          _ < 1 * gK N := mul_lt_mul_of_pos_right h hK
          _ = (N:ℝ) + 1 := by unfold gK; ring
      have : ⌊y * gK N⌋₊ < N + 1 := by exact_mod_cast h1
      omega
    · rw [div_le_iff₀ hK]; exact Nat.floor_le hyK
    · rw [le_div_iff₀ hK]; exact (Nat.lt_floor_add_one _).le

lemma grid_mem (N : ℕ) {m : ℕ} (hm : m ≤ N) :
    (m:ℝ)/gK N ∈ Icc (0:ℝ) 1 ∧ ((m:ℝ)+1)/gK N ∈ Icc (0:ℝ) 1 := by
  have hK := gK_pos N
  have hmN : (m:ℝ) ≤ N := by exact_mod_cast hm
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · rw [div_le_one hK]; unfold gK; linarith
  · rw [div_le_one hK]; unfold gK; linarith

/-- a function concave on `[0,1]` is bounded there -/
lemma concave_bound {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) :
    ∀ x ∈ Icc (0:ℝ) 1, |g x| ≤ 2 * |g (1/2)| + |g 0| + |g 1| := by
  have lower : ∀ x ∈ Icc (0:ℝ) 1, -(|g 0| + |g 1|) ≤ g x := by
    intro x hx
    have h := hg.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (sub_nonneg.2 hx.2) hx.1 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
    have a0 := neg_abs_le (g 0); have a1 := neg_abs_le (g 1)
    nlinarith [mul_nonneg (sub_nonneg.2 hx.2) (by linarith : 0 ≤ g 0 + |g 0|),
      mul_nonneg hx.1 (by linarith : 0 ≤ g 1 + |g 1|), mul_nonneg hx.1 (abs_nonneg (g 0)),
      mul_nonneg (sub_nonneg.2 hx.2) (abs_nonneg (g 1))]
  intro x hx
  have hx' : 1 - x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := hg.2 hx hx' (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1/2 * x + 1/2 * (1 - x) = (1/2 : ℝ) by ring] at h
  have l1 := lower x hx; have l2 := lower (1 - x) hx'
  have a := le_abs_self (g (1/2))
  have a' := abs_nonneg (g (1/2))
  rw [abs_le]; constructor <;> linarith

/-- the interpolant stays within the bound of `g` -/
lemma kN_bound {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) (N : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    |kN g N y| ≤ 2 * |g (1/2)| + |g 0| + |g 1| := by
  obtain ⟨m, hm, h1, h2⟩ := locate N hy
  have hK := gK_pos N
  rw [kN_eval g N m hm h1 h2]
  obtain ⟨gm0, gm1⟩ := grid_mem N hm
  set θ := gK N * (y - (m:ℝ)/gK N)
  have hθ0 : 0 ≤ θ := mul_nonneg hK.le (by linarith)
  have hθ1 : θ ≤ 1 := by
    have : y - (m:ℝ)/gK N ≤ 1/gK N := by
      have : ((m:ℝ)+1)/gK N = (m:ℝ)/gK N + 1/gK N := by ring
      linarith
    calc θ ≤ gK N * (1/gK N) := mul_le_mul_of_nonneg_left this hK.le
      _ = 1 := by field_simp
  have b0 := concave_bound hg _ gm0; have b1 := concave_bound hg _ gm1
  set B := 2 * |g (1/2)| + |g 0| + |g 1|
  have e : g ((m:ℝ)/gK N) + θ * (g (((m:ℝ)+1)/gK N) - g ((m:ℝ)/gK N)) =
      (1 - θ) * g ((m:ℝ)/gK N) + θ * g (((m:ℝ)+1)/gK N) := by ring
  rw [e]
  rw [abs_le] at b0 b1 ⊢
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hθ1) hθ0]

/-- the interpolants converge to `g` on `[0,1]` -/
lemma kN_tendsto {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun N => kN g N x) atTop (𝓝 (g x)) := by
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · -- x = 0: the interpolant is exact
    subst h0
    refine tendsto_const_nhds.congr (fun N => ?_)
    rw [kN_eval g N 0 (Nat.zero_le _) (by simp) (by simp; exact (gK_pos N).le)]
    simp
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · -- x = 1: exact as well
    subst h1
    refine tendsto_const_nhds.congr (fun N => ?_)
    have hK := gK_pos N
    have e1 : ((N:ℝ)+1)/gK N = 1 := div_self hK.ne'
    rw [kN_eval g N N le_rfl (by rw [div_le_one hK]; unfold gK; linarith) (by rw [e1])]
    rw [e1]
    have : gK N * (1 - (N:ℝ)/gK N) = 1 := by field_simp; unfold gK; ring
    rw [this]; ring
  -- interior point: continuity
  have hc : ContinuousAt g x := by
    have := hg.continuousOn_interior
    rw [interior_Icc] at this
    exact this.continuousAt (Ioo_mem_nhds h0 h1)
  rw [Metric.continuousAt_iff] at hc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := hc (ε/3) (by linarith)
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hδ
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨m, hm, ha, hb⟩ := locate N hx
  have hK := gK_pos N
  have hsmall : 1/gK N < δ := by
    refine lt_of_le_of_lt ?_ hN0
    apply one_div_le_one_div_of_le (by positivity)
    unfold gK; have : (N0:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hstep : ((m:ℝ)+1)/gK N = (m:ℝ)/gK N + 1/gK N := by ring
  have d1 : dist ((m:ℝ)/gK N) x < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have d2 : dist (((m:ℝ)+1)/gK N) x < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have c1 := hcont d1; have c2 := hcont d2
  rw [Real.dist_eq] at c1 c2 ⊢
  rw [kN_eval g N m hm ha hb]
  set θ := gK N * (x - (m:ℝ)/gK N)
  have hθ0 : 0 ≤ θ := mul_nonneg hK.le (by linarith)
  have hθ1 : θ ≤ 1 := by
    have : x - (m:ℝ)/gK N ≤ 1/gK N := by linarith
    calc θ ≤ gK N * (1/gK N) := mul_le_mul_of_nonneg_left this hK.le
      _ = 1 := by field_simp
  rw [abs_lt] at c1 c2 ⊢
  constructor <;> nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hθ1)]

/-- Abel summation -/
lemma abel (c e : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N+1), c j * (e j - e (j+1)) =
      c 0 * e 0 - c N * e (N+1) + ∑ j ∈ Finset.range N, (c (j+1) - c j) * e (j+1) := by
  induction N with
  | zero => simp; ring
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

/-- slopes of a concave function on consecutive grid cells decrease -/
lemma slope_anti {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) (N j : ℕ) (hj : j + 1 ≤ N) :
    slope g N (j+1) ≤ slope g N j := by
  have hK := gK_pos N
  obtain ⟨m0, _⟩ := grid_mem N (show j ≤ N by omega)
  obtain ⟨_, m2⟩ := grid_mem N (show j + 1 ≤ N from hj)
  have h := hg.2 m0 m2 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1/2 * ((j:ℝ)/gK N) + 1/2 * ((((j+1 : ℕ) : ℝ) + 1)/gK N) = ((j:ℝ)+1)/gK N := by
    push_cast; field_simp; ring
  rw [e] at h
  unfold slope
  push_cast at h ⊢
  have hd : g (((j:ℝ)+1+1)/gK N) - g (((j:ℝ)+1)/gK N) ≤
      g (((j:ℝ)+1)/gK N) - g ((j:ℝ)/gK N) := by linarith
  exact mul_le_mul_of_nonneg_left hd hK.le

section main
variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]

lemma integrable_bdd {f : X → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

lemma pp_bound {ψ : X → ℝ} (hψ01 : ∀ x, ψ x ∈ Icc (0:ℝ) 1) (t : ℝ) (x : X) :
    |pp (ψ x - t)| ≤ 1 + |t| := by
  rw [abs_of_nonneg (pp_nonneg _)]
  unfold pp
  have h01 := hψ01 x
  apply max_le _ (by positivity)
  linarith [neg_le_abs t, h01.2]

lemma integrable_pp {ψ : X → ℝ} (hψ : Measurable ψ) (hψ01 : ∀ x, ψ x ∈ Icc (0:ℝ) 1) (t : ℝ) :
    Integrable (fun x => pp (ψ x - t)) ν :=
  integrable_bdd ν ((continuous_pp.measurable).comp (hψ.sub measurable_const)) _ (pp_bound hψ01 t)

/-- `∫ kN g N ∘ ψ` in terms of stop-loss integrals -/
lemma integral_kN (g : ℝ → ℝ) (N : ℕ) {ψ : X → ℝ} (hψ : Measurable ψ)
    (hψ01 : ∀ x, ψ x ∈ Icc (0:ℝ) 1) :
    ∫ x, kN g N (ψ x) ∂ν = g 0 * ν.real univ + ∑ j ∈ Finset.range (N+1),
      slope g N j * ((∫ x, pp (ψ x - (j:ℝ)/gK N) ∂ν) - ∫ x, pp (ψ x - ((j:ℝ)+1)/gK N) ∂ν) := by
  unfold kN
  rw [integral_add (integrable_const _), integral_const, integral_finsetSum]
  · congr 1
    · simp [smul_eq_mul, mul_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_sub (integrable_pp ν hψ hψ01 _) (integrable_pp ν hψ hψ01 _)]
  · intro j _
    exact ((integrable_pp ν hψ hψ01 _).sub (integrable_pp ν hψ hψ01 _)).const_mul _
  · exact integrable_finsetSum _ fun j _ =>
      ((integrable_pp ν hψ hψ01 _).sub (integrable_pp ν hψ hψ01 _)).const_mul _

/-- the interpolant inequality -/
lemma kN_ineq {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) (N : ℕ) {ψ S : X → ℝ}
    (hψ : Measurable ψ) (hS : Measurable S)
    (hψ01 : ∀ x, ψ x ∈ Icc (0:ℝ) 1) (hS01 : ∀ x, S x ∈ Icc (0:ℝ) 1)
    (hmean : ∫ x, ψ x ∂ν = ∫ x, S x ∂ν)
    (hsl : ∀ t ∈ Icc (0:ℝ) 1, ∫ x, pp (ψ x - t) ∂ν ≤ ∫ x, pp (S x - t) ∂ν) :
    ∫ x, kN g N (S x) ∂ν ≤ ∫ x, kN g N (ψ x) ∂ν := by
  rw [integral_kN ν g N hψ hψ01, integral_kN ν g N hS hS01]
  set e : ℕ → ℝ := fun j => (∫ x, pp (ψ x - (j:ℝ)/gK N) ∂ν) - ∫ x, pp (S x - (j:ℝ)/gK N) ∂ν
    with he
  have key : (∑ j ∈ Finset.range (N+1), slope g N j *
        ((∫ x, pp (ψ x - (j:ℝ)/gK N) ∂ν) - ∫ x, pp (ψ x - ((j:ℝ)+1)/gK N) ∂ν)) -
      (∑ j ∈ Finset.range (N+1), slope g N j *
        ((∫ x, pp (S x - (j:ℝ)/gK N) ∂ν) - ∫ x, pp (S x - ((j:ℝ)+1)/gK N) ∂ν)) =
      ∑ j ∈ Finset.range (N+1), slope g N j * (e j - e (j+1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [he]; push_cast; ring
  have e0 : e 0 = 0 := by
    simp only [he, Nat.cast_zero, zero_div, sub_zero]
    have h1 : ∀ x, pp (ψ x) = ψ x := fun x => pp_of_nonneg (hψ01 x).1
    have h2 : ∀ x, pp (S x) = S x := fun x => pp_of_nonneg (hS01 x).1
    simp only [h1, h2, hmean, sub_self]
  have eN : e (N+1) = 0 := by
    have h1 : ((((N+1 : ℕ)) : ℝ))/gK N = 1 := by push_cast; exact div_self (gK_pos N).ne'
    simp only [he, h1]
    have a1 : ∀ x, pp (ψ x - 1) = 0 := fun x => pp_of_nonpos (by linarith [(hψ01 x).2])
    have a2 : ∀ x, pp (S x - 1) = 0 := fun x => pp_of_nonpos (by linarith [(hS01 x).2])
    simp [a1, a2]
  have ab := abel (slope g N) e N
  rw [e0, eN, mul_zero, mul_zero, sub_zero, zero_add] at ab
  have hpos : 0 ≤ ∑ j ∈ Finset.range N, (slope g N (j+1) - slope g N j) * e (j+1) := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hjN : j + 1 ≤ N := by have := Finset.mem_range.1 hj; omega
    have h1 : slope g N (j+1) - slope g N j ≤ 0 := by linarith [slope_anti hg N j hjN]
    have h2 : e (j+1) ≤ 0 := by
      simp only [he]
      obtain ⟨gm, _⟩ := grid_mem N (show j + 1 ≤ N from hjN)
      linarith [hsl _ gm]
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  linarith

/-- **Majorisation inequality** (stop-loss form). -/
theorem concave_major {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g) {ψ S : X → ℝ}
    (hψ : Measurable ψ) (hS : Measurable S)
    (hψ01 : ∀ x, ψ x ∈ Icc (0:ℝ) 1) (hS01 : ∀ x, S x ∈ Icc (0:ℝ) 1)
    (hmean : ∫ x, ψ x ∂ν = ∫ x, S x ∂ν)
    (hsl : ∀ t ∈ Icc (0:ℝ) 1, ∫ x, pp (ψ x - t) ∂ν ≤ ∫ x, pp (S x - t) ∂ν) :
    Integrable (fun x => g (ψ x)) ν ∧ Integrable (fun x => g (S x)) ν ∧
      ∫ x, g (S x) ∂ν ≤ ∫ x, g (ψ x) ∂ν := by
  set B := 2 * |g (1/2)| + |g 0| + |g 1|
  have meas : ∀ {φ : X → ℝ}, Measurable φ → ∀ N, AEStronglyMeasurable (fun x => kN g N (φ x)) ν :=
    fun hφ N => ((continuous_kN g N).measurable.comp hφ).aestronglyMeasurable
  have lim : ∀ {φ : X → ℝ}, (∀ x, φ x ∈ Icc (0:ℝ) 1) →
      ∀ᵐ x ∂ν, Tendsto (fun N => kN g N (φ x)) atTop (𝓝 (g (φ x))) :=
    fun hφ01 => Eventually.of_forall fun x => kN_tendsto hg (hφ01 x)
  have integ : ∀ {φ : X → ℝ}, Measurable φ → (∀ x, φ x ∈ Icc (0:ℝ) 1) →
      Integrable (fun x => g (φ x)) ν := fun hφ hφ01 =>
    Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop (meas hφ) (lim hφ01)) B
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact concave_bound hg _ (hφ01 x))
  have conv : ∀ {φ : X → ℝ}, Measurable φ → (∀ x, φ x ∈ Icc (0:ℝ) 1) →
      Tendsto (fun N => ∫ x, kN g N (φ x) ∂ν) atTop (𝓝 (∫ x, g (φ x) ∂ν)) := fun hφ hφ01 =>
    tendsto_integral_of_dominated_convergence (fun _ => B) (meas hφ) (integrable_const B)
      (fun N => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact kN_bound hg N (hφ01 x)) (lim hφ01)
  exact ⟨integ hψ hψ01, integ hS hS01, le_of_tendsto_of_tendsto' (conv hS hS01) (conv hψ hψ01)
    (fun N => kN_ineq ν hg N hψ hS hψ01 hS01 hmean hsl)⟩

end main

end StackMajor

#print axioms StackMajor.concave_major
