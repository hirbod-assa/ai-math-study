/-
ins:prop:B56 (b): existence of a mean-field equilibrium.

Route (faithful to the proof's fixed-point argument, without an infinite-dimensional fixed-point
theorem): for the grid of mesh M/n the contracts are piecewise linear with slopes d ∈ [0,1]^n;
Kakutani's theorem in finite dimension (external, lead-built: harfe/fixed-point-theorems-lean4,
`kakutani_fixed_point`) gives a grid equilibrium, because the mean-field cost is jointly continuous
and affine in the own contract.  The grid equilibria lie in the set of normalised admissible
contracts, which is compact for the product (pointwise) topology (Tychonoff); a cluster point is a
mean-field equilibrium, since on admissible contracts pointwise closeness at finitely many grid
points gives uniform closeness (1-Lipschitz), every admissible deviation is uniformly approximated
by its grid interpolation, and the mean-field cost is jointly Lipschitz for the sup distance.
-/
import B56Base
import FixedPointTheorems.kakutani

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace InsB56

/-! ## A Nash/Ky Fan lemma from Kakutani's theorem -/

theorem exists_nash_fd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (s : Set V) (hcvx : Convex ℝ s) (hcpt : IsCompact s)
    (hne : s.Nonempty) (G : V × V → ℝ) (hG : Continuous G)
    (hconv : ∀ d ∈ s, ∀ e1 ∈ s, ∀ e2 ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        G (d, t • e1 + (1 - t) • e2) ≤ t * G (d, e1) + (1 - t) * G (d, e2)) :
    ∃ d ∈ s, ∀ e ∈ s, G (d, d) ≤ G (d, e) := by
  let F : s → Set V := fun d => {e | e ∈ s ∧ ∀ e' ∈ s, G (d.1, e) ≤ G (d.1, e')}
  have hcg : closedGraph F := by
    unfold closedGraph
    have he : {z : s × V | z.2 ∈ F z.1} = {z : s × V | z.2 ∈ s} ∩
        ⋂ e' ∈ s, {z : s × V | G (z.1.1, z.2) ≤ G (z.1.1, e')} := by
      ext z
      simp only [F, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [he]
    refine IsClosed.inter (hcpt.isClosed.preimage continuous_snd)
      (isClosed_biInter fun e' _ => isClosed_le ?_ ?_)
    · exact hG.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    · exact hG.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
  have hval : ∀ d : s, F d ⊆ s ∧ Convex ℝ (F d) ∧ (F d).Nonempty := by
    intro d
    refine ⟨fun e he => he.1, ?_, ?_⟩
    · intro x hx y hy p q hp hq hpq
      refine ⟨hcvx hx.1 hy.1 hp hq hpq, fun e' he' => ?_⟩
      have hq' : q = 1 - p := by linarith
      subst hq'
      have h0 := hconv d.1 d.2 x hx.1 y hy.1 p hp (by linarith)
      have h1 := mul_le_mul_of_nonneg_left (hx.2 e' he') hp
      have h2 := mul_le_mul_of_nonneg_left (hy.2 e' he') hq
      linarith
    · obtain ⟨e, he, hmin⟩ := hcpt.exists_isMinOn hne (f := fun e => G (d.1, e))
        (hG.comp (continuous_const.prodMk continuous_id)).continuousOn
      exact ⟨e, he, fun e' he' => isMinOn_iff.1 hmin e' he'⟩
  obtain ⟨d, hd⟩ := kakutani_fixed_point s hcvx hcpt hne F hcg hval
  exact ⟨d.1, d.2, fun e he => hd.2 e he⟩

/-! ## Piecewise linear contracts on a grid -/

/-- the `k`-th segment of length `δ`: `clamp(x - kδ, 0, δ)` -/
noncomputable def seg (δ : ℝ) (k : ℕ) (x : ℝ) : ℝ := max 0 (min (x - k * δ) δ)

noncomputable def c01 (t : ℝ) : ℝ := max 0 (min t 1)

/-- the box of slopes -/
def box (n : ℕ) : Set (Fin n → ℝ) := Set.pi univ fun _ => Icc (0:ℝ) 1

/-- piecewise linear contract with slopes `c01 (d k)` on the cells of the grid of mesh `M/n` -/
noncomputable def Ipl (n : ℕ) (M : ℝ) (d : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin n, c01 (d k) * seg (M / n) k x

lemma seg_nonneg (δ : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ seg δ k x := le_max_left _ _

lemma seg_mono (δ : ℝ) (k : ℕ) : Monotone (seg δ k) := fun x y h =>
  max_le_max le_rfl (min_le_min (by linarith) le_rfl)

lemma seg_zero {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) : seg δ k 0 = 0 := by
  unfold seg
  have : 0 ≤ (k:ℝ) * δ := by positivity
  exact max_eq_left ((min_le_left _ _).trans (by linarith))

lemma seg_sum_range {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, seg δ k x = max 0 (min x (m * δ)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
            exact (max_eq_left (min_le_right _ _)).symm
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have e : ((m + 1 : ℕ) : ℝ) * δ = m * δ + δ := by push_cast; ring
    rw [e]
    unfold seg
    have hA : 0 ≤ (m:ℝ) * δ := by positivity
    generalize (m:ℝ) * δ = A at hA ⊢
    simp only [max_def, min_def]
    split_ifs <;> linarith

lemma seg_sum {n : ℕ} (hn : n ≠ 0) {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    ∑ k : Fin n, seg (M / n) k x = cl M x := by
  rw [Fin.sum_univ_eq_sum_range (fun k => seg (M / n) k x) n,
    seg_sum_range (div_nonneg hM (Nat.cast_nonneg n)) x n]
  have : (n:ℝ) * (M / n) = M := by
    field_simp
  rw [this]; rfl

lemma seg_clamp {δ M : ℝ} (hδ : 0 ≤ δ) {k : ℕ} (hk : (k + 1) * δ ≤ M) (x : ℝ) :
    seg δ k (cl M x) = seg δ k x := by
  unfold seg cl
  have hA : 0 ≤ (k:ℝ) * δ := by positivity
  have hB : (k:ℝ) * δ + δ ≤ M := by linarith
  generalize (k:ℝ) * δ = A at hA hB ⊢
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma c01_mem (t : ℝ) : c01 t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma c01_of_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : c01 t = t := by
  unfold c01; rw [min_eq_left ht.2, max_eq_right ht.1]

lemma c01_lip (s t : ℝ) : |c01 s - c01 t| ≤ |s - t| := by
  unfold c01
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))

variable {M : ℝ}

lemma Ipl_nadm {n : ℕ} (hn : n ≠ 0) (hM : 0 ≤ M) (d : Fin n → ℝ) : NAdm M (Ipl n M d) where
  zero := by
    unfold Ipl
    simp only [seg_zero (div_nonneg hM (Nat.cast_nonneg n)), mul_zero, Finset.sum_const_zero]
  mono := fun x y hxy => Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (seg_mono _ _ hxy) (c01_mem _).1
  lip := fun x y hxy => by
    have e : Ipl n M d y - Ipl n M d x
        = ∑ k : Fin n, c01 (d k) * (seg (M / n) k y - seg (M / n) k x) := by
      unfold Ipl; rw [← Finset.sum_sub_distrib]; congr 1; funext k; ring
    have b : ∑ k : Fin n, c01 (d k) * (seg (M / n) k y - seg (M / n) k x)
        ≤ ∑ k : Fin n, (seg (M / n) k y - seg (M / n) k x) := Finset.sum_le_sum fun k _ => by
      have h1 := sub_nonneg.2 (seg_mono (M / n) k hxy)
      have h2 := mul_le_mul_of_nonneg_right (c01_mem (d k)).2 h1
      linarith
    rw [Finset.sum_sub_distrib, seg_sum hn hM, seg_sum hn hM] at b
    linarith [cl_lip M hxy]
  clamp := fun x => by
    unfold Ipl
    refine Finset.sum_congr rfl fun k _ => ?_
    have hδ : 0 ≤ M / n := div_nonneg hM (Nat.cast_nonneg n)
    have hk : ((k:ℕ) + 1 : ℝ) * (M / n) ≤ M := by
      have hk' : ((k:ℕ) + 1 : ℝ) ≤ n := by exact_mod_cast k.isLt
      have hnpos : (0:ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      calc ((k:ℕ) + 1 : ℝ) * (M / n) ≤ n * (M / n) := mul_le_mul_of_nonneg_right hk' hδ
        _ = M := by field_simp
    rw [seg_clamp hδ hk x]

lemma Ipl_comb {n : ℕ} {d e : Fin n → ℝ} (hd : d ∈ box n) (he : e ∈ box n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Ipl n M (t • d + (1 - t) • e) = fun x => t * Ipl n M d x + (1 - t) * Ipl n M e x := by
  funext x
  unfold Ipl
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hdk := hd k (mem_univ k)
  have hek := he k (mem_univ k)
  have hmem : (t • d + (1 - t) • e) k ∈ Icc (0:ℝ) 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · have := mul_nonneg ht0 hdk.1; have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) hek.1
      linarith
    · have := mul_le_mul_of_nonneg_left hdk.2 ht0
      have := mul_le_mul_of_nonneg_left hek.2 (by linarith : (0:ℝ) ≤ 1 - t)
      linarith
  rw [c01_of_mem hmem, c01_of_mem hdk, c01_of_mem hek]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Ipl_dist {n : ℕ} (hn : n ≠ 0) (hM : 0 ≤ M) (d e : Fin n → ℝ) (x : ℝ) :
    |Ipl n M d x - Ipl n M e x| ≤ M * dist d e := by
  unfold Ipl
  rw [← Finset.sum_sub_distrib]
  calc |∑ k : Fin n, (c01 (d k) * seg (M / n) k x - c01 (e k) * seg (M / n) k x)|
      ≤ ∑ k : Fin n, |c01 (d k) * seg (M / n) k x - c01 (e k) * seg (M / n) k x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, dist d e * seg (M / n) k x := Finset.sum_le_sum fun k _ => by
        rw [← sub_mul, abs_mul, abs_of_nonneg (seg_nonneg _ _ _)]
        refine mul_le_mul_of_nonneg_right ((c01_lip _ _).trans ?_) (seg_nonneg _ _ _)
        rw [← Real.dist_eq]; exact dist_le_pi_dist d e k
    _ = dist d e * cl M x := by rw [← Finset.mul_sum, seg_sum hn hM]
    _ ≤ dist d e * M := mul_le_mul_of_nonneg_left (cl_mem hM x).2 dist_nonneg
    _ = M * dist d e := mul_comm _ _

/-! ## The grid game -/

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma grid_cont {f : ℝ → ℝ} (hf : IsDist f) (hM : 0 ≤ M) {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a)
    {X : Ω → ℝ} (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M) {n : ℕ} (hn : n ≠ 0) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      costMF μ f M ρ a X (Ipl n M p.1) (Ipl n M p.2)) := by
  have hL := Lc_nonneg hM hρ ha
  apply LipschitzWith.continuous (K := Real.toNNReal (2 * Lc M ρ a * M))
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have h1 : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h2 : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  have := costMF_lip μ hf hM hρ ha hX hXM (Ipl_nadm hn hM p.1) (Ipl_nadm hn hM q.1)
    (Ipl_nadm hn hM p.2) (Ipl_nadm hn hM q.2) (δ1 := M * dist p.1 q.1) (δ2 := M * dist p.2 q.2)
    (by positivity) (by positivity) (fun x _ => Ipl_dist hn hM _ _ x)
    (fun x _ => Ipl_dist hn hM _ _ x)
  have h3 : M * dist p.1 q.1 + M * dist p.2 q.2 ≤ 2 * M * dist p q := by nlinarith
  calc _ ≤ Lc M ρ a * (M * dist p.1 q.1 + M * dist p.2 q.2) := this
    _ ≤ Lc M ρ a * (2 * M * dist p q) := mul_le_mul_of_nonneg_left h3 hL
    _ = 2 * Lc M ρ a * M * dist p q := by ring

lemma grid_eq {f : ℝ → ℝ} (hf : IsDist f) (hM : 0 ≤ M) {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a)
    {X : Ω → ℝ} (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M) {n : ℕ} (hn : n ≠ 0) :
    ∃ d ∈ box n, ∀ e ∈ box n, costMF μ f M ρ a X (Ipl n M d) (Ipl n M d)
      ≤ costMF μ f M ρ a X (Ipl n M d) (Ipl n M e) := by
  have hbc : Convex ℝ (box n) := convex_pi fun _ _ => convex_Icc 0 1
  have hbk : IsCompact (box n) := isCompact_univ_pi fun _ => isCompact_Icc
  have hbn : (box n).Nonempty := ⟨0, fun k _ => ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨d, hd, h⟩ := exists_nash_fd (box n) hbc hbk hbn _
    (grid_cont μ hf hM hρ ha hX hXM hn) (fun d hd e1 he1 e2 he2 t ht0 ht1 => by
      simp only
      rw [Ipl_comb he1 he2 ht0 ht1, costMF_affine μ hf hM hρ ha hX hXM (Ipl_nadm hn hM d)
        (Ipl_nadm hn hM e1) (Ipl_nadm hn hM e2) ht0 ht1])
  exact ⟨d, hd, h⟩

/-! ## Interpolation of an admissible contract on the grid -/

/-- slopes of the grid interpolation -/
noncomputable def slope (n : ℕ) (M : ℝ) (I : ℝ → ℝ) (k : ℕ) : ℝ :=
  (I ((k + 1) * (M / n)) - I (k * (M / n))) / (M / n)

noncomputable def interp (n : ℕ) (M : ℝ) (I : ℝ → ℝ) : Fin n → ℝ := fun k => slope n M I k

lemma slope_mem {n : ℕ} (hn : n ≠ 0) (hM : 0 < M) {I : ℝ → ℝ} (hI : NAdm M I) (k : ℕ) :
    slope n M I k ∈ Icc (0:ℝ) 1 := by
  have hδ : 0 < M / n := div_pos hM (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  have hle : (k:ℝ) * (M / n) ≤ (k + 1) * (M / n) := by nlinarith
  unfold slope
  constructor
  · exact div_nonneg (sub_nonneg.2 (hI.mono hle)) hδ.le
  · rw [div_le_one hδ]
    have := hI.lip _ _ hle
    linarith

lemma interp_mem {n : ℕ} (hn : n ≠ 0) (hM : 0 < M) {I : ℝ → ℝ} (hI : NAdm M I) :
    interp n M I ∈ box n := fun k _ => slope_mem hn hM hI k

lemma Ipl_interp_grid {n : ℕ} (hn : n ≠ 0) (hM : 0 < M) {I : ℝ → ℝ} (hI : NAdm M I) {j : ℕ}
    (hj : j ≤ n) : Ipl n M (interp n M I) (j * (M / n)) = I (j * (M / n)) := by
  have hδ : 0 < M / n := div_pos hM (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  unfold Ipl interp
  rw [Fin.sum_univ_eq_sum_range (fun k => c01 (slope n M I k) * seg (M / n) k (j * (M / n))) n,
    ← Finset.sum_range_add_sum_Ico _ hj]
  have hz : ∑ k ∈ Finset.Ico j n, c01 (slope n M I k) * seg (M / n) k (j * (M / n)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hjk : (j:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
    have : seg (M / n) k (j * (M / n)) = 0 := by
      unfold seg
      refine max_eq_left ((min_le_left _ _).trans ?_)
      nlinarith
    rw [this, mul_zero]
  rw [hz, add_zero]
  have hr : ∀ k ∈ Finset.range j, c01 (slope n M I k) * seg (M / n) k (j * (M / n))
      = I (((k + 1 : ℕ) : ℝ) * (M / n)) - I ((k : ℕ) * (M / n)) := by
    intro k hk
    have hkj : (k:ℝ) + 1 ≤ j := by exact_mod_cast (Finset.mem_range.1 hk)
    have hs : seg (M / n) k (j * (M / n)) = M / n := by
      unfold seg
      rw [min_eq_right (by nlinarith), max_eq_right hδ.le]
    rw [hs, c01_of_mem (slope_mem hn hM hI k)]
    unfold slope
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hr, Finset.sum_range_sub (fun k : ℕ => I ((k : ℝ) * (M / n))) j]
  simp only [Nat.cast_zero, zero_mul, hI.zero, sub_zero]

lemma near_grid {n : ℕ} (hn : n ≠ 0) (hM : 0 < M) {x : ℝ} (hx : x ∈ Icc 0 M) :
    ∃ j : ℕ, j ≤ n ∧ |x - j * (M / n)| ≤ M / n := by
  have hδ : 0 < M / n := div_pos hM (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  refine ⟨⌊x / (M / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hδ]
    have : (n:ℝ) * (M / n) = M := by field_simp
    linarith [hx.2]
  · have h1 := Nat.floor_le (div_nonneg hx.1 hδ.le)
    have h2 := Nat.lt_floor_add_one (x / (M / n))
    rw [le_div_iff₀ hδ] at h1
    rw [div_lt_iff₀ hδ] at h2
    rw [abs_le]
    constructor <;> nlinarith

lemma interp_close {n : ℕ} (hn : n ≠ 0) (hM : 0 < M) {I : ℝ → ℝ} (hI : NAdm M I) {x : ℝ}
    (hx : x ∈ Icc 0 M) : |Ipl n M (interp n M I) x - I x| ≤ 2 * (M / n) := by
  obtain ⟨j, hj, hjx⟩ := near_grid hn hM hx
  have hP := Ipl_nadm hn hM.le (interp n M I)
  have e := Ipl_interp_grid hn hM hI hj
  have h1 := hP.abs_sub ((j:ℝ) * (M / n)) x
  have h2 := hI.abs_sub x ((j:ℝ) * (M / n))
  have h3 := abs_sub_le (Ipl n M (interp n M I) x) (Ipl n M (interp n M I) ((j:ℝ) * (M / n)))
    (I x)
  rw [e] at h1 h3
  rw [abs_sub_comm ((j:ℝ) * (M / n)) x] at h2
  linarith

/-! ## Compactness of the normalised admissible contracts (product topology) -/

def NSet (M : ℝ) : Set (ℝ → ℝ) := {I | NAdm M I}

lemma NSet_closed (M : ℝ) : IsClosed (NSet M) := by
  have e : NSet M = {I : ℝ → ℝ | I 0 = 0}
      ∩ (⋂ x : ℝ, ⋂ y : ℝ, ⋂ (_ : x ≤ y), {I : ℝ → ℝ | I x ≤ I y})
      ∩ (⋂ x : ℝ, ⋂ y : ℝ, ⋂ (_ : x ≤ y), {I : ℝ → ℝ | I y - I x ≤ y - x})
      ∩ (⋂ x : ℝ, {I : ℝ → ℝ | I x = I (cl M x)}) := by
    ext I
    simp only [NSet, mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · intro h; exact ⟨⟨⟨h.zero, fun x y hxy => h.mono hxy⟩, h.lip⟩, h.clamp⟩
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      exact ⟨h0, by intro x y hxy; exact h1 x y hxy, h2, h3⟩
  rw [e]
  refine (((isClosed_eq (continuous_apply 0) continuous_const).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply x) (continuous_apply y)
  · exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply y).sub (continuous_apply x)) continuous_const
  · exact isClosed_iInter fun x => isClosed_eq (continuous_apply x) (continuous_apply (cl M x))

lemma NSet_compact (hM : 0 ≤ M) : IsCompact (NSet M) :=
  (isCompact_univ_pi fun _ => isCompact_Icc (a := (0:ℝ)) (b := M)).of_isClosed_subset
    (NSet_closed M) (fun I hI x _ => ⟨NAdm.nonneg hI x, NAdm.le_M hM hI x⟩)

/-! ## Existence -/

/-- Existence of a mean-field equilibrium among normalised admissible contracts. -/
theorem exists_MFE_nadm {f : ℝ → ℝ} (hf : IsDist f) (hM : 0 < M) {ρ a : ℝ} (hρ : 0 ≤ ρ)
    (ha : 0 < a) {X : Ω → ℝ} (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M) :
    ∃ I, NAdm M I ∧ ∀ I', NAdm M I' → costMF μ f M ρ a X I I ≤ costMF μ f M ρ a X I I' := by
  have hM0 := hM.le
  have hgrid : ∀ n : ℕ, ∃ d ∈ box (n + 1), ∀ e ∈ box (n + 1),
      costMF μ f M ρ a X (Ipl (n + 1) M d) (Ipl (n + 1) M d)
        ≤ costMF μ f M ρ a X (Ipl (n + 1) M d) (Ipl (n + 1) M e) :=
    fun n => grid_eq μ hf hM0 hρ ha hX hXM (Nat.succ_ne_zero n)
  choose d hd hdeq using hgrid
  set u : ℕ → ℝ → ℝ := fun n => Ipl (n + 1) M (d n) with hudef
  have hu : ∀ n, NAdm M (u n) := fun n => Ipl_nadm (Nat.succ_ne_zero n) hM0 _
  obtain ⟨Is, hIs, hclu⟩ := (NSet_compact hM0).exists_mapClusterPt (f := atTop) (u := u) (by
    rw [le_principal_iff, mem_map]; exact Eventually.of_forall hu)
  have hIs' : NAdm M Is := hIs
  refine ⟨Is, hIs', fun I' hI' => ?_⟩
  set L := Lc M ρ a with hLdef
  have hL := Lc_nonneg hM0 hρ ha
  have key : ∀ ε > 0, costMF μ f M ρ a X Is Is ≤ costMF μ f M ρ a X Is I' + 11 * L * ε := by
    intro ε hε
    set m : ℕ := ⌈M / ε⌉₊ + 1 with hm
    have hm0 : m ≠ 0 := Nat.succ_ne_zero _
    have hmpos : (0:ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
    have hmε : M / m ≤ ε := by
      rw [div_le_iff₀ hmpos]
      have h1 := Nat.le_ceil (M / ε)
      have h2 : (⌈M / ε⌉₊ : ℝ) + 1 = m := by rw [hm]; push_cast; ring
      have h3 : M / ε ≤ m := by linarith
      rw [div_le_iff₀ hε] at h3
      linarith
    have hev : ∀ᶠ g in 𝓝 Is, ∀ j ∈ Finset.range (m + 1),
        |g (j * (M / m)) - Is (j * (M / m))| < ε := by
      rw [Filter.eventually_all_finset]
      intro j _
      have := ((continuous_apply (j * (M / m))).continuousAt (x := Is)).eventually
        (Metric.ball_mem_nhds (Is (j * (M / m))) hε)
      filter_upwards [this] with g hg
      rw [Real.dist_eq] at hg
      exact hg
    obtain ⟨n, hn, hun⟩ := (hclu.frequently hev).forall_exists_of_atTop ⌈M / ε⌉₊
    have hclose : ∀ x ∈ Icc 0 M, |Is x - u n x| ≤ 3 * ε := by
      intro x hx
      obtain ⟨j, hj, hjx⟩ := near_grid hm0 hM hx
      have h1 := (hu n).abs_sub ((j:ℝ) * (M / m)) x
      have h2 := hIs'.abs_sub x ((j:ℝ) * (M / m))
      have h3 := (hun j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).le
      have h4 := abs_sub_le (u n x) (u n ((j:ℝ) * (M / m))) (Is x)
      have h5 := abs_sub_le (u n ((j:ℝ) * (M / m))) (Is ((j:ℝ) * (M / m))) (Is x)
      rw [abs_sub_comm ((j:ℝ) * (M / m)) x] at h2
      rw [abs_sub_comm]
      linarith
    have hnpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
    have hδn : M / ((n + 1 : ℕ) : ℝ) ≤ ε := by
      rw [div_le_iff₀ hnpos]
      have h1 := Nat.le_ceil (M / ε)
      have h2 : (⌈M / ε⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : M / ε ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [div_le_iff₀ hε] at h3
      linarith
    set e := interp (n + 1) M I' with he
    have heb : e ∈ box (n + 1) := interp_mem (Nat.succ_ne_zero n) hM hI'
    have hJ := Ipl_nadm (Nat.succ_ne_zero n) hM0 e
    have hJclose : ∀ x ∈ Icc 0 M, |Ipl (n + 1) M e x - I' x| ≤ 2 * ε := fun x hx => by
      have := interp_close (Nat.succ_ne_zero n) hM hI' hx
      linarith
    have A1 := costMF_lip μ hf hM0 hρ ha hX hXM hIs' (hu n) hIs' (hu n) (by linarith)
      (by linarith) hclose hclose
    have A2 := hdeq n e heb
    have A3 := costMF_lip μ hf hM0 hρ ha hX hXM (hu n) hIs' hJ hI' (δ1 := 3 * ε) (δ2 := 2 * ε)
      (by linarith) (by linarith)
      (fun x hx => by rw [abs_sub_comm]; exact hclose x hx) hJclose
    rw [abs_le] at A1 A3
    have e1 : costMF μ f M ρ a X (u n) (u n)
        = costMF μ f M ρ a X (Ipl (n + 1) M (d n)) (Ipl (n + 1) M (d n)) := rfl
    have e2 : costMF μ f M ρ a X (u n) (Ipl (n + 1) M e)
        = costMF μ f M ρ a X (Ipl (n + 1) M (d n)) (Ipl (n + 1) M e) := rfl
    rw [← e1, ← e2] at A2
    nlinarith [A1.1, A1.2, A3.1, A3.2]
  by_contra hcon
  push_neg at hcon
  set g := costMF μ f M ρ a X Is Is - costMF μ f M ρ a X Is I' with hg
  have hgpos : 0 < g := by linarith
  have hk := key (g / (11 * L + 1)) (by positivity)
  have : 11 * L * (g / (11 * L + 1)) < g := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Existence of a mean-field equilibrium** (document's admissible contracts; any distortion). -/
theorem exists_MFE {f : ℝ → ℝ} (hf : IsDist f) (hM : 0 < M) {ρ a : ℝ} (hρ : 0 ≤ ρ)
    (ha : 0 < a) {X : Ω → ℝ} (hX : Measurable X) (hXM : ∀ ω, X ω ∈ Icc 0 M) :
    ∃ I, NAdm M I ∧ IsMFE μ f M ρ a X I := by
  obtain ⟨I, hI, h⟩ := exists_MFE_nadm μ hf hM hρ ha hX hXM
  refine ⟨I, hI, hI.adm, fun I' hI' => ?_⟩
  rw [costMF_nrm μ f ρ a hXM I I', hI.nrm_eq]
  exact h _ (hI'.nadm hM.le)

end InsB56

#print axioms InsB56.exists_MFE
