import amb_cones_rank

/-!
(a) Library for `amb:thm:cones` (ii) (statement in words: for the Choquet integral `CEU_v` of a
capacity on a finite state space, the revealed set is the convex hull of the marginal vectors, the
attitude index is constant on each open state-ranking cone iff `v` is convex or concave, and it is
`≡ 1` for convex, `≡ 0` for concave non-additive `v`).  This file proves the Choquet integral's
layer formula on a state-ranking cone (`choquet_rk`, `choquet_rk_dot`), that `CEU_v` is invariant
biseparable (`choquet_IB`), `CEU_v(1_A) = v(A)` (`choquet_one`), the revealed set
(`Cset_choquet`), the core property of marginal vectors (`core_sup`, `core_sub`), and
`CEU_v = min_C` for convex / `= max_C` for concave `v` (`convex_min`, `concave_max`).  The assembled
theorem is in `amb_thm_cones_ii.lean`.

(b) Definitions, against `APPROACH/claims/amb.tex`, "Common setting" and the paragraph before
`amb:thm:cones`:
* `choquet W X` is the document's Choquet integral
  `∫_0^∞ W(X>t) dt + ∫_{-∞}^0 (W(X>t) - W(S)) dt`; `upper X t = {X > t}`.  The definition and the
  lemmas `upper_anti`, `ii_indicator`, `ii_upper`, `integral_const_of_Ioo`, `choquet_eq_interval`
  are COPIED from `PROOF/LEAN2/amb/amb_prop_neo.lean` (namespace `LPF`), because that file cannot be
  imported together with `amb_thm_band` (it redefines `Amb.supp` etc.).
* `Capacity v`: `v ∅ = 0`, `v S = 1`, `A ⊆ B → v A ≤ v B` (the range `[0,1]` follows).
* An ordering of the `n = m+1` states is `σ : Fin (m+1) ≃ S` (`σ k` = the (k+1)-st state).
  `T σ k` = the first `k` states `{σ 0, …, σ (k-1)}`.
  `marg v σ` is the marginal vector: `σ k ↦ v(T σ (k+1)) - v(T σ k)` (the document's
  `v({σ(1..i)}) - v({σ(1..i-1)})`, 0-indexed).
* The state-ranking cones `rk σ = {φ | k ↦ φ (σ k) antitone}` and their open versions
  `rkS σ` (strictly antitone) are those of `codex2/C/amb_cones_rank.lean` (imported).
* `SupMod v` (the document's "convex"): `v A + v B ≤ v (A ∪ B) + v (A ∩ B)`;
  `SubMod v` ("concave"): the reverse; `Additive v`: `v A = ∑_{x∈A} v {x}`.
* `Cset`, `IB`, `supp`, `Imm`, `Cr` from `amb_thm_band` / `amb_thm_cones` (imported unchanged).

(c) Differences: none; the copied Choquet definition is verbatim.  Results hold for every
`n = m+1 ≥ 1` and the layer formula for every game (`W ∅ = 0`), not only capacities.
-/

set_option linter.all false
open Finset MeasureTheory Filter Topology
open scoped Matrix

namespace AmbCEU
open Amb AmbCones

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### The Choquet integral (copied from `amb_prop_neo.lean`) -/

/-- strict upper level set `{X > t}` -/
noncomputable def upper (X : S → ℝ) (t : ℝ) : Finset S := univ.filter (fun s => t < X s)

/-- Choquet integral of a game, the document's integral formula. -/
noncomputable def choquet (W : Finset S → ℝ) (X : S → ℝ) : ℝ :=
  (∫ t in Set.Ioi (0:ℝ), W (upper X t)) + ∫ t in Set.Iic (0:ℝ), (W (upper X t) - W univ)

lemma upper_anti (X : S → ℝ) {t t' : ℝ} (h : t ≤ t') : upper X t' ⊆ upper X t := by
  intro s hs; simp only [upper, mem_filter, mem_univ, true_and] at hs ⊢; linarith

lemma ii_indicator (T : Set ℝ) (hT : MeasurableSet T) (w a b : ℝ) :
    IntervalIntegrable (T.indicator (fun _ => w)) volume a b := by
  constructor <;> exact (integrableOn_const (by simp) (by simp)).indicator hT

lemma ii_upper (W : Finset S → ℝ) (X : S → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t => W (upper X t)) volume a b := by
  have hfun : (fun t => W (upper X t)) =
      ∑ A : Finset S, ({t | upper X t = A} : Set ℝ).indicator (fun _ => W A) := by
    funext t
    simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_ite_eq]; simp
  rw [hfun]
  refine IntervalIntegrable.sum _ (fun A _ => ii_indicator _ ?_ _ _ _)
  apply Set.OrdConnected.measurableSet
  refine ⟨fun x hx y hy t ht => ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  apply le_antisymm
  · rw [← hx]; exact upper_anti X ht.1
  · rw [← hy]; exact upper_anti X ht.2

lemma integral_const_of_Ioo {f : ℝ → ℝ} {a b w : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Ioo a b, f t = w) : ∫ t in a..b, f t = (b - a) * w := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hf, setIntegral_const]
  simp [Real.volume_real_Ioo_of_le hab]

/-- The Choquet integral as `a W(S) + ∫_a^b W(X>t) dt` for any `a < min X`, `b ≥ max X` -/
theorem choquet_eq_interval (W : Finset S → ℝ) (hW : W ∅ = 0) (X : S → ℝ) (a b : ℝ)
    (ha : ∀ s, a < X s) (hb : ∀ s, X s ≤ b) :
    choquet W X = a * W univ + ∫ t in a..b, W (upper X t) := by
  have hlow : ∀ t, t ≤ a → upper X t = univ := by
    intro t ht; ext s; simp only [upper, mem_filter, mem_univ, true_and, iff_true]; linarith [ha s]
  have hhigh : ∀ t, b ≤ t → upper X t = ∅ := by
    intro t ht; ext s; simp only [upper, mem_filter, mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt]; linarith [hb s]
  set a' := min a 0 with ha'
  set b' := max b 0 with hb'
  have ha'a : a' ≤ a := min_le_left _ _
  have hbb' : b ≤ b' := le_max_left _ _
  have ha'0 : a' ≤ 0 := min_le_right _ _
  have h0b' : 0 ≤ b' := le_max_right _ _
  have I1 : (∫ t in Set.Ioi (0:ℝ), W (upper X t)) = ∫ t in (0:ℝ)..b', W (upper X t) := by
    rw [intervalIntegral.integral_of_le h0b']
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at hx
    rw [hhigh x (by linarith [hx.2 hx.1])]; exact hW
  have I2 : (∫ t in Set.Iic (0:ℝ), (W (upper X t) - W univ))
      = ∫ t in a'..0, (W (upper X t) - W univ) := by
    rw [intervalIntegral.integral_of_le ha'0]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic Set.Ioc_subset_Iic_self
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_and, not_le] at hx
    have : x ≤ a' := by
      by_contra h; push Not at h; exact absurd (hx.2 h) (not_lt.mpr hx.1)
    rw [hlow x (by linarith)]; ring
  have I3 : ∫ t in a'..0, (W (upper X t) - W univ)
      = (∫ t in a'..0, W (upper X t)) - (0 - a') * W univ := by
    rw [intervalIntegral.integral_sub (ii_upper W X _ _) intervalIntegrable_const]
    simp
  have I4 : ∫ t in a'..a, W (upper X t) = (a - a') * W univ := by
    apply integral_const_of_Ioo ha'a
    intro t ht; rw [hlow t ht.2.le]
  have I5 : ∫ t in b..b', W (upper X t) = (b' - b) * 0 := by
    apply integral_const_of_Ioo hbb'
    intro t ht; rw [hhigh t ht.1.le]; exact hW
  have hii := ii_upper W X
  unfold choquet
  rw [I1, I2, I3]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hii a' 0) (hii 0 b')
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hii a' a) (hii a b')
  have e3 := intervalIntegral.integral_add_adjacent_intervals (hii a b) (hii b b')
  linarith

/-! ### Capacities and their properties -/

structure Capacity (v : Finset S → ℝ) : Prop where
  empty : v ∅ = 0
  top : v univ = 1
  mono : ∀ A B : Finset S, A ⊆ B → v A ≤ v B

/-- the document's "convex" (supermodular) -/
def SupMod (v : Finset S → ℝ) : Prop := ∀ A B : Finset S, v A + v B ≤ v (A ∪ B) + v (A ∩ B)
/-- the document's "concave" (submodular) -/
def SubMod (v : Finset S → ℝ) : Prop := ∀ A B : Finset S, v (A ∪ B) + v (A ∩ B) ≤ v A + v B
/-- additive: `v A = ∑_{x ∈ A} v {x}` -/
def Additive (v : Finset S → ℝ) : Prop := ∀ A : Finset S, v A = ∑ x ∈ A, v {x}

/-! ### Orderings, initial segments, marginal vectors -/

/-- the first `k` states of the ordering `σ` -/
def T {m : ℕ} (σ : Fin (m+1) ≃ S) (k : ℕ) : Finset S :=
  univ.filter (fun s => ((σ.symm s : Fin (m+1)) : ℕ) < k)

/-- the marginal vector of `v` for the ordering `σ` -/
noncomputable def marg (v : Finset S → ℝ) {m : ℕ} (σ : Fin (m+1) ≃ S) : S → ℝ :=
  fun s => v (T σ ((σ.symm s : ℕ) + 1)) - v (T σ (σ.symm s : ℕ))

variable {m : ℕ}

lemma mem_T (σ : Fin (m+1) ≃ S) (k : ℕ) (s : S) : s ∈ T σ k ↔ ((σ.symm s : Fin (m+1)) : ℕ) < k := by
  simp [T]

lemma T_zero (σ : Fin (m+1) ≃ S) : T σ 0 = ∅ := by
  ext s; simp [mem_T]

lemma T_full (σ : Fin (m+1) ≃ S) : T σ (m+1) = univ := by
  ext s; simp only [mem_T, mem_univ, iff_true]; exact (σ.symm s).isLt

lemma T_succ (σ : Fin (m+1) ≃ S) (k : Fin (m+1)) :
    T σ ((k : ℕ) + 1) = insert (σ k) (T σ k) := by
  ext s
  simp only [mem_T, mem_insert]
  constructor
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact Or.inr h
    · left; rw [← Fin.ext h]; simp
  · rintro (rfl | h)
    · simp
    · omega

lemma notMem_T (σ : Fin (m+1) ≃ S) (k : Fin (m+1)) : σ k ∉ T σ k := by
  simp [mem_T]

/-- the values of `φ` along `σ`, as a sequence on `ℕ` -/
noncomputable def xs (σ : Fin (m+1) ≃ S) (φ : S → ℝ) (k : ℕ) : ℝ :=
  if h : k < m+1 then φ (σ ⟨k, h⟩) else 0

lemma xs_fin (σ : Fin (m+1) ≃ S) (φ : S → ℝ) (k : Fin (m+1)) : xs σ φ k = φ (σ k) := by
  simp [xs, k.isLt]

/-- Abel summation -/
lemma abel (x w : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), (w (k+1) - w k) * x k
      = x n * w (n+1) - x 0 * w 0 + ∑ k ∈ range n, (x k - x (k+1)) * w (k+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun k => (x k - x (k+1)) * w (k+1))]; ring

/-- the layer (level-set) value along `σ` -/
noncomputable def lay (W : Finset S → ℝ) (σ : Fin (m+1) ≃ S) (φ : S → ℝ) : ℝ :=
  xs σ φ m * W (T σ (m+1)) + ∑ k ∈ range m, (xs σ φ k - xs σ φ (k+1)) * W (T σ (k+1))

lemma sum_fin_range (f : ℕ → ℝ) : ∑ j : Fin (m+1), f j = ∑ k ∈ range (m+1), f k :=
  Fin.sum_univ_eq_sum_range f (m+1)

lemma marg_dot (W : Finset S → ℝ) (hW : W ∅ = 0) (σ : Fin (m+1) ≃ S) (φ : S → ℝ) :
    marg W σ ⬝ᵥ φ = lay W σ φ := by
  have h1 : marg W σ ⬝ᵥ φ = ∑ j : Fin (m+1), (W (T σ ((j : ℕ) + 1)) - W (T σ j)) * xs σ φ j := by
    rw [dotProduct, ← Equiv.sum_comp σ]
    refine sum_congr rfl (fun j _ => ?_)
    simp [marg, xs_fin]
  rw [h1, sum_fin_range (fun k => (W (T σ (k + 1)) - W (T σ k)) * xs σ φ k),
    abel (xs σ φ) (fun k => W (T σ k)) m, lay,
    T_zero, hW]
  ring

lemma sum_marg (W : Finset S → ℝ) (σ : Fin (m+1) ≃ S) :
    ∑ s, marg W σ s = W univ - W ∅ := by
  rw [← Equiv.sum_comp σ]
  have : ∑ j : Fin (m+1), marg W σ (σ j) = ∑ j : Fin (m+1), (W (T σ ((j : ℕ) + 1)) - W (T σ j)) := by
    refine sum_congr rfl (fun j _ => ?_); simp [marg]
  rw [this, sum_fin_range (fun k => W (T σ (k + 1)) - W (T σ k)), sum_range_sub (fun k => W (T σ k)), T_full, T_zero]

/-! ### The Choquet integral on a ranking cone -/

lemma xs_anti (σ : Fin (m+1) ≃ S) {φ : S → ℝ} (hφ : φ ∈ rk σ) {k l : ℕ} (hkl : k ≤ l)
    (hl : l < m+1) : xs σ φ l ≤ xs σ φ k := by
  have hk : k < m+1 := by omega
  simp only [xs, dif_pos hk, dif_pos hl]
  exact hφ (show (⟨k, hk⟩ : Fin (m+1)) ≤ ⟨l, hl⟩ from hkl)

lemma bounds_rk (σ : Fin (m+1) ≃ S) {φ : S → ℝ} (hφ : φ ∈ rk σ) (s : S) :
    xs σ φ m ≤ φ s ∧ φ s ≤ xs σ φ 0 := by
  obtain ⟨j, rfl⟩ := σ.surjective s
  have := xs_fin σ φ j
  constructor
  · rw [← this]; exact xs_anti σ hφ (by omega : (j:ℕ) ≤ m) (by omega)
  · rw [← this]; exact xs_anti σ hφ (Nat.zero_le _) j.isLt

lemma upper_rk (σ : Fin (m+1) ≃ S) {φ : S → ℝ} (hφ : φ ∈ rk σ) (k : ℕ) (hk : k < m) (t : ℝ)
    (ht : t ∈ Set.Ioo (xs σ φ (k+1)) (xs σ φ k)) : upper φ t = T σ (k+1) := by
  ext s
  obtain ⟨j, rfl⟩ := σ.surjective s
  simp only [upper, mem_filter, mem_univ, true_and, mem_T, Equiv.symm_apply_apply]
  constructor
  · intro h
    by_contra c
    have c' : k + 1 ≤ (j : ℕ) := by omega
    have := xs_anti σ hφ c' j.isLt
    rw [xs_fin] at this
    linarith [ht.1]
  · intro h
    have := xs_anti σ hφ (by omega : (j:ℕ) ≤ k) (by omega)
    rw [xs_fin] at this
    linarith [ht.2]

/-- **layer formula**: on the ranking cone of `σ` the Choquet integral is the layer value -/
theorem choquet_rk (W : Finset S → ℝ) (hW : W ∅ = 0) (σ : Fin (m+1) ≃ S) {φ : S → ℝ}
    (hφ : φ ∈ rk σ) : choquet W φ = lay W σ φ := by
  have hb := bounds_rk σ hφ
  unfold lay
  rw [choquet_eq_interval W hW φ (xs σ φ m - 1) (xs σ φ 0)
    (fun s => by linarith [(hb s).1]) (fun s => (hb s).2)]
  have hii := ii_upper W φ
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hii (xs σ φ m - 1) (xs σ φ m))
    (hii (xs σ φ m) (xs σ φ 0))
  have e2 : ∫ t in (xs σ φ m - 1)..(xs σ φ m), W (upper φ t) = (xs σ φ m - (xs σ φ m - 1)) * W univ := by
    apply integral_const_of_Ioo (by linarith)
    intro t ht
    congr 1
    ext s; simp only [upper, mem_filter, mem_univ, true_and, iff_true]; linarith [ht.2, (hb s).1]
  have e3 := intervalIntegral.sum_integral_adjacent_intervals (f := fun t => W (upper φ t))
    (μ := volume) (a := xs σ φ) (n := m) (fun k _ => hii _ _)
  have e4 : ∀ k ∈ range m, ∫ t in (xs σ φ k)..(xs σ φ (k+1)), W (upper φ t)
      = -((xs σ φ k - xs σ φ (k+1)) * W (T σ (k+1))) := by
    intro k hk
    rw [mem_range] at hk
    rw [intervalIntegral.integral_symm]
    congr 1
    exact integral_const_of_Ioo (f := fun t => W (upper φ t)) (w := W (T σ (k+1)))
      (xs_anti σ hφ (Nat.le_succ k) (by omega)) (fun t ht => by rw [upper_rk σ hφ k hk t ht])
  have e5 : ∫ t in (xs σ φ m)..(xs σ φ 0), W (upper φ t)
      = ∑ k ∈ range m, (xs σ φ k - xs σ φ (k+1)) * W (T σ (k+1)) := by
    rw [intervalIntegral.integral_symm, ← e3, sum_congr rfl e4, sum_neg_distrib, neg_neg]
  rw [← e1, e2, e5, T_full]; ring

theorem choquet_rk_dot (W : Finset S → ℝ) (hW : W ∅ = 0) (σ : Fin (m+1) ≃ S) {φ : S → ℝ}
    (hφ : φ ∈ rk σ) : choquet W φ = marg W σ ⬝ᵥ φ := by
  rw [choquet_rk W hW σ hφ, marg_dot W hW σ φ]

lemma rk_add_const (σ : Fin (m+1) ≃ S) {φ : S → ℝ} (hφ : φ ∈ rk σ) (t : ℝ) :
    φ + (fun _ => t) ∈ rk σ := fun i j h => by
  simp only [Pi.add_apply]; linarith [hφ h]

lemma rk_smul (σ : Fin (m+1) ≃ S) {φ : S → ℝ} (hφ : φ ∈ rk σ) (t : ℝ) (ht : 0 ≤ t) :
    t • φ ∈ rk σ := fun i j h => by
  simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hφ h) ht

lemma upper_mono {X Y : S → ℝ} (h : X ≤ Y) (t : ℝ) : upper X t ⊆ upper Y t := by
  intro s hs
  simp only [upper, mem_filter, mem_univ, true_and] at hs ⊢
  exact lt_of_lt_of_le hs (h s)

/-- `CEU_v` is invariant biseparable (monotone, constant-additive, positively homogeneous) -/
theorem choquet_IB (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v) : IB (choquet v) where
  mono := by
    intro X Y hXY
    set B := ∑ s, (|X s| + |Y s|) with hB
    have hX : ∀ s, |X s| ≤ B := fun s => le_trans (le_add_of_nonneg_right (abs_nonneg _))
      (single_le_sum (f := fun s => |X s| + |Y s|) (fun i _ => by positivity) (mem_univ s))
    have hY : ∀ s, |Y s| ≤ B := fun s => le_trans (le_add_of_nonneg_left (abs_nonneg _))
      (single_le_sum (f := fun s => |X s| + |Y s|) (fun i _ => by positivity) (mem_univ s))
    have B0 : 0 ≤ B := sum_nonneg (fun i _ => by positivity)
    rw [choquet_eq_interval v hv.empty X (-B-1) B
        (fun s => by linarith [neg_abs_le (X s), hX s]) (fun s => le_trans (le_abs_self _) (hX s)),
      choquet_eq_interval v hv.empty Y (-B-1) B
        (fun s => by linarith [neg_abs_le (Y s), hY s]) (fun s => le_trans (le_abs_self _) (hY s))]
    have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -B - 1 ≤ B)
      (ii_upper v X _ _) (ii_upper v Y _ _) (fun t _ => hv.mono _ _ (upper_mono hXY t))
    linarith
  cadd := by
    intro φ t
    obtain ⟨σ, hσ⟩ := rk_cover e φ
    rw [choquet_rk_dot v hv.empty σ (rk_add_const σ hσ t), choquet_rk_dot v hv.empty σ hσ,
      dotProduct_add]
    congr 1
    simp only [dotProduct]
    rw [← sum_mul, sum_marg, hv.top, hv.empty]; ring
  hom := by
    intro t ht φ
    obtain ⟨σ, hσ⟩ := rk_cover e φ
    rw [choquet_rk_dot v hv.empty σ (rk_smul σ hσ t ht), choquet_rk_dot v hv.empty σ hσ,
      dotProduct_smul, smul_eq_mul]

/-- the Choquet integral of an indicator is the capacity of the event -/
theorem choquet_one (W : Finset S → ℝ) (hW : W ∅ = 0) (A : Finset S) : choquet W (one A) = W A := by
  have h01 : ∀ s, 0 ≤ one A s ∧ one A s ≤ 1 := fun s => by
    unfold one; split_ifs <;> norm_num
  rw [choquet_eq_interval W hW (one A) (-1) 1 (fun s => by linarith [(h01 s).1]) (fun s => (h01 s).2)]
  have hii := ii_upper W (one A)
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hii (-1) 0) (hii 0 1)
  have e2 : ∫ t in (-1:ℝ)..0, W (upper (one A) t) = (0 - (-1)) * W univ := by
    apply integral_const_of_Ioo (by norm_num)
    intro t ht; congr 1
    ext s; simp only [upper, mem_filter, mem_univ, true_and, iff_true]; linarith [ht.2, (h01 s).1]
  have e3 : ∫ t in (0:ℝ)..1, W (upper (one A) t) = (1 - 0) * W A := by
    apply integral_const_of_Ioo (by norm_num)
    intro t ht; congr 1
    ext s
    unfold upper one
    rw [mem_filter]
    by_cases hs : s ∈ A
    · simp only [hs, if_true, mem_univ, true_and, iff_true]; exact ht.2
    · simp only [hs, if_false, mem_univ, true_and, iff_false, not_lt]; exact ht.1.le
  rw [← e1, e2, e3]; ring

/-! ### The revealed set is the hull of the marginal vectors -/

lemma rkS_witness (σ : Fin (m+1) ≃ S) : (fun s => -((σ.symm s : ℕ) : ℝ)) ∈ rkS σ := by
  intro i j hij
  simp only [Equiv.symm_apply_apply]
  have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
  linarith

lemma rkS_of_inj (σ : Fin (m+1) ≃ S) {φ : S → ℝ} (hφ : φ ∈ rk σ) (hinj : Function.Injective φ) :
    φ ∈ rkS σ := fun i j hij =>
  lt_of_le_of_ne (hφ hij.le) (fun e => hij.ne (σ.injective (hinj e)).symm)

lemma grad_rkS (W : Finset S → ℝ) (hW : W ∅ = 0) (σ : Fin (m+1) ≃ S) {ψ : S → ℝ}
    (hψ : ψ ∈ rkS σ) : DifferentiableAt ℝ (choquet W) ψ ∧ grad (choquet W) ψ = marg W σ := by
  refine grad_of_eventually_dot (I := choquet W) (marg W σ) ψ 0 ?_
  filter_upwards [(rkS_open σ).mem_nhds hψ] with y hy
  rw [choquet_rk_dot W hW σ hy.antitone, add_zero]

/-- the set of marginal vectors -/
def Marg (v : Finset S → ℝ) (m : ℕ) : Set (S → ℝ) := Set.range (fun σ : Fin (m+1) ≃ S => marg v σ)

lemma Marg_finite (v : Finset S → ℝ) (m : ℕ) : (Marg v m).Finite := Set.finite_range _

/-- **the revealed set of `CEU_v` is the convex hull of the marginal vectors** -/
theorem Cset_choquet (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v) :
    Cset (choquet v) = convexHull ℝ (Marg v m) := by
  have h := choquet_IB e hv
  have hA : Marg v m ⊆ Gset (choquet v) := by
    rintro _ ⟨σ, rfl⟩
    obtain ⟨d, g⟩ := grad_rkS v hv.empty σ (rkS_witness σ)
    exact ⟨_, d, g.symm⟩
  rw [C_eq_of_ae h hA ⟨_, e, rfl⟩ ?_]
  · exact ((Marg_finite v m).isClosed_convexHull ℝ).closure_eq
  · filter_upwards [ae_injective] with φ hinj _
    obtain ⟨σ, hσ⟩ := rk_cover e φ
    exact ⟨σ, (grad_rkS v hv.empty σ (rkS_of_inj σ hσ hinj)).2.symm⟩

/-! ### Convex capacities: the marginal vectors are in the core -/

lemma core_sup (W : Finset S → ℝ) (hW : W ∅ = 0) (hs : SupMod W) (τ : Fin (m+1) ≃ S)
    (A : Finset S) : W A ≤ ∑ s ∈ A, marg W τ s := by
  have step : ∀ k : Fin (m+1), W (A ∩ T τ ((k:ℕ)+1)) - W (A ∩ T τ k)
      ≤ if τ k ∈ A then marg W τ (τ k) else 0 := by
    intro k
    rw [T_succ]
    by_cases hk : τ k ∈ A
    · rw [if_pos hk]
      simp only [marg, Equiv.symm_apply_apply]
      rw [T_succ]
      have := hs (A ∩ insert (τ k) (T τ k)) (T τ k)
      have u : A ∩ insert (τ k) (T τ k) ∪ T τ k = insert (τ k) (T τ k) := by
        ext s; by_cases hs : s = τ k
        · subst hs; simp [hk]
        · simp [hs]
      have i : A ∩ insert (τ k) (T τ k) ∩ T τ k = A ∩ T τ k := by
        ext s; by_cases hs : s = τ k
        · subst hs; simp [notMem_T]
        · simp [hs]
      rw [u, i] at this; linarith
    · rw [if_neg hk]
      have : A ∩ insert (τ k) (T τ k) = A ∩ T τ k := by
        ext s; by_cases hs : s = τ k
        · subst hs; simp [hk]
        · simp [hs]
      rw [this]; simp
  have tel : ∑ k : Fin (m+1), (W (A ∩ T τ ((k:ℕ)+1)) - W (A ∩ T τ k)) = W A := by
    rw [sum_fin_range (fun k => W (A ∩ T τ (k+1)) - W (A ∩ T τ k)),
      sum_range_sub (fun k => W (A ∩ T τ k)), T_full, T_zero, inter_univ, inter_empty, hW, sub_zero]
  have rhs : ∑ k : Fin (m+1), (if τ k ∈ A then marg W τ (τ k) else 0) = ∑ s ∈ A, marg W τ s := by
    rw [(Equiv.sum_comp τ (fun s => if s ∈ A then marg W τ s else 0) :), sum_ite_mem, univ_inter]
  calc W A = _ := tel.symm
    _ ≤ _ := sum_le_sum (fun k _ => step k)
    _ = _ := rhs

lemma marg_neg (W : Finset S → ℝ) (σ : Fin (m+1) ≃ S) :
    marg (fun A => -W A) σ = fun s => -marg W σ s := by
  funext s; simp only [marg]; ring

lemma core_sub (W : Finset S → ℝ) (hW : W ∅ = 0) (hs : SubMod W) (τ : Fin (m+1) ≃ S)
    (A : Finset S) : ∑ s ∈ A, marg W τ s ≤ W A := by
  have := core_sup (fun A => -W A) (by simp [hW]) (fun A B => by linarith [hs A B]) τ A
  rw [marg_neg, sum_neg_distrib] at this
  linarith

lemma marg_additive (p : S → ℝ) (σ : Fin (m+1) ≃ S) : marg (fun A => ∑ s ∈ A, p s) σ = p := by
  funext s
  obtain ⟨k, rfl⟩ := σ.surjective s
  simp only [marg, Equiv.symm_apply_apply]
  rw [T_succ, sum_insert (notMem_T σ k)]; ring

lemma dot_lay (p : S → ℝ) (σ : Fin (m+1) ≃ S) (φ : S → ℝ) :
    p ⬝ᵥ φ = lay (fun A => ∑ s ∈ A, p s) σ φ := by
  conv_lhs => rw [← marg_additive p σ]
  exact marg_dot _ (by simp) σ φ

lemma lay_le (W1 W2 : Finset S → ℝ) (h : ∀ A, W1 A ≤ W2 A) (htop : W1 univ = W2 univ)
    (σ : Fin (m+1) ≃ S) {φ : S → ℝ} (hφ : φ ∈ rk σ) : lay W1 σ φ ≤ lay W2 σ φ := by
  unfold lay
  rw [T_full, htop]
  refine add_le_add le_rfl (sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (h _)
    (sub_nonneg.2 (xs_anti σ hφ (Nat.le_succ k) ?_))))
  rw [mem_range] at hk; omega

lemma hull_le {V : Set (S → ℝ)} {ψ : S → ℝ} {r : ℝ} (h : ∀ q ∈ V, q ⬝ᵥ ψ ≤ r) :
    ∀ q ∈ convexHull ℝ V, q ⬝ᵥ ψ ≤ r :=
  fun q hq => convexHull_min (t := {p : S → ℝ | p ⬝ᵥ ψ ≤ r}) h (halfspace_convex ψ r) hq

/-- **convex `v`**: `CEU_v = min_C` -/
theorem convex_min (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v) (hs : SupMod v)
    (φ : S → ℝ) : choquet v φ = -supp (Cset (choquet v)) (-φ) := by
  obtain ⟨σ, hσ⟩ := rk_cover e φ
  have key : ∀ τ : Fin (m+1) ≃ S, choquet v φ ≤ marg v τ ⬝ᵥ φ := by
    intro τ
    rw [choquet_rk v hv.empty σ hσ, dot_lay (marg v τ) σ φ]
    refine lay_le _ _ (fun A => core_sup v hv.empty hs τ A) ?_ σ hσ
    rw [sum_marg, hv.top, hv.empty, sub_zero]
  rw [Cset_choquet e hv]
  have hC : IsCompact (convexHull ℝ (Marg v m)) := (Marg_finite v m).isCompact_convexHull (𝕜 := ℝ)
  have mem : marg v σ ∈ convexHull ℝ (Marg v m) := subset_convexHull ℝ _ ⟨σ, rfl⟩
  have up : supp (convexHull ℝ (Marg v m)) (-φ) ≤ -choquet v φ := by
    refine supp_le ⟨_, mem⟩ (hull_le ?_)
    rintro _ ⟨τ, rfl⟩
    rw [dotProduct_neg]; linarith [key τ]
  have lo := le_supp hC mem (-φ)
  rw [dotProduct_neg, ← choquet_rk_dot v hv.empty σ hσ] at lo
  linarith

/-- **concave `v`**: `CEU_v = max_C` -/
theorem concave_max (e : Fin (m+1) ≃ S) {v : Finset S → ℝ} (hv : Capacity v) (hs : SubMod v)
    (φ : S → ℝ) : choquet v φ = supp (Cset (choquet v)) φ := by
  obtain ⟨σ, hσ⟩ := rk_cover e φ
  have key : ∀ τ : Fin (m+1) ≃ S, marg v τ ⬝ᵥ φ ≤ choquet v φ := by
    intro τ
    rw [choquet_rk v hv.empty σ hσ, dot_lay (marg v τ) σ φ]
    refine lay_le _ _ (fun A => core_sub v hv.empty hs τ A) ?_ σ hσ
    rw [sum_marg, hv.top, hv.empty, sub_zero]
  rw [Cset_choquet e hv]
  have hC : IsCompact (convexHull ℝ (Marg v m)) := (Marg_finite v m).isCompact_convexHull (𝕜 := ℝ)
  have mem : marg v σ ∈ convexHull ℝ (Marg v m) := subset_convexHull ℝ _ ⟨σ, rfl⟩
  have up : supp (convexHull ℝ (Marg v m)) φ ≤ choquet v φ := by
    refine supp_le ⟨_, mem⟩ (hull_le ?_)
    rintro _ ⟨τ, rfl⟩
    exact key τ
  have lo := le_supp hC mem φ
  rw [← choquet_rk_dot v hv.empty σ hσ] at lo
  linarith

end AmbCEU
