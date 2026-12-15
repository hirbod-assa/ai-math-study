/-
CxCert (dep:cxmin:rest part (iii); opus/cxmin3, 12 Dec 2026).

Sound checkers for existence and non-existence of a cx-minimum in S_3(F,F,F), F uniform on
the entries of a list `l` of distinct natural numbers.  Definitions reused unchanged:
`Coup`, `stop`, `mm` (CxRestGap), `IsCxMinimum` (CxMinI), `avg`, `unifM`, `dual_bound`,
`ae_atoms` (CxMinIII).

Success certificate `SCert`: a weighted cyclic coupling `C` (entries (w,a,b,c): weight w on
the three cyclic shifts of (a,b,c)), a range [lo,hi] of integer levels, and for each level t
an integer dual (D, v) with v_i+v_j+v_m ≤ D (x_i+x_j+x_m-t)_+ for all atoms and
3 W Σv ≥ k D Σ_e w_e (s_e-t)_+.  All scenario sums lie in [lo-1, hi+1].  Then C attains
m(t) at every integer t, hence (stop-loss functions of integer sums are affine between
integers) at every real t, hence is a cx-minimum (`exists_cxMin_iff`).

Failure certificate `FCert`: levels t_r with couplings C_r (common total weight W), integer
weights c_r ≥ 0, and an integer dual v with v_i+v_j+v_m ≤ Σ_r c_r (x_i+x_j+x_m-t_r)_+ and
3 W Σv > k Σ_r c_r N_r (N_r = Σ_e w_e (s_e-t_r)_+ for C_r).  A cx-minimum would satisfy
stop ≤ N_r/W at every t_r, contradicting the dual lower bound.
-/
import CxMinIII

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace CxMin3
open CxRest CxMin

/-! ### The law and the coupling measures -/

/-- the uniform law on the entries of `l` -/
noncomputable def uL (l : List ℕ) : Measure ℝ := unifM (fun j : Fin l.length => ((l.get j : ℕ) : ℝ))

/-- the three equal margins -/
noncomputable abbrev F3 (l : List ℕ) : Fin 3 → Measure ℝ := fun _ => uL l

/-- an entry (w, a, b, c) of a cyclic coupling -/
abbrev Ent := ℕ × ℕ × ℕ × ℕ

def trip (e : Ent) : Fin 3 → ℕ := ![e.2.1, e.2.2.1, e.2.2.2]

/-- the cyclic shift number r of the triple of e, as a point of ℝ³ -/
noncomputable def shv (e : Ent) (r : Fin 3) : Fin 3 → ℝ := fun i => ((trip e (i + r) : ℕ) : ℝ)

noncomputable def cterm (e : Ent) : Measure (Fin 3 → ℝ) :=
  (e.1 : ℝ≥0∞) • ∑ r : Fin 3, Measure.dirac (shv e r)

def wt (C : List Ent) : ℕ := (C.map Prod.fst).sum

def esum (e : Ent) : ℕ := e.2.1 + e.2.2.1 + e.2.2.2

/-- the cyclic coupling with weights -/
noncomputable def cmeas (C : List Ent) : Measure (Fin 3 → ℝ) :=
  ((3 * wt C : ℕ) : ℝ≥0∞)⁻¹ • (C.map cterm).sum

lemma listSum_apply {α : Type*} [MeasurableSpace α] (L : List (Measure α)) (P : Set α) :
    L.sum P = (L.map (fun μ => μ P)).sum := by
  induction L with
  | nil => simp
  | cons μ L ih => simp [Measure.add_apply, ih]

lemma sum_shv (e : Ent) (r : Fin 3) : ∑ i, shv e r i = (esum e : ℝ) := by
  simp only [shv, trip, esum, Fin.sum_univ_three]
  fin_cases r <;> simp <;> push_cast <;> ring

lemma integrable_cterm (e : Ent) (g : (Fin 3 → ℝ) → ℝ) : Integrable g (cterm e) := by
  unfold cterm
  refine Integrable.smul_measure ?_ (ENNReal.natCast_ne_top _)
  refine (integrable_finsetSum_measure).2 fun r _ => integrable_dirac enorm_lt_top

lemma integrable_listSum (L : List Ent) (g : (Fin 3 → ℝ) → ℝ) :
    Integrable g (L.map cterm).sum := by
  induction L with
  | nil => simp
  | cons e L ih => simpa using (integrable_cterm e g).add_measure ih

lemma integral_cterm (e : Ent) (g : (Fin 3 → ℝ) → ℝ) :
    ∫ y, g y ∂(cterm e) = (e.1 : ℝ) * ∑ r, g (shv e r) := by
  unfold cterm
  rw [integral_smul_measure, integral_finsetSum_measure (fun r _ => integrable_dirac enorm_lt_top)]
  simp [integral_dirac]

lemma integral_listSum (L : List Ent) (g : (Fin 3 → ℝ) → ℝ) :
    ∫ y, g y ∂((L.map cterm).sum) = (L.map fun e => (e.1 : ℝ) * ∑ r, g (shv e r)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add_measure (integrable_cterm e g) (integrable_listSum L g), integral_cterm, ih]

lemma integral_cmeas (C : List Ent) (g : (Fin 3 → ℝ) → ℝ) :
    ∫ y, g y ∂(cmeas C) =
      ((3 * wt C : ℕ) : ℝ)⁻¹ * (C.map fun e => (e.1 : ℝ) * ∑ r, g (shv e r)).sum := by
  unfold cmeas
  rw [integral_smul_measure, integral_listSum]
  simp [ENNReal.toReal_inv]

lemma stop_cmeas (C : List Ent) (t : ℝ) :
    stop (cmeas C) t =
      ((3 * wt C : ℕ) : ℝ)⁻¹ * (C.map fun e => (e.1 : ℝ) * (3 * max ((esum e : ℝ) - t) 0)).sum := by
  unfold stop
  rw [integral_cmeas]
  congr 2
  refine List.map_congr_left fun e _ => ?_
  simp only [sum_shv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-! ### The marginal check -/

/-- number of entries of the triple of e equal to x -/
def cnt (x : ℕ) (e : Ent) : ℕ :=
  (if e.2.1 = x then 1 else 0) + (if e.2.2.1 = x then 1 else 0) + (if e.2.2.2 = x then 1 else 0)

def coupOK (l : List ℕ) (C : List Ent) : Bool :=
  decide (0 < wt C) &&
  C.all (fun e => l.contains e.2.1 && l.contains e.2.2.1 && l.contains e.2.2.2) &&
  l.all (fun x => l.length * (C.map fun e => e.1 * cnt x e).sum == 3 * wt C)

lemma cnt_eq (x : ℕ) (e : Ent) : cnt x e = ∑ r : Fin 3, if trip e r = x then 1 else 0 := by
  rw [Fin.sum_univ_three]; rfl

lemma listNat_sum_fin {β : Type*} (L : List β) {m : ℕ} (f : β → Fin m → ℕ) :
    (L.map fun e => ∑ j, f e j).sum = ∑ j, (L.map fun e => f e j).sum := by
  induction L with
  | nil => simp
  | cons e L ih => simp [ih, Finset.sum_add_distrib]

lemma listNat_mul_left {β : Type*} (L : List β) (c : ℕ) (f : β → ℕ) :
    (L.map fun e => c * f e).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons e L ih => simp [ih, mul_add]

theorem cmeas_mem {l : List ℕ} (hnd : l.Nodup) {C : List Ent} (h : coupOK l C = true) :
    cmeas C ∈ Coup (F3 l) := by
  simp only [coupOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq] at h
  obtain ⟨⟨hW, hmem⟩, hmarg⟩ := h
  set k := l.length with hk
  have hk0 : k ≠ 0 := by
    intro h0
    obtain ⟨e, he⟩ : ∃ e, e ∈ C := by
      rcases C with _ | ⟨e, C⟩
      · simp [wt] at hW
      · exact ⟨e, List.mem_cons_self⟩
    have := (hmem e he).1.1
    rw [List.length_eq_zero_iff.1 h0] at this
    simp at this
  set W := wt C with hWdef
  -- the atom membership of each triple entry
  have htrip : ∀ e ∈ C, ∀ r : Fin 3, trip e r ∈ l := by
    intro e he r
    have := hmem e he
    fin_cases r <;> simp [trip] <;> tauto
  -- value of cmeas on a set, as a natural number count
  classical
  have happ : ∀ P : Set (Fin 3 → ℝ), MeasurableSet P → cmeas C P =
      ((3 * W : ℕ) : ℝ≥0∞)⁻¹ *
        (((C.map fun e => e.1 * ∑ r : Fin 3, (if shv e r ∈ P then 1 else 0)).sum : ℕ) : ℝ≥0∞) := by
    intro P hP
    unfold cmeas
    rw [Measure.smul_apply, smul_eq_mul, listSum_apply, List.map_map]
    congr 1
    rw [Nat.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp, cterm, Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum,
      Finset.sum_apply, Measure.dirac_apply' _ hP, Set.indicator_apply, Pi.one_apply]
    push_cast
    rfl
  have hprob : IsProbabilityMeasure (cmeas C) := by
    constructor
    rw [happ _ MeasurableSet.univ]
    simp only [Set.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    have : (C.map fun e : Ent => e.1 * 3) = C.map fun e => 3 * e.1 := by
      exact List.map_congr_left fun e _ => mul_comm _ _
    rw [this, listNat_mul_left]
    change ((3 * W : ℕ) : ℝ≥0∞)⁻¹ * ((3 * W : ℕ) : ℝ≥0∞) = 1
    · exact ENNReal.inv_mul_cancel (by exact_mod_cast (show 3 * W ≠ 0 by omega))
        (ENNReal.natCast_ne_top _)
  refine ⟨hprob, fun i => ?_⟩
  ext B hB
  rw [Measure.map_apply (measurable_pi_apply i) hB, happ _ (measurable_pi_apply i hB)]
  show _ = unifM _ B
  rw [unifM, avg_apply _ hB]
  -- reduce to natural number counts
  set ind : ℕ → ℕ := fun x => if ((x : ℕ) : ℝ) ∈ B then 1 else 0 with hind
  have hrow : ∀ e ∈ C, ∑ r : Fin 3, (if shv e r ∈ (fun y : Fin 3 → ℝ => y i) ⁻¹' B then 1 else 0)
      = ∑ j : Fin k, ind (l.get j) * cnt (l.get j) e := by
    intro e he
    have h1 : ∑ r : Fin 3, (if shv e r ∈ (fun y : Fin 3 → ℝ => y i) ⁻¹' B then 1 else 0) =
        ∑ r : Fin 3, ind (trip e r) := by
      have : ∀ r : Fin 3, (if shv e r ∈ (fun y : Fin 3 → ℝ => y i) ⁻¹' B then 1 else 0) =
          ind (trip e (i + r)) := fun r => by simp [shv, hind]
      simp only [this]
      exact Equiv.sum_comp (Equiv.addLeft i) (fun r => ind (trip e r))
    rw [h1]
    simp only [cnt_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨j0, hj0⟩ := List.mem_iff_get.1 (htrip e he r)
    rw [Finset.sum_eq_single j0]
    · rw [hj0, if_pos rfl, mul_one]
    · intro j _ hj
      have : l.get j ≠ trip e r := by
        rw [← hj0]; intro h'; exact hj ((List.Nodup.get_inj_iff hnd).1 h')
      rw [if_neg (Ne.symm this), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ j0) h'
  have hN : (C.map fun e => e.1 * ∑ r : Fin 3,
      (if shv e r ∈ (fun y : Fin 3 → ℝ => y i) ⁻¹' B then 1 else 0)).sum =
      ∑ j : Fin k, ind (l.get j) * (C.map fun e => e.1 * cnt (l.get j) e).sum := by
    rw [List.map_congr_left (fun e he => by rw [hrow e he])]
    simp only [Finset.mul_sum]
    rw [listNat_sum_fin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← listNat_mul_left]
    congr 1
    exact List.map_congr_left fun e _ => by ring
  have hkey : k * (C.map fun e => e.1 * ∑ r : Fin 3,
      (if shv e r ∈ (fun y : Fin 3 → ℝ => y i) ⁻¹' B then 1 else 0)).sum =
      3 * W * ∑ j : Fin k, ind (l.get j) := by
    rw [hN, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hmarg (l.get j) (List.get_mem l j)
    calc k * (ind (l.get j) * (C.map fun e => e.1 * cnt (l.get j) e).sum)
        = ind (l.get j) * (k * (C.map fun e => e.1 * cnt (l.get j) e).sum) := by ring
      _ = _ := by rw [this]; ring
  have hR : ∑ j : Fin k, B.indicator (1 : ℝ → ℝ≥0∞) ((l.get j : ℕ) : ℝ) =
      ((∑ j : Fin k, ind (l.get j) : ℕ) : ℝ≥0∞) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Set.indicator_apply, hind]
  rw [hR]
  set N := (C.map fun e => e.1 * ∑ r : Fin 3,
      (if shv e r ∈ (fun y : Fin 3 → ℝ => y i) ⁻¹' B then 1 else 0)).sum
  set M := ∑ j : Fin k, ind (l.get j)
  have hk' : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk0
  have h3W : ((3 * W : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 3 * W ≠ 0 by omega)
  have hkey' : (k : ℝ≥0∞) * (N : ℝ≥0∞) = ((3 * W : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) := by
    exact_mod_cast hkey
  calc ((3 * W : ℕ) : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)
      = ((3 * W : ℕ) : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞) * (N : ℝ≥0∞)) := by
        rw [mul_assoc, ← mul_assoc ((k : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel hk'
          (ENNReal.natCast_ne_top _), one_mul]
    _ = (k : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞) := by
        rw [hkey', mul_comm (((3 * W : ℕ) : ℝ≥0∞)⁻¹), mul_assoc, ← mul_assoc _ _ (M : ℝ≥0∞),
          ENNReal.inv_mul_cancel h3W (ENNReal.natCast_ne_top _), one_mul]

end CxMin3
