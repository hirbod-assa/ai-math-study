/-
CxwEngine: lifting a finite coupling of cell labels to a coupling of laws made of cells
(cxweak, for dep:cxmin:weak; 11 Dec 2026).

(a) This module formalises the lifting lemma of the proof of dep:cxmin:weak
("Lifting couplings of cells", APPROACH/proofs/dep.tex): a law that is a finite mixture of
cells, each cell either a uniform law on an interval [lo, lo + wd] (wd > 0) or a point mass
(wd = 0), and a finite joint law of three cell labels with the right one-dimensional margins,
give a coupling of three copies of the law on any atomless probability space, whose stop-loss
transform is bounded by an explicit finite sum.

(b) Lean objects.
* `cellG lo wd x`: the distribution function at x of the cell (uniform on [lo, lo+wd], or the
  point mass at lo when wd = 0).
* `cellV lo wd σ s = lo + wd * s` (σ = true) or `lo + wd * (1 - s)` (σ = false): the position in
  the cell driven by s ∈ [0,1); a uniform s gives the uniform law on the cell. The two choices of
  σ give the antithetic pair of the document (Y1 = c1' - w/2 + wV, Y2 = c2' + w/2 - wV).
* Slots m < N with probabilities p m > 0 summing to 1 are the intervals
  `slot p m = [cum p m, cum p (m+1))` of (0,1); `cum p k = Σ_{j<k} p j`.
* `Xc N p lo wd σ W c ω`: coordinate c; when W ω lies in slot m it equals
  `cellV (lo c m) (wd c m) (σ c m) ((W ω - cum p m) / p m)`.
  A single uniform W drives the slot (the label triple) and the position inside the cells.
Main results:
* `law_Xc`: P(Xc c ≤ x) = Σ_m p m * cellG (lo c m) (wd c m) x.
* `stopLoss_le`: E(Σ_c Xc c - t)_+ ≤ Σ_m p m * (f_m(0) + f_m(1)) / 2, where f_m(r) is the
  stop-loss of the slot's sum at position r (chord bound of the convex function s ↦ (S(s)-t)_+;
  it is an equality whenever S(s) - t has a constant sign on the slot, as in the document).

(c) Difference from the document: the three-uniform joint mix of the document's lemma is not
needed (the certificate data never require it to be exact: the chord bound is used and the
resulting sums are computed exactly in CxwData). Everything else is the document's lemma.
-/
import dep_cxmin_strong_ii

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section
namespace CxwEngine
open DepStrong DepStrongAtomless DepStrongII

set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### cells -/

/-- distribution function of the cell [lo, lo+wd] (point mass at lo if wd = 0) -/
def cellG (lo wd x : ℝ) : ℝ := if wd = 0 then (if lo ≤ x then 1 else 0) else clamp01 ((x - lo) / wd)

/-- position in the cell driven by s; σ = false reverses the direction -/
def cellV (lo wd : ℝ) (σ : Bool) (s : ℝ) : ℝ := lo + wd * (if σ then s else 1 - s)

theorem cellV_affine (lo wd : ℝ) (σ : Bool) (s : ℝ) :
    cellV lo wd σ s = (1 - s) * cellV lo wd σ 0 + s * cellV lo wd σ 1 := by
  cases σ <;> simp [cellV] <;> ring

theorem continuous_cellV (lo wd : ℝ) (σ : Bool) : Continuous (cellV lo wd σ) := by
  rw [show cellV lo wd σ = fun s => (1 - s) * cellV lo wd σ 0 + s * cellV lo wd σ 1 from
    funext (cellV_affine lo wd σ)]
  fun_prop

theorem clamp_le_max (y : ℝ) : clamp01 y ≤ max 0 y := by
  unfold clamp01; exact max_le_max le_rfl (min_le_left _ _)

theorem min_le_clamp (y : ℝ) : min y 1 ≤ clamp01 y := le_max_right _ _

theorem clamp_mem (y : ℝ) : 0 ≤ clamp01 y ∧ clamp01 y ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem cell_interval (lo wd x : ℝ) (hwd : 0 ≤ wd) (σ : Bool) :
    ∃ e1 e2 : ℝ, 0 ≤ e1 ∧ e1 ≤ e2 ∧ e2 ≤ 1 ∧ e2 - e1 = cellG lo wd x ∧
      Ioo e1 e2 ⊆ {s | s ∈ Ico (0:ℝ) 1 ∧ cellV lo wd σ s ≤ x} ∧
      {s | s ∈ Ico (0:ℝ) 1 ∧ cellV lo wd σ s ≤ x} ⊆ Icc e1 e2 := by
  rcases eq_or_lt_of_le hwd with h0 | hpos
  · subst h0
    have hv : ∀ s, cellV lo 0 σ s = lo := fun s => by simp [cellV]
    by_cases hx : lo ≤ x
    · refine ⟨0, 1, le_rfl, zero_le_one, le_rfl, by simp [cellG, hx], ?_, ?_⟩
      · intro s hs; exact ⟨⟨hs.1.le, hs.2⟩, by rw [hv]; exact hx⟩
      · intro s hs; exact ⟨hs.1.1, hs.1.2.le⟩
    · refine ⟨0, 0, le_rfl, le_rfl, zero_le_one, by simp [cellG, hx], ?_, ?_⟩
      · intro s hs; exact absurd (lt_trans hs.1 hs.2) (lt_irrefl _)
      · intro s hs; exact absurd (by rw [← hv s]; exact hs.2) hx
  · set y := (x - lo) / wd with hy
    have hG : cellG lo wd x = clamp01 y := by simp [cellG, ne_of_gt hpos, hy]
    obtain ⟨c0, c1⟩ := clamp_mem y
    have hcm := clamp_le_max y
    have hmc := min_le_clamp y
    cases σ
    · -- reversed: cellV ≤ x ↔ 1 - y ≤ s
      have key : ∀ s, cellV lo wd false s ≤ x ↔ 1 - s ≤ y := by
        intro s
        simp only [cellV, Bool.false_eq_true, ite_false, hy]
        rw [le_div_iff₀ hpos]; constructor <;> intro h <;> nlinarith
      refine ⟨1 - clamp01 y, 1, by linarith, by linarith, le_rfl, by rw [hG]; ring, ?_, ?_⟩
      · intro s hs
        refine ⟨⟨by linarith [hs.1], hs.2⟩, (key s).2 ?_⟩
        have h1 : 1 - s < max 0 y := by linarith [hs.1]
        have h2 : 0 < 1 - s := by linarith [hs.2]
        rcases le_total y 0 with h | h
        · rw [max_eq_left h] at h1; linarith
        · rw [max_eq_right h] at h1; linarith
      · intro s hs
        have := (key s).1 hs.2
        have h3 : 1 - s ≤ min y 1 := le_min this (by linarith [hs.1.1])
        exact ⟨by linarith, hs.1.2.le⟩
    · have key : ∀ s, cellV lo wd true s ≤ x ↔ s ≤ y := by
        intro s
        simp only [cellV, ite_true, hy]
        rw [le_div_iff₀ hpos]; constructor <;> intro h <;> nlinarith
      refine ⟨0, clamp01 y, le_rfl, c0, c1, by rw [hG]; ring, ?_, ?_⟩
      · intro s hs
        refine ⟨⟨hs.1.le, by linarith [hs.2]⟩, (key s).2 ?_⟩
        have h1 : s < max 0 y := by linarith [hs.2]
        rcases le_total y 0 with h | h
        · rw [max_eq_left h] at h1; linarith [hs.1]
        · rw [max_eq_right h] at h1; linarith
      · intro s hs
        have := (key s).1 hs.2
        have h3 : s ≤ min y 1 := le_min this hs.1.2.le
        exact ⟨hs.1.1, by linarith⟩

theorem slot_mass {W : Ω → ℝ} (hW : Measurable W) (hmap : P.map W = volume.restrict (Ioo 0 1))
    {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hb : a + p ≤ 1) (lo wd x : ℝ) (hwd : 0 ≤ wd)
    (σ : Bool) :
    P.real (W ⁻¹' (Ico a (a + p) ∩ {u | cellV lo wd σ ((u - a) / p) ≤ x})) =
      p * cellG lo wd x := by
  obtain ⟨e1, e2, h1, h12, h2, he, hsub1, hsub2⟩ := cell_interval lo wd x hwd σ
  have hm : Measurable fun u : ℝ => cellV lo wd σ ((u - a) / p) :=
    (continuous_cellV lo wd σ).measurable.comp ((measurable_id.sub_const a).div_const p)
  rw [unif_between hW hmap (a := a + p * e1) (b := a + p * e2)
    (add_nonneg ha (mul_nonneg hp.le h1)) (by nlinarith) (by nlinarith) _
    (measurableSet_Ico.inter (measurableSet_le hm measurable_const))]
  · rw [← he]; ring
  · intro u hu
    have hs : (u - a) / p ∈ Ioo e1 e2 :=
      ⟨by rw [lt_div_iff₀ hp]; linarith [hu.1], by rw [div_lt_iff₀ hp]; linarith [hu.2]⟩
    obtain ⟨⟨h0, h1'⟩, hv⟩ := hsub1 hs
    refine ⟨⟨?_, ?_⟩, hv⟩
    · have := (le_div_iff₀ hp).1 h0; linarith
    · have := (div_lt_iff₀ hp).1 h1'; linarith
  · rintro u ⟨⟨hua, hub⟩, hv⟩
    have hs : (u - a) / p ∈ Icc e1 e2 :=
      hsub2 ⟨⟨div_nonneg (by linarith) hp.le, by rw [div_lt_one hp]; linarith⟩, hv⟩
    have k1 := (le_div_iff₀ hp).1 hs.1
    have k2 := (div_le_iff₀ hp).1 hs.2
    exact ⟨by linarith, by linarith⟩

/-! ### slots -/

def cum (p : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, p j

def slot (p : ℕ → ℝ) (m : ℕ) : Set ℝ := Ico (cum p m) (cum p (m + 1))

theorem cum_succ (p : ℕ → ℝ) (k : ℕ) : cum p (k + 1) = cum p k + p k := Finset.sum_range_succ _ _

section slots
variable {N : ℕ} {p : ℕ → ℝ} (hp : ∀ m < N, 0 < p m) (hsum : cum p N = 1)
include hp

theorem cum_mono {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ N) : cum p j ≤ cum p k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk)
    (fun i hi _ => (hp i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk)).le)

theorem cum_nonneg {k : ℕ} (hk : k ≤ N) : 0 ≤ cum p k := by
  have := cum_mono hp (Nat.zero_le k) hk
  simpa [cum] using this

theorem slot_disj {m m' : ℕ} (hm : m < N) (hm' : m' < N) {u : ℝ} (h1 : u ∈ slot p m)
    (h2 : u ∈ slot p m') : m = m' := by
  rcases lt_trichotomy m m' with h | h | h
  · have := cum_mono hp (show m + 1 ≤ m' by omega) hm'.le
    exact absurd (lt_of_lt_of_le h1.2 (this.trans h2.1)) (lt_irrefl _)
  · exact h
  · have := cum_mono hp (show m' + 1 ≤ m by omega) hm.le
    exact absurd (lt_of_lt_of_le h2.2 (this.trans h1.1)) (lt_irrefl _)

include hsum

theorem cum_le_one {k : ℕ} (hk : k ≤ N) : cum p k ≤ 1 := hsum ▸ cum_mono hp hk le_rfl

theorem cover {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : ∃ m < N, u ∈ slot p m := by
  classical
  have hex : ∃ k, u < cum p k := ⟨N, by rw [hsum]; exact h1⟩
  have hk0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    simp [cum] at this; linarith
  have hkN : Nat.find hex ≤ N := Nat.find_min' hex (by rw [hsum]; exact h1)
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    exact le_of_not_gt this
  · rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact Nat.find_spec hex

end slots

/-! ### the lifted coupling -/

/-- the contribution of slot m to coordinate c -/
def piece (p : ℕ → ℝ) (lo wd : Fin 3 → ℕ → ℝ) (σ : Fin 3 → ℕ → Bool) (c : Fin 3) (m : ℕ) :
    ℝ → ℝ :=
  (slot p m).indicator fun u => cellV (lo c m) (wd c m) (σ c m) ((u - cum p m) / p m)

/-- coordinate c of the lifted coupling, driven by one uniform W -/
def Xc (N : ℕ) (p : ℕ → ℝ) (lo wd : Fin 3 → ℕ → ℝ) (σ : Fin 3 → ℕ → Bool) (W : Ω → ℝ)
    (c : Fin 3) (ω : Ω) : ℝ :=
  ∑ m ∈ Finset.range N, piece p lo wd σ c m (W ω)

theorem measurable_piece (p : ℕ → ℝ) (lo wd : Fin 3 → ℕ → ℝ) (σ : Fin 3 → ℕ → Bool) (c : Fin 3)
    (m : ℕ) : Measurable (piece p lo wd σ c m) :=
  ((continuous_cellV _ _ _).measurable.comp
    ((measurable_id.sub_const _).div_const _)).indicator measurableSet_Ico

theorem measurable_Xc (N : ℕ) (p : ℕ → ℝ) (lo wd : Fin 3 → ℕ → ℝ) (σ : Fin 3 → ℕ → Bool)
    {W : Ω → ℝ} (hW : Measurable W) (c : Fin 3) : Measurable (Xc N p lo wd σ W c) :=
  Finset.measurable_sum _ fun m _ => (measurable_piece p lo wd σ c m).comp hW

section lifted
variable {N : ℕ} {p : ℕ → ℝ} (hp : ∀ m < N, 0 < p m) (hsum : cum p N = 1)
  {lo wd : Fin 3 → ℕ → ℝ} {σ : Fin 3 → ℕ → Bool}

include hp in
theorem sum_slot_eq {m : ℕ} (hm : m < N) {u : ℝ} (hu : u ∈ slot p m) (g : ℕ → ℝ → ℝ) :
    ∑ m' ∈ Finset.range N, (slot p m').indicator (g m') u = g m u := by
  rw [Finset.sum_eq_single m]
  · exact indicator_of_mem hu _
  · intro b hb hbm
    apply indicator_of_notMem
    intro hb'
    exact hbm (slot_disj hp (Finset.mem_range.1 hb) hm hb' hu)
  · intro h; exact absurd (Finset.mem_range.2 hm) h

include hp in
theorem Xc_eq {W : Ω → ℝ} {ω : Ω} {m : ℕ} (hm : m < N) (hu : W ω ∈ slot p m) (c : Fin 3) :
    Xc N p lo wd σ W c ω = cellV (lo c m) (wd c m) (σ c m) ((W ω - cum p m) / p m) :=
  sum_slot_eq hp hm hu (fun m' u => cellV (lo c m') (wd c m') (σ c m') ((u - cum p m') / p m'))

include hp hsum in
theorem law_Xc {W : Ω → ℝ} (hW : Measurable W) (hW01 : ∀ ω, W ω ∈ Ioo (0:ℝ) 1)
    (hmap : P.map W = volume.restrict (Ioo 0 1)) (hwd : ∀ c m, 0 ≤ wd c m) (c : Fin 3) (x : ℝ) :
    P.real {ω | Xc N p lo wd σ W c ω ≤ x} =
      ∑ m ∈ Finset.range N, p m * cellG (lo c m) (wd c m) x := by
  set f : ℕ → Set Ω := fun m =>
    W ⁻¹' (slot p m ∩ {u | cellV (lo c m) (wd c m) (σ c m) ((u - cum p m) / p m) ≤ x})
  have e : {ω | Xc N p lo wd σ W c ω ≤ x} = ⋃ m ∈ Finset.range N, f m := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop, f, mem_preimage,
      mem_inter_iff]
    constructor
    · intro h
      obtain ⟨m, hm, hu⟩ := cover hp hsum (hW01 ω).1.le (hW01 ω).2
      exact ⟨m, hm, hu, by rw [← Xc_eq hp hm hu c]; exact h⟩
    · rintro ⟨m, hm, hu, h⟩
      rw [Xc_eq hp hm hu c]; exact h
  have hfm : ∀ m, MeasurableSet (f m) := by
    intro m
    exact hW (measurableSet_Ico.inter (measurableSet_le
      ((continuous_cellV _ _ _).measurable.comp ((measurable_id.sub_const _).div_const _))
      measurable_const))
  rw [e, measureReal_biUnion_finset]
  · apply Finset.sum_congr rfl
    intro m hm
    have hm' := Finset.mem_range.1 hm
    have hs : slot p m = Ico (cum p m) (cum p m + p m) := by rw [slot, cum_succ]
    simp only [f]
    rw [hs]
    exact slot_mass hW hmap (cum_nonneg hp hm'.le) (hp m hm')
      (by rw [← cum_succ]; exact cum_le_one hp hsum hm') _ _ _ (hwd c m) _
  · intro i hi j hj hij
    refine Set.disjoint_left.mpr fun ω h1 h2 => hij ?_
    exact slot_disj hp (Finset.mem_coe.1 hi |> Finset.mem_range.1)
      (Finset.mem_coe.1 hj |> Finset.mem_range.1) h1.1 h2.1
  · intro m _; exact hfm m

end lifted

/-! ### integrals over a slot -/

theorem ae_eq_Icc_of_between {a b : ℝ} (hab : a ≤ b) {s : Set ℝ} (hs : MeasurableSet s)
    (h1 : Ioo a b ⊆ s) (h2 : s ⊆ Icc a b) : s =ᵐ[volume] Icc a b := by
  apply ae_eq_of_subset_of_measure_ge h2 _ hs.nullMeasurableSet measure_Icc_lt_top.ne
  rw [Real.volume_Icc, ← Real.volume_Ioo]
  exact measure_mono h1

theorem integral_indicator_W {W : Ω → ℝ} (hW : Measurable W)
    (hmap : P.map W = volume.restrict (Ioo 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ ω, (Ico a b).indicator g (W ω) ∂P = ∫ u in a..b, g u := by
  rw [← integral_map hW.aemeasurable
    (hg.measurable.indicator measurableSet_Ico).aestronglyMeasurable, hmap,
    setIntegral_indicator measurableSet_Ico]
  have hae : Ioo (0:ℝ) 1 ∩ Ico a b =ᵐ[volume] Icc a b := by
    apply ae_eq_Icc_of_between hab (measurableSet_Ioo.inter measurableSet_Ico)
    · intro u hu
      exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, hu.1.le, hu.2⟩
    · intro u hu; exact ⟨hu.2.1, hu.2.2.le⟩
  rw [setIntegral_congr_set hae, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

theorem integral_affine (α β a b : ℝ) :
    ∫ u in a..b, (α + β * u) = α * (b - a) + β * ((b ^ 2 - a ^ 2) / 2) := by
  rw [intervalIntegral.integral_add (f := fun _ => α) (g := fun u => β * u) intervalIntegrable_const
    ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp [smul_eq_mul]; ring

theorem integral_chord (a p f0 f1 : ℝ) (hp : 0 < p) :
    ∫ u in a..(a + p), ((1 - (u - a) / p) * f0 + ((u - a) / p) * f1) = p * (f0 + f1) / 2 := by
  have e : (fun u => (1 - (u - a) / p) * f0 + ((u - a) / p) * f1) =
      fun u => (f0 + a * (f0 - f1) / p) + ((f1 - f0) / p) * u := by
    funext u; field_simp; ring
  rw [e, integral_affine]
  field_simp; ring

/-! ### the stop-loss bound -/

/-- stop-loss of the slot's sum at position r ∈ {0,1} -/
def fch (lo wd : Fin 3 → ℕ → ℝ) (σ : Fin 3 → ℕ → Bool) (t : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  stop t (cellV (lo 0 m) (wd 0 m) (σ 0 m) r + cellV (lo 1 m) (wd 1 m) (σ 1 m) r +
    cellV (lo 2 m) (wd 2 m) (σ 2 m) r)

theorem stop_chord (t A B s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    stop t ((1 - s) * A + s * B) ≤ (1 - s) * stop t A + s * stop t B := by
  unfold stop
  have a1 : (1 - s) * (A - t) ≤ (1 - s) * max (A - t) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  have a2 : s * (B - t) ≤ s * max (B - t) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) h0
  have a3 : 0 ≤ (1 - s) * max (A - t) 0 := mul_nonneg (by linarith) (le_max_right _ _)
  have a4 : 0 ≤ s * max (B - t) 0 := mul_nonneg h0 (le_max_right _ _)
  apply max_le <;> nlinarith

theorem abs_cellV_le (lo wd : ℝ) (σ : Bool) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |cellV lo wd σ s| ≤ |lo| + |wd| := by
  unfold cellV
  have hq : |(if σ then s else 1 - s)| ≤ 1 := by
    cases σ <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      rw [abs_le] <;> constructor <;> linarith
  calc |lo + wd * (if σ then s else 1 - s)| ≤ |lo| + |wd * (if σ then s else 1 - s)| :=
        abs_add_le _ _
    _ ≤ |lo| + |wd| := by
        rw [abs_mul]; gcongr; exact mul_le_of_le_one_right (abs_nonneg _) hq

section bound
variable {N : ℕ} {p : ℕ → ℝ} (hp : ∀ m < N, 0 < p m) (hsum : cum p N = 1)
  {lo wd : Fin 3 → ℕ → ℝ} {σ : Fin 3 → ℕ → Bool}

theorem s_mem {m : ℕ} {u : ℝ} (hpm : 0 < p m) (hu : u ∈ slot p m) :
    0 ≤ (u - cum p m) / p m ∧ (u - cum p m) / p m ≤ 1 := by
  have hs : slot p m = Ico (cum p m) (cum p m + p m) := by rw [slot, cum_succ]
  rw [hs] at hu
  exact ⟨div_nonneg (by linarith [hu.1]) hpm.le, by rw [div_le_one hpm]; linarith [hu.2]⟩

include hp in
theorem abs_Xc_le {W : Ω → ℝ} (c : Fin 3) (ω : Ω) :
    |Xc N p lo wd σ W c ω| ≤ ∑ m ∈ Finset.range N, (|lo c m| + |wd c m|) := by
  unfold Xc
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  unfold piece
  by_cases hu : W ω ∈ slot p m
  · rw [indicator_of_mem hu]
    obtain ⟨h0, h1⟩ := s_mem (hp m (Finset.mem_range.1 hm)) hu
    exact abs_cellV_le _ _ _ h0 h1
  · rw [indicator_of_notMem hu, abs_zero]; positivity

include hp hsum in
theorem stopLoss_le {W : Ω → ℝ} (hW : Measurable W) (hW01 : ∀ ω, W ω ∈ Ioo (0:ℝ) 1)
    (hmap : P.map W = volume.restrict (Ioo 0 1)) (t : ℝ) :
    stopLoss P (Xc N p lo wd σ W) t ≤
      ∑ m ∈ Finset.range N, p m * (fch lo wd σ t m 0 + fch lo wd σ t m 1) / 2 := by
  set X := Xc N p lo wd σ W
  set chord : ℕ → ℝ → ℝ := fun m u =>
    (1 - (u - cum p m) / p m) * fch lo wd σ t m 0 + ((u - cum p m) / p m) * fch lo wd σ t m 1
  have hchord : ∀ m, Continuous (chord m) := fun m => by simp only [chord]; fun_prop
  -- pointwise chord bound
  have hpt : ∀ ω, stop t (X 0 ω + X 1 ω + X 2 ω) ≤
      ∑ m ∈ Finset.range N, (slot p m).indicator (chord m) (W ω) := by
    intro ω
    obtain ⟨m, hm, hu⟩ := cover hp hsum (hW01 ω).1.le (hW01 ω).2
    rw [sum_slot_eq hp hm hu chord]
    simp only [X, Xc_eq hp hm hu, chord, fch]
    set s := (W ω - cum p m) / p m
    obtain ⟨h0, h1⟩ := s_mem (hp m hm) hu
    rw [cellV_affine (lo 0 m), cellV_affine (lo 1 m), cellV_affine (lo 2 m)]
    have := stop_chord t
      (cellV (lo 0 m) (wd 0 m) (σ 0 m) 0 + cellV (lo 1 m) (wd 1 m) (σ 1 m) 0 +
        cellV (lo 2 m) (wd 2 m) (σ 2 m) 0)
      (cellV (lo 0 m) (wd 0 m) (σ 0 m) 1 + cellV (lo 1 m) (wd 1 m) (σ 1 m) 1 +
        cellV (lo 2 m) (wd 2 m) (σ 2 m) 1) s h0 h1
    convert this using 2; ring
  -- integrability
  have hXm : ∀ c, Measurable (X c) := measurable_Xc N p lo wd σ hW
  have hL : Integrable (fun ω => stop t (X 0 ω + X 1 ω + X 2 ω)) P := by
    set K : Fin 3 → ℝ := fun c => ∑ m ∈ Finset.range N, (|lo c m| + |wd c m|)
    refine Integrable.of_bound (C := K 0 + K 1 + K 2 + |t|) ?_ (Eventually.of_forall fun ω => ?_)
    · exact ((((hXm 0).add (hXm 1)).add (hXm 2)).sub_const t |>.max measurable_const).aestronglyMeasurable
    · have b0 := abs_Xc_le hp (lo := lo) (wd := wd) (σ := σ) (W := W) 0 ω
      have b1 := abs_Xc_le hp (lo := lo) (wd := wd) (σ := σ) (W := W) 1 ω
      have b2 := abs_Xc_le hp (lo := lo) (wd := wd) (σ := σ) (W := W) 2 ω
      simp only [Real.norm_eq_abs, stop]
      rw [abs_of_nonneg (le_max_right _ _)]
      apply max_le
      · have := abs_add_three (X 0 ω) (X 1 ω) (X 2 ω)
        linarith [le_abs_self (X 0 ω + X 1 ω + X 2 ω), neg_abs_le t]
      · positivity
  have hR : ∀ m ∈ Finset.range N,
      Integrable (fun ω => (slot p m).indicator (chord m) (W ω)) P := by
    intro m hm
    have hpm := hp m (Finset.mem_range.1 hm)
    refine Integrable.of_bound (C := |fch lo wd σ t m 0| + |fch lo wd σ t m 1|)
      (((hchord m).measurable.indicator measurableSet_Ico).comp hW).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    by_cases hu : W ω ∈ slot p m
    · rw [indicator_of_mem hu]
      obtain ⟨h0, h1⟩ := s_mem hpm hu
      simp only [chord]
      set s := (W ω - cum p m) / p m
      calc |(1 - s) * fch lo wd σ t m 0 + s * fch lo wd σ t m 1|
          ≤ |(1 - s) * fch lo wd σ t m 0| + |s * fch lo wd σ t m 1| := abs_add_le _ _
        _ = (1 - s) * |fch lo wd σ t m 0| + s * |fch lo wd σ t m 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - s), abs_of_nonneg h0]
        _ ≤ |fch lo wd σ t m 0| + |fch lo wd σ t m 1| := by
            nlinarith [abs_nonneg (fch lo wd σ t m 0), abs_nonneg (fch lo wd σ t m 1)]
    · rw [indicator_of_notMem hu, abs_zero]; positivity
  unfold stopLoss
  calc ∫ ω, stop t (X 0 ω + X 1 ω + X 2 ω) ∂P
      ≤ ∫ ω, ∑ m ∈ Finset.range N, (slot p m).indicator (chord m) (W ω) ∂P :=
        integral_mono hL (integrable_finsetSum _ hR) hpt
    _ = ∑ m ∈ Finset.range N, ∫ ω, (slot p m).indicator (chord m) (W ω) ∂P :=
        integral_finsetSum _ hR
    _ = ∑ m ∈ Finset.range N, p m * (fch lo wd σ t m 0 + fch lo wd σ t m 1) / 2 := by
        apply Finset.sum_congr rfl
        intro m hm
        have hm' := Finset.mem_range.1 hm
        have hpm := hp m hm'
        have hs : slot p m = Ico (cum p m) (cum p m + p m) := by rw [slot, cum_succ]
        rw [hs, integral_indicator_W hW hmap (cum_nonneg hp hm'.le) (by linarith)
          (by rw [← cum_succ]; exact cum_le_one hp hsum hm') (hchord m)]
        exact integral_chord _ _ _ _ hpm

end bound

end CxwEngine

#print axioms CxwEngine.law_Xc
#print axioms CxwEngine.stopLoss_le
