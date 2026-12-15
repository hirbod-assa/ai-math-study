/-
ri:two, general part (Proposition "two-state classes are free", APPROACH/claims/ri.tex l.62-69; proof
APPROACH/proofs/ri.tex l.173-181). The exact instance is checked in ri_two.lean.

Statement in words (general part). For n ≥ 3, H = σ Φ(γ_1/σ) + G(σ, γ_3, ..., γ_n), σ = γ_1 + γ_2, with Φ, G
strictly convex, continuous, C^1 inside, satisfies (H) and {1,2} is invariant; if Φ is not binary entropy plus
affine, the invariance class of state 1 is exactly {1,2}.

Lean (states 0-indexed: the document's 1, 2 are Lean 0, 1). Imports the modules ri2/lib/RiCore, RiT1a, RiLog.
  * `merge γ` = (σ, 0, γ_2, ..., γ_{n-1}): the cell masses of the partition {0,1}, {2}, ..., {n-1}, written as a
    point of the face F = {m ∈ Δ n : m_1 = 0} of the simplex (F is the simplex of cell masses, Δ_{n-1}).
    `G : (Fin n → ℝ) → ℝ` is a function on F; "G strictly convex, continuous, C^1 inside" is
    `StrictConvexOn ℝ F G`, `ContinuousOn G F`, and G agrees on the relative interior riF of F with a function
    differentiable on an open set containing riF (`DiffOnRiF`; C^1 is not needed, differentiability suffices).
  * Φ: strictly convex and continuous on [0,1], differentiable on (0,1) (C^1 not needed).
  * `Hg Φ G γ = (γ_0+γ_1) Φ(γ_0/(γ_0+γ_1)) + G(merge γ)` (the first term is 0 at σ = 0).
  * (H) = StrictConvexOn ℝ (Δ n) H ∧ ContinuousOn H (Δ n) ∧ DiffOnS H, as in ri_T1a.lean.
  * Binary entropy plus affine: ∃ κ c1 c0, ∀ t ∈ [0,1], Φ t = κ (t log t + (1-t) log(1-t)) + c1 t + c0.
  * The invariance class of state 0: {w | w = 0 ∨ Invariant H 0 w}.
Main theorem `two_general`: (H) holds for Hg, {0,1} is invariant, and if Φ is not binary entropy plus affine,
the invariance class of state 0 is exactly {0,1}. Also `entropy_of_inv` (if some {0,w} or {1,w}, w ≥ 2, is
invariant then Φ is binary entropy plus affine on [0,1]).
Differences: hypotheses weaker than printed (differentiable instead of C^1); none otherwise.
-/
import RiLog

open Finset Filter Topology

noncomputable section
namespace RiTwoGen
open LPB2 RiT1a RiLog

variable {n : ℕ}

lemma convex_Delta (n : ℕ) : Convex ℝ (Δ n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun w => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 w; have := hy.1 w; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2]
    linarith

/-- cell masses of the partition `{0,1}, {2}, …` as a point of the face `{m_1 = 0}` -/
def merge (hn : 2 ≤ n) (γ : Fin n → ℝ) : Fin n → ℝ :=
  γ + γ ⟨1, by omega⟩ • (Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, by omega⟩ 1)

def Face (hn : 2 ≤ n) : Set (Fin n → ℝ) := {m | m ∈ Δ n ∧ m ⟨1, by omega⟩ = 0}
def riFace (hn : 2 ≤ n) : Set (Fin n → ℝ) :=
  {m | m ∈ Face hn ∧ ∀ w : Fin n, w ≠ ⟨1, by omega⟩ → 0 < m w}

def DiffOnRiF (hn : 2 ≤ n) (G : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ U : Set (Fin n → ℝ), IsOpen U ∧ riFace hn ⊆ U ∧
    ∃ G' : (Fin n → ℝ) → ℝ, DifferentiableOn ℝ G' U ∧ Set.EqOn G G' (riFace hn)

def Hg (hn : 2 ≤ n) (Φ : ℝ → ℝ) (G : (Fin n → ℝ) → ℝ) (γ : Fin n → ℝ) : ℝ :=
  (γ ⟨0, by omega⟩ + γ ⟨1, by omega⟩) * Φ (γ ⟨0, by omega⟩ / (γ ⟨0, by omega⟩ + γ ⟨1, by omega⟩)) +
    G (merge hn γ)

section
variable (hn : 2 ≤ n)

local notation "i0" => (⟨0, by omega⟩ : Fin n)
local notation "i1" => (⟨1, by omega⟩ : Fin n)

lemma i01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]

lemma merge_0 (γ : Fin n → ℝ) : merge hn γ i0 = γ i0 + γ i1 := by
  simp [merge, Pi.single_apply, i01 hn]
lemma merge_1 (γ : Fin n → ℝ) : merge hn γ i1 = 0 := by
  simp [merge, Pi.single_apply, (i01 hn).symm]
lemma merge_o (γ : Fin n → ℝ) {w : Fin n} (h0 : w ≠ i0) (h1 : w ≠ i1) : merge hn γ w = γ w := by
  simp [merge, Pi.single_apply, h0, h1]

lemma merge_affine (x y : Fin n → ℝ) (a b : ℝ) :
    merge hn (a • x + b • y) = a • merge hn x + b • merge hn y := by
  funext w; simp only [merge, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

lemma merge_continuous : Continuous (merge hn) := by unfold merge; fun_prop

lemma merge_mem {γ : Fin n → ℝ} (hγ : γ ∈ Δ n) : merge hn γ ∈ Face hn := by
  refine ⟨⟨fun w => ?_, ?_⟩, merge_1 hn γ⟩
  · by_cases h0 : w = i0
    · rw [h0, merge_0]; exact add_nonneg (hγ.1 _) (hγ.1 _)
    · by_cases h1 : w = i1
      · rw [h1, merge_1]
      · rw [merge_o hn γ h0 h1]; exact hγ.1 w
  · have : ∑ w, merge hn γ w = ∑ w, γ w := by
      simp only [merge, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]
      ring
    rw [this]; exact hγ.2

lemma merge_ri {γ : Fin n → ℝ} (hγ : γ ∈ S n) : merge hn γ ∈ riFace hn := by
  refine ⟨merge_mem hn (S_sub_Δ hγ), fun w hw => ?_⟩
  by_cases h0 : w = i0
  · rw [h0, merge_0]; exact add_pos (hγ.1 _) (hγ.1 _)
  · rw [merge_o hn γ h0 hw]; exact hγ.1 w

/-- the merge depends only on `σ` and the outside coordinates -/
lemma merge_eq (γ : Fin n → ℝ) :
    merge hn γ = outside i0 i1 γ + (γ i0 + γ i1) • (Pi.single i0 1 : Fin n → ℝ) := by
  funext w
  by_cases h0 : w = i0
  · subst h0; simp [merge_0, outside]
  · by_cases h1 : w = i1
    · subst h1; simp [merge_1, outside, Pi.single_apply, (i01 hn).symm]
    · simp [merge_o hn γ h0 h1, outside, h0, h1, Pi.single_apply]

/-- the perspective part is convex along chords -/
lemma persp_le {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Icc 0 1) Φ) {x y : Fin n → ℝ} (hx : x ∈ Δ n)
    (hy : y ∈ Δ n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x i0 + b * y i0 + (a * x i1 + b * y i1)) *
        Φ ((a * x i0 + b * y i0) / (a * x i0 + b * y i0 + (a * x i1 + b * y i1)))
      ≤ a * ((x i0 + x i1) * Φ (x i0 / (x i0 + x i1))) +
        b * ((y i0 + y i1) * Φ (y i0 / (y i0 + y i1))) := by
  set sx := x i0 + x i1 with hsx
  set sy := y i0 + y i1 with hsy
  have hsx0 : 0 ≤ sx := add_nonneg (hx.1 _) (hx.1 _)
  have hsy0 : 0 ≤ sy := add_nonneg (hy.1 _) (hy.1 _)
  have hsz : a * x i0 + b * y i0 + (a * x i1 + b * y i1) = a * sx + b * sy := by rw [hsx, hsy]; ring
  rw [hsz]
  set sz := a * sx + b * sy with hszdef
  have hsz0 : 0 ≤ sz := by positivity
  rcases hsz0.lt_or_eq with hpos | hzero
  · have hmem : ∀ z ∈ Δ n, z i0 / (z i0 + z i1) ∈ Set.Icc (0:ℝ) 1 := by
      intro z hz
      refine ⟨div_nonneg (hz.1 _) (add_nonneg (hz.1 _) (hz.1 _)), ?_⟩
      rcases (add_nonneg (hz.1 i0) (hz.1 i1)).lt_or_eq with h | h
      · exact (div_le_one h).mpr (by linarith [hz.1 i1])
      · rw [← h, div_zero]; norm_num
    set l := a * sx / sz; set m := b * sy / sz
    have hl0 : 0 ≤ l := by positivity
    have hm0 : 0 ≤ m := by positivity
    have hlm : l + m = 1 := by
      have : l + m = (a * sx + b * sy) / sz := by simp only [l, m]; ring
      rw [this, ← hszdef, div_self hpos.ne']
    have hlx : l * (x i0 / sx) = a * x i0 / sz := by
      rcases hsx0.lt_or_eq with h | h
      · simp only [l]; field_simp
      · have : x i0 = 0 := by linarith [hx.1 i0, hx.1 i1]
        simp [l, ← h, this]
    have hmy : m * (y i0 / sy) = b * y i0 / sz := by
      rcases hsy0.lt_or_eq with h | h
      · simp only [m]; field_simp
      · have : y i0 = 0 := by linarith [hy.1 i0, hy.1 i1]
        simp [m, ← h, this]
    have hJ := hΦ.2 (hmem x hx) (hmem y hy) hl0 hm0 hlm
    simp only [smul_eq_mul] at hJ
    have harg : l * (x i0 / sx) + m * (y i0 / sy) = (a * x i0 + b * y i0) / sz := by
      rw [hlx, hmy]; field_simp
    rw [harg] at hJ
    have := mul_le_mul_of_nonneg_left hJ hsz0
    have e : sz * (l * Φ (x i0 / sx) + m * Φ (y i0 / sy)) =
        a * (sx * Φ (x i0 / sx)) + b * (sy * Φ (y i0 / sy)) := by
      simp only [l, m]; field_simp
    linarith
  · rw [← hzero, zero_mul]
    have h1 : a * sx = 0 := by linarith [mul_nonneg ha hsx0, mul_nonneg hb hsy0]
    have h2 : b * sy = 0 := by linarith [mul_nonneg ha hsx0, mul_nonneg hb hsy0]
    have e1 : a * (sx * Φ (x i0 / sx)) = 0 := by rw [← mul_assoc, h1, zero_mul]
    have e2 : b * (sy * Φ (y i0 / sy)) = 0 := by rw [← mul_assoc, h2, zero_mul]
    rw [e1, e2, add_zero]

end

/-- (H) for `Hg` -/
theorem Hg_H (hn : 2 ≤ n) {Φ : ℝ → ℝ} {G : (Fin n → ℝ) → ℝ}
    (hΦs : StrictConvexOn ℝ (Set.Icc 0 1) Φ) (hΦc : ContinuousOn Φ (Set.Icc 0 1))
    (hΦd : ∀ t ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ Φ t)
    (hGs : StrictConvexOn ℝ (Face hn) G) (hGc : ContinuousOn G (Face hn)) (hGd : DiffOnRiF hn G) :
    StrictConvexOn ℝ (Δ n) (Hg hn Φ G) ∧ ContinuousOn (Hg hn Φ G) (Δ n) ∧ DiffOnS (Hg hn Φ G) := by
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set i1 : Fin n := ⟨1, by omega⟩ with hi1
  have h01 : i0 ≠ i1 := i01 hn
  refine ⟨⟨convex_Delta n, ?_⟩, ?_, ?_⟩
  · -- strict convexity
    intro x hx y hy hxy a b ha hb hab
    have hz : a • x + b • y ∈ Δ n := convex_Delta n hx hy ha.le hb.le hab
    have hP := persp_le hn hΦs.convexOn hx hy ha.le hb.le hab
    simp only [Hg, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hP ⊢
    rw [merge_affine hn x y a b]
    by_cases hm : merge hn x = merge hn y
    · -- same cell masses: strictness from Φ
      rw [hm, ← add_smul, hab, one_smul]
      have hσ : x i0 + x i1 = y i0 + y i1 := by
        have h1 := merge_0 hn x; have h2 := merge_0 hn y; rw [hm] at h1; linarith
      have hne0 : x i0 ≠ y i0 := by
        intro h0
        apply hxy
        funext w
        by_cases hw0 : w = i0
        · rw [hw0, h0]
        · by_cases hw1 : w = i1
          · rw [hw1]; linarith
          · have h1 := merge_o hn x hw0 hw1; have h2 := merge_o hn y hw0 hw1
            rw [hm] at h1; linarith
      set s := x i0 + x i1 with hs
      have hspos : 0 < s := by
        rcases (add_nonneg (hx.1 i0) (hx.1 i1)).lt_or_eq with h | h
        · exact h
        · exfalso; apply hne0
          have : x i0 = 0 := by linarith [hx.1 i0, hx.1 i1]
          have : y i0 = 0 := by linarith [hy.1 i0, hy.1 i1]
          linarith
      have hmx : x i0 / s ∈ Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg (hx.1 _) hspos.le, (div_le_one hspos).mpr (by linarith [hx.1 i1])⟩
      have hmy : y i0 / s ∈ Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg (hy.1 _) hspos.le, (div_le_one hspos).mpr (by rw [hσ]; linarith [hy.1 i1])⟩
      have hne : x i0 / s ≠ y i0 / s := by
        intro h; apply hne0; field_simp at h; linarith
      have hstr := hΦs.2 hmx hmy hne ha hb hab
      simp only [smul_eq_mul] at hstr
      have hsz : a * x i0 + b * y i0 + (a * x i1 + b * y i1) = s := by
        rw [hs]; have : y i0 + y i1 = s := hσ.symm.trans rfl |>.trans rfl; nlinarith
      have harg : (a * x i0 + b * y i0) / s = a * (x i0 / s) + b * (y i0 / s) := by
        field_simp
      rw [hsz, harg, ← hσ]
      have := mul_lt_mul_of_pos_left hstr hspos
      have hG : a * G (merge hn y) + b * G (merge hn y) = G (merge hn y) := by
        rw [← add_mul, hab, one_mul]
      have e1 : s * (a * Φ (x i0 / s) + b * Φ (y i0 / s)) =
          a * (s * Φ (x i0 / s)) + b * (s * Φ (y i0 / s)) := by ring
      linarith
    · have hg := hGs.2 (merge_mem hn hx) (merge_mem hn hy) hm ha hb hab
      simp only [smul_eq_mul] at hg
      linarith
  · -- continuity
    have hpers : ContinuousOn (fun γ : Fin n → ℝ => (γ i0 + γ i1) * Φ (γ i0 / (γ i0 + γ i1))) (Δ n) := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hΦc
      have hmem : ∀ z ∈ Δ n, z i0 / (z i0 + z i1) ∈ Set.Icc (0:ℝ) 1 := by
        intro z hz
        refine ⟨div_nonneg (hz.1 _) (add_nonneg (hz.1 _) (hz.1 _)), ?_⟩
        rcases (add_nonneg (hz.1 i0) (hz.1 i1)).lt_or_eq with h | h
        · exact (div_le_one h).mpr (by linarith [hz.1 i1])
        · rw [← h, div_zero]; norm_num
      intro p hp
      have hσc : Continuous (fun γ : Fin n → ℝ => γ i0 + γ i1) := by fun_prop
      rcases (add_nonneg (hp.1 i0) (hp.1 i1)).lt_or_eq with hσ | hσ
      · have hr : ContinuousWithinAt (fun γ : Fin n → ℝ => γ i0 / (γ i0 + γ i1)) (Δ n) p :=
          ((continuous_apply i0).continuousAt.div hσc.continuousAt hσ.ne').continuousWithinAt
        have hΦw : ContinuousWithinAt (fun γ : Fin n → ℝ => Φ (γ i0 / (γ i0 + γ i1))) (Δ n) p :=
          (hΦc (p i0 / (p i0 + p i1)) (hmem p hp)).comp
            (f := fun γ : Fin n → ℝ => γ i0 / (γ i0 + γ i1)) hr (fun z hz => hmem z hz)
        exact hσc.continuousAt.continuousWithinAt.mul hΦw
      · rw [ContinuousWithinAt, ← hσ, zero_mul]
        have hT : Tendsto (fun γ : Fin n → ℝ => γ i0 + γ i1) (𝓝[Δ n] p) (𝓝 0) := by
          rw [hσ]; exact (hσc.tendsto p).mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ (hT.mul_const M |>.trans (by rw [zero_mul]))
        filter_upwards [self_mem_nhdsWithin] with γ hγ
        have hs0 : 0 ≤ γ i0 + γ i1 := add_nonneg (hγ.1 _) (hγ.1 _)
        rw [norm_mul, Real.norm_of_nonneg hs0]
        exact mul_le_mul_of_nonneg_left (hM _ (hmem γ hγ)) hs0
    have hG' : ContinuousOn (fun γ => G (merge hn γ)) (Δ n) :=
      hGc.comp (merge_continuous hn).continuousOn (fun γ hγ => merge_mem hn hγ)
    exact hpers.add hG'
  · -- differentiability on the open simplex
    obtain ⟨U', hU', hriU, G', hG'd, hGG'⟩ := hGd
    refine ⟨{γ | 0 < γ i0 ∧ 0 < γ i1} ∩ merge hn ⁻¹' U', ?_, fun γ hγ => ⟨⟨hγ.1 _, hγ.1 _⟩,
      hriU (merge_ri hn hγ)⟩,
      fun γ => (γ i0 + γ i1) * Φ (γ i0 / (γ i0 + γ i1)) + G' (merge hn γ), ?_, fun γ hγ => ?_⟩
    · refine IsOpen.inter ?_ (hU'.preimage (merge_continuous hn))
      exact (isOpen_lt continuous_const (continuous_apply i0)).inter
        (isOpen_lt continuous_const (continuous_apply i1))
    · intro γ hγ
      have h0 := hγ.1.1; have h1 := hγ.1.2
      have hσ : 0 < γ i0 + γ i1 := add_pos h0 h1
      have ht : γ i0 / (γ i0 + γ i1) ∈ Set.Ioo (0:ℝ) 1 :=
        ⟨div_pos h0 hσ, (div_lt_one hσ).mpr (by linarith)⟩
      have hd1 : DifferentiableAt ℝ (fun γ : Fin n → ℝ => γ i0 / (γ i0 + γ i1)) γ := by
        have ha : DifferentiableAt ℝ (fun γ : Fin n → ℝ => γ i0) γ := by fun_prop
        have hb : DifferentiableAt ℝ (fun γ : Fin n → ℝ => γ i0 + γ i1) γ := by fun_prop
        have hne : γ i0 + γ i1 ≠ 0 := hσ.ne'
        fun_prop (disch := exact hne)
      have hd2 : DifferentiableAt ℝ (fun γ : Fin n → ℝ => Φ (γ i0 / (γ i0 + γ i1))) γ :=
        (hΦd _ ht).comp γ hd1
      have hd3 : DifferentiableAt ℝ (fun γ : Fin n → ℝ => G' (merge hn γ)) γ := by
        have hmd : DifferentiableAt ℝ (merge hn) γ := by unfold merge; fun_prop
        exact (hG'd.differentiableAt (hU'.mem_nhds hγ.2)).comp γ hmd
      have hd4 : DifferentiableAt ℝ (fun γ : Fin n → ℝ => γ i0 + γ i1) γ := by fun_prop
      exact ((hd4.mul hd2).add hd3).differentiableWithinAt
    · simp only [Hg]
      rw [hGG' (merge_ri hn hγ)]

lemma inv_symm {H : (Fin n → ℝ) → ℝ} {i j : Fin n} (h : Invariant H i j) : Invariant H j i := by
  intro m μ u π hμ hu hopt a
  exact (h m μ u π hμ (fun a => (hu a).symm) hopt a).symm

lemma D_swap {H : (Fin n → ℝ) → ℝ} (hreg : CkOnS 1 H) {x : Fin n → ℝ} (hx : x ∈ S n) (j k : Fin n) :
    D H k j x = - D H j k x := by
  have := hlin_of_C1 hreg x hx k j k
  rw [D_self] at this; linarith

lemma logform_inv (hn : 3 ≤ n) {H : (Fin n → ℝ) → ℝ} (hconv : StrictConvexOn ℝ (Δ n) H)
    (hdiff : DiffOnS H) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : Invariant H i j) (h2 : Invariant H j k) :
    ∃ κ β1 β2 : ℝ, ∀ x ∈ S n, D H i j x = κ * Real.log (x i / x j) + β1 ∧
      D H j k x = κ * Real.log (x j / x k) + β2 := by
  have hreg : CkOnS 1 H := ckOnS1_of_diff (Fin.pos i) hconv.convexOn hdiff
  obtain ⟨a1, -, c1, -⟩ := T214 hconv hreg hij
  obtain ⟨a2, -, -, -⟩ := T214 hconv hreg hjk
  obtain ⟨ψ, hψ⟩ := a2 h2
  exact logform_C1 hn hreg hij hjk hik (c1 (a1 h1)) hψ

/-- `Hg` has the pair form for `{0,1}` -/
lemma Hg_pairForm (hn : 2 ≤ n) {Φ : ℝ → ℝ} (G : (Fin n → ℝ) → ℝ) (hΦs : StrictConvexOn ℝ (Set.Icc 0 1) Φ) :
    PairForm (Hg hn Φ G) ⟨0, by omega⟩ ⟨1, by omega⟩ (Set.Icc 0 1) (Δ n) := by
  refine ⟨Φ, fun s o => G (o + s • (Pi.single ⟨0, by omega⟩ 1 : Fin n → ℝ)), hΦs, fun x _ => ?_⟩
  simp only [Hg]
  rw [merge_eq hn x]

/-- if `{0,w}` (or `{1,w}`) is invariant for some `w ≥ 2`, then `Φ` is binary entropy plus affine -/
theorem entropy_of_inv (hn : 3 ≤ n) {Φ : ℝ → ℝ} {G : (Fin n → ℝ) → ℝ}
    (hΦs : StrictConvexOn ℝ (Set.Icc 0 1) Φ) (hΦc : ContinuousOn Φ (Set.Icc 0 1))
    (hΦd : ∀ t ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ Φ t)
    (hGs : StrictConvexOn ℝ (Face (by omega : 2 ≤ n)) G) (hGc : ContinuousOn G (Face (by omega : 2 ≤ n)))
    (hGd : DiffOnRiF (by omega : 2 ≤ n) G) {w : Fin n} (hw0 : w ≠ ⟨0, by omega⟩) (hw1 : w ≠ ⟨1, by omega⟩)
    (hinv : Invariant (Hg (by omega) Φ G) ⟨0, by omega⟩ w ∨ Invariant (Hg (by omega) Φ G) ⟨1, by omega⟩ w) :
    ∃ κ c1 c0 : ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1,
      Φ t = κ * (t * Real.log t + (1 - t) * Real.log (1 - t)) + c1 * t + c0 := by
  have hn2 : 2 ≤ n := by omega
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set i1 : Fin n := ⟨1, by omega⟩ with hi1
  have h01 : i0 ≠ i1 := i01 hn2
  set H := Hg hn2 Φ G with hH
  obtain ⟨hconv, hcont, hdiff⟩ := Hg_H hn2 hΦs hΦc hΦd hGs hGc hGd
  have hreg : CkOnS 1 H := ckOnS1_of_diff (by omega) hconv.convexOn hdiff
  have hinv01 : Invariant H i0 i1 := invariant_of_pairForm h01 (Hg_pairForm hn2 G hΦs)
  -- `D_{01} H = Φ'(t)` on the open simplex
  have hD01 : ∀ x ∈ S n, D H i0 i1 x = deriv Φ (x i0 / (x i0 + x i1)) := by
    intro x hx
    set σ := x i0 + x i1 with hσdef
    have hσ : 0 < σ := add_pos (hx.1 _) (hx.1 _)
    have ht : x i0 / σ ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos (hx.1 _) hσ, (div_lt_one hσ).mpr (by linarith [hx.1 i1])⟩
    have hΦ := (hΦd _ ht).hasDerivAt
    have hr : HasDerivAt (fun s : ℝ => (x i0 + s) / σ) (1 / σ) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_add (x i0)).div_const σ
    have hr0 : (x i0 + 0) / σ = x i0 / σ := by simp
    have hΦ' : HasDerivAt Φ (deriv Φ (x i0 / σ)) ((x i0 + 0) / σ) := by rw [hr0]; exact hΦ
    have hc := (hΦ'.comp (0:ℝ) hr).const_mul σ
    have hc2 := hc.add_const (G (merge hn2 x))
    have he : σ * (deriv Φ (x i0 / σ) * (1 / σ)) = deriv Φ (x i0 / σ) := by field_simp
    rw [he] at hc2
    have hev : (fun s : ℝ => H (x + s • e i0 i1)) =ᶠ[𝓝 0]
        (fun s => σ * (Φ ∘ fun s => (x i0 + s) / σ) s + G (merge hn2 x)) := by
      filter_upwards with s
      simp only [hH, Hg, Function.comp]
      have h0 : (x + s • e i0 i1) i0 = x i0 + s := by simp [e_i i0 i1 h01]
      have h1 : (x + s • e i0 i1) i1 = x i1 - s := by simp [e_j i0 i1 h01]; ring
      have hm : merge hn2 (x + s • e i0 i1) = merge hn2 x := by
        rw [merge_eq hn2, merge_eq hn2, outside_add_e, h0, h1]
        congr 2; ring
      rw [h0, h1, hm]
      have : x i0 + s + (x i1 - s) = σ := by rw [hσdef]; ring
      rw [this]
    unfold D
    rw [hev.deriv_eq]
    exact hc2.deriv
  -- the overlapping invariant pair gives the log form for `D_{01}`
  obtain ⟨κ, β, hlog⟩ : ∃ κ β : ℝ, ∀ x ∈ S n, D H i0 i1 x = κ * Real.log (x i0 / x i1) + β := by
    rcases hinv with h | h
    · -- pairs `{1,0}` and `{0,w}`
      obtain ⟨κ, β1, β2, hl⟩ := logform_inv hn hconv hdiff h01.symm (Ne.symm hw0) hw1.symm
        (inv_symm hinv01) h
      refine ⟨κ, -β1, fun x hx => ?_⟩
      rw [D_swap hreg hx i1 i0, (hl x hx).1]
      have hi := hx.1 i0; have hj := hx.1 i1
      rw [Real.log_div hj.ne' hi.ne', Real.log_div hi.ne' hj.ne']; ring
    · -- pairs `{0,1}` and `{1,w}`
      obtain ⟨κ, β1, β2, hl⟩ := logform_inv hn hconv hdiff h01 (Ne.symm hw1) (Ne.symm hw0) hinv01 h
      exact ⟨κ, β1, fun x hx => (hl x hx).1⟩
  -- a point with ratio `t`
  set w2 : Fin n := ⟨2, by omega⟩
  have h02 : i0 ≠ w2 := by simp [i0, w2, Fin.ext_iff]
  have h12 : i1 ≠ w2 := by simp [i1, w2, Fin.ext_iff]
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpt : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ x ∈ S n, x i0 / (x i0 + x i1) = t ∧ x i0 / x i1 = t / (1 - t) := by
    intro t ht
    refine ⟨P3 i0 i1 w2 (t * (3 / n / 2)) ((1 - t) * (3 / n / 2)) (3 / n / 2), ?_, ?_, ?_⟩
    · apply P3_mem h01 h12 h02 hn (mul_pos ht.1 (by positivity)) (mul_pos (by linarith [ht.2])
        (by positivity)) (by positivity)
      ring
    · rw [P3_i h01 h12 h02, P3_j h01 h12 h02]; field_simp; ring
    · rw [P3_i h01 h12 h02, P3_j h01 h12 h02]; field_simp
  have hΦ' : ∀ t ∈ Set.Ioo (0:ℝ) 1, deriv Φ t = κ * (Real.log t - Real.log (1 - t)) + β := by
    intro t ht
    obtain ⟨x, hx, h1, h2⟩ := hpt t ht
    have := (hD01 x hx).symm.trans (hlog x hx)
    rw [h1, h2, Real.log_div ht.1.ne' (by linarith [ht.2])] at this
    exact this
  -- integrate
  set E : ℝ → ℝ := fun t => Φ t - κ * (t * Real.log t + (1 - t) * Real.log (1 - t)) - β * t with hE
  have hEd : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt E 0 t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have ha : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log t + 1) t := by
      have := (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.1.ne')
      convert this using 1; field_simp [ht.1.ne']
    have hb : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - t) + 1)) t := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log h1t.ne').comp t h1
      have := h1.mul h2
      convert this using 1; field_simp [h1t.ne']; ring
    have hΦt := (hΦd t ht).hasDerivAt
    have := (hΦt.sub ((ha.add hb).const_mul κ)).sub ((hasDerivAt_id' t).const_mul β)
    convert this using 1
    rw [hΦ' t ht]; ring
  have hEc : ∀ t ∈ Set.Ioo (0:ℝ) 1, E t = E (1/2) := by
    intro t ht
    have hhalf : (1/2 : ℝ) ∈ Set.Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rcases lt_trichotomy t (1/2) with hlt | heq | hgt
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope E (fun _ => (0:ℝ)) hlt
        (fun s hs => (hEd s ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 hhalf.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => hEd s ⟨lt_trans ht.1 hs.1, lt_trans hs.2 hhalf.2⟩)
      have hne : (1/2 : ℝ) - t ≠ 0 := by linarith
      have h' := hcd.symm
      rw [div_eq_zero_iff] at h'
      rcases h' with h | h
      · linarith
      · exact absurd h hne
    · rw [heq]
    · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope E (fun _ => (0:ℝ)) hgt
        (fun s hs => (hEd s ⟨lt_of_lt_of_le hhalf.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => hEd s ⟨lt_trans hhalf.1 hs.1, lt_trans hs.2 ht.2⟩)
      have hne : t - 1/2 ≠ 0 := by linarith
      have h' := hcd.symm
      rw [div_eq_zero_iff] at h'
      rcases h' with h | h
      · linarith
      · exact absurd h hne
  -- E is continuous on `[0,1]`, so it is constant there
  have hEcont : ContinuousOn E (Set.Icc 0 1) := by
    have hl1 : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
    have hl2 : Continuous (fun t : ℝ => (1 - t) * Real.log (1 - t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact (hΦc.sub ((hl1.add hl2).const_mul κ).continuousOn).sub (continuous_const.mul continuous_id).continuousOn
  have hEall : ∀ t ∈ Set.Icc (0:ℝ) 1, E t = E (1/2) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
      have hT : Tendsto E (𝓝[Set.Ioo 0 1] 0) (𝓝 (E 0)) :=
        ((hEcont 0 (by norm_num)).mono Set.Ioo_subset_Icc_self).tendsto
      haveI : (𝓝[Set.Ioo (0:ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
      exact tendsto_nhds_unique hT (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
        (fun s hs => (hEc s hs).symm)))
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]
      have hT : Tendsto E (𝓝[Set.Ioo 0 1] 1) (𝓝 (E 1)) :=
        ((hEcont 1 (by norm_num)).mono Set.Ioo_subset_Icc_self).tendsto
      haveI : (𝓝[Set.Ioo (0:ℝ) 1] 1).NeBot := right_nhdsWithin_Ioo_neBot zero_lt_one
      exact tendsto_nhds_unique hT (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
        (fun s hs => (hEc s hs).symm)))
    · exact hEc t ⟨h0, h1⟩
  refine ⟨κ, β, E (1/2), fun t ht => ?_⟩
  have h := hEall t ht
  have h2 : E t = Φ t - κ * (t * Real.log t + (1 - t) * Real.log (1 - t)) - β * t := rfl
  linarith

/-- **Proposition ri:two, general part.** -/
theorem two_general (hn : 3 ≤ n) {Φ : ℝ → ℝ} {G : (Fin n → ℝ) → ℝ}
    (hΦs : StrictConvexOn ℝ (Set.Icc 0 1) Φ) (hΦc : ContinuousOn Φ (Set.Icc 0 1))
    (hΦd : ∀ t ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ Φ t)
    (hGs : StrictConvexOn ℝ (Face (by omega : 2 ≤ n)) G) (hGc : ContinuousOn G (Face (by omega : 2 ≤ n)))
    (hGd : DiffOnRiF (by omega : 2 ≤ n) G) :
    (StrictConvexOn ℝ (Δ n) (Hg (by omega) Φ G) ∧ ContinuousOn (Hg (by omega) Φ G) (Δ n) ∧
      DiffOnS (Hg (by omega) Φ G)) ∧
    Invariant (Hg (by omega) Φ G) ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
    ((¬ ∃ κ c1 c0 : ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1,
        Φ t = κ * (t * Real.log t + (1 - t) * Real.log (1 - t)) + c1 * t + c0) →
      {w : Fin n | w = ⟨0, by omega⟩ ∨ Invariant (Hg (by omega) Φ G) ⟨0, by omega⟩ w} =
        {⟨0, by omega⟩, ⟨1, by omega⟩}) := by
  have hn2 : 2 ≤ n := by omega
  refine ⟨Hg_H hn2 hΦs hΦc hΦd hGs hGc hGd, invariant_of_pairForm (i01 hn2) (Hg_pairForm hn2 G hΦs),
    fun hnot => ?_⟩
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · by_contra hw
      push_neg at hw
      exact hnot (entropy_of_inv hn hΦs hΦc hΦd hGs hGc hGd hw.1 hw.2 (Or.inl h))
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (h ▸ invariant_of_pairForm (i01 hn2) (Hg_pairForm hn2 G hΦs))

end RiTwoGen

#print axioms RiTwoGen.two_general
#print axioms RiTwoGen.entropy_of_inv
#print axioms RiTwoGen.Hg_H
