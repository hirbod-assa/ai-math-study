/-
rm:pool:cex (Proposition, APPROACH/claims/rm.tex l.145-151; proof APPROACH/proofs/rm.tex, "Proof of
Proposition rm:pool:cex").

Statement in words. For s = 2, g(x) = max(1{x_1 > 0}, x_2) is an S-distortion function, ρ_g satisfies
[S-PE] and [S-PM], and g is not of the form g~ + φ∘π with g~ continuous on [0,1]² and φ : {0,*,1}² → ℝ.
So the conjectured characterisation of [S-PE] and [S-PM] by such forms is false.

Lean (coordinates Fin 2 = {0,1} for the document's x_1, x_2):
  * `cube` = [0,1]²; `g x = max (if 0 < x 0 then 1 else 0) (x 1)`.
  * `SDist g`: componentwise non-decreasing on the cube (x ≤ y coordinatewise ⇒ g x ≤ g y), g(0) = 0,
    g(1) = 1 (the document's definition of an S-distortion function).
  * `Cstar g`: condition (C*) of the document verbatim: for every coordinate k, all x, y in the cube with
    y ≤ x, all t > 0 with y_k > 0 and x_k + t < 1: g(x + t e_k) - g(x) ≤ g(y + t e_k) - g(y).
  * `pat x` = the face pattern π(x) ∈ {0,*,1}² (`Pat.zero`, `Pat.star`, `Pat.one`).
  * `Representable g`: ∃ g~ continuous on the cube and φ : (Fin 2 → Pat) → ℝ with g = g~ + φ∘pat on the
    cube.
  Theorems: `g_sdist`, `g_cstar`, `g_concave_x1`, `g_concave_x2`, `g_submodular` (componentwise concave and
  submodular on the cube: the known sufficient condition for [S-PE]), `g_not_representable`, and
  `pool_cex` (all together).
NOT checked: the sentence "ρ_g satisfies [S-PE] and [S-PM]". In the document it follows from Theorem
rm:pool:thm ((v) ⇒ (i),(ii)), or from the known concave-submodular sufficiency result; neither theorem is
formalised (conditionally i.i.d. pooled sequences under several measures and Choquet-type integrals). This
file checks exactly the hypotheses of both routes: (C*) (`g_cstar`), and componentwise concavity plus
submodularity (`g_concave_x1`, `g_concave_x2`, `g_submodular`).
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

open Filter Topology

noncomputable section
namespace RmPoolCex

def cube : Set (Fin 2 → ℝ) := {x | ∀ k, 0 ≤ x k ∧ x k ≤ 1}

def g (x : Fin 2 → ℝ) : ℝ := max (if 0 < x 0 then 1 else 0) (x 1)

def SDist (f : (Fin 2 → ℝ) → ℝ) : Prop :=
  (∀ x ∈ cube, ∀ y ∈ cube, x ≤ y → f x ≤ f y) ∧ f (fun _ => 0) = 0 ∧ f (fun _ => 1) = 1

/-- the unit vector `e_k` -/
def ev (k : Fin 2) : Fin 2 → ℝ := fun w => if w = k then 1 else 0

def Cstar (f : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∀ (k : Fin 2) (x y : Fin 2 → ℝ), x ∈ cube → y ∈ cube → y ≤ x → ∀ t : ℝ, 0 < t → 0 < y k →
    x k + t < 1 → f (x + t • ev k) - f x ≤ f (y + t • ev k) - f y

inductive Pat | zero | star | one

def pat (x : Fin 2 → ℝ) : Fin 2 → Pat := fun k =>
  if x k = 0 then Pat.zero else if x k = 1 then Pat.one else Pat.star

def Representable (f : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∃ gt : (Fin 2 → ℝ) → ℝ, ContinuousOn gt cube ∧ ∃ φ : (Fin 2 → Pat) → ℝ,
    ∀ x ∈ cube, f x = gt x + φ (pat x)

lemma g_pos {x : Fin 2 → ℝ} (hx : x ∈ cube) (h : 0 < x 0) : g x = 1 := by
  simp only [g, if_pos h]; exact max_eq_left (hx 1).2

lemma g_zero {x : Fin 2 → ℝ} (hx : x ∈ cube) (h : ¬ 0 < x 0) : g x = x 1 := by
  simp only [g, if_neg h]; exact max_eq_right (hx 1).1

theorem g_sdist : SDist g := by
  refine ⟨fun x hx y hy hxy => ?_, ?_, ?_⟩
  · by_cases hx0 : 0 < x 0
    · have hy0 : 0 < y 0 := lt_of_lt_of_le hx0 (hxy 0)
      rw [g_pos hx hx0, g_pos hy hy0]
    · rw [g_zero hx hx0]
      by_cases hy0 : 0 < y 0
      · rw [g_pos hy hy0]; exact (hx 1).2
      · rw [g_zero hy hy0]; exact hxy 1
  · simp [g]
  · simp [g]

theorem g_cstar : Cstar g := by
  intro k x y hx hy hyx t ht hyk hxk
  have hxt : x + t • ev k ∈ cube := by
    intro w
    simp only [Pi.add_apply, Pi.smul_apply, ev, smul_eq_mul]
    split_ifs with hw
    · subst hw; exact ⟨by linarith [(hx w).1], by linarith⟩
    · simp [hx w]
  have hyt : y + t • ev k ∈ cube := by
    intro w
    simp only [Pi.add_apply, Pi.smul_apply, ev, smul_eq_mul]
    split_ifs with hw
    · subst hw; exact ⟨by linarith [(hy w).1], by linarith [hyx w]⟩
    · simp [hy w]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · -- k = 1 (Lean 0): all four values are 1
    have hx0 : 0 < x 0 := lt_of_lt_of_le hyk (hyx 0)
    have h1 : 0 < (x + t • ev 0) 0 := by simp [ev]; linarith
    have h2 : 0 < (y + t • ev 0) 0 := by simp [ev]; linarith
    rw [g_pos hxt h1, g_pos hx hx0, g_pos hyt h2, g_pos hy hyk]
  · -- k = 2 (Lean 1)
    have e0 : ∀ z : Fin 2 → ℝ, (z + t • ev 1) 0 = z 0 := fun z => by simp [ev]
    have e1 : ∀ z : Fin 2 → ℝ, (z + t • ev 1) 1 = z 1 + t := fun z => by simp [ev]
    by_cases hx0 : 0 < x 0
    · rw [g_pos hxt (by rw [e0]; exact hx0), g_pos hx hx0, sub_self]
      by_cases hy0 : 0 < y 0
      · rw [g_pos hyt (by rw [e0]; exact hy0), g_pos hy hy0]; norm_num
      · rw [g_zero hyt (by rw [e0]; exact hy0), g_zero hy hy0, e1]; linarith
    · have hy0 : ¬ 0 < y 0 := fun h => hx0 (lt_of_lt_of_le h (hyx 0))
      rw [g_zero hxt (by rw [e0]; exact hx0), g_zero hx hx0, g_zero hyt (by rw [e0]; exact hy0),
        g_zero hy hy0, e1, e1]
      linarith

/-- concavity in `x_1` (Lean coordinate 0) for fixed `x_2 ∈ [0,1]` -/
theorem g_concave_x1 (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun a => g ![a, b]) := by
  refine ⟨convex_Icc 0 1, fun a ha a' ha' p q hp hq hpq => ?_⟩
  have hv : ∀ c ∈ Set.Icc (0:ℝ) 1, g ![c, b] = if 0 < c then 1 else b := by
    intro c hc
    have hm : (![c, b] : Fin 2 → ℝ) ∈ cube := by
      intro w; fin_cases w
      · exact hc
      · exact hb
    by_cases h : 0 < c
    · rw [if_pos h]; exact g_pos hm (by simpa using h)
    · rw [if_neg h]; exact g_zero hm (by simpa using h)
  have hm : p • a + q • a' ∈ Set.Icc (0:ℝ) 1 := convex_Icc 0 1 ha ha' hp hq hpq
  simp only [smul_eq_mul] at hm ⊢
  rw [hv a ha, hv a' ha', hv _ hm]
  have hb1 := hb.2
  have hle : ∀ c : ℝ, (if 0 < c then (1:ℝ) else b) ≤ 1 := fun c => by split_ifs <;> linarith
  by_cases hpos : 0 < p * a + q * a'
  · rw [if_pos hpos]
    have := mul_le_mul_of_nonneg_left (hle a) hp
    have := mul_le_mul_of_nonneg_left (hle a') hq
    linarith
  · rw [if_neg hpos]
    have h1 : 0 ≤ p * a := mul_nonneg hp ha.1
    have h2 : 0 ≤ q * a' := mul_nonneg hq ha'.1
    have hpa : p * a = 0 := by linarith
    have hqa : q * a' = 0 := by linarith
    have t1 : p * (if 0 < a then (1:ℝ) else b) = p * b := by
      split_ifs with h
      · rcases mul_eq_zero.mp hpa with h' | h'
        · rw [h']; ring
        · linarith
      · rfl
    have t2 : q * (if 0 < a' then (1:ℝ) else b) = q * b := by
      split_ifs with h
      · rcases mul_eq_zero.mp hqa with h' | h'
        · rw [h']; ring
        · linarith
      · rfl
    rw [t1, t2]
    have : p * b + q * b = (p + q) * b := by ring
    rw [this, hpq, one_mul]

/-- concavity in `x_2` (Lean coordinate 1) for fixed `x_1 ∈ [0,1]` -/
theorem g_concave_x2 (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun b => g ![a, b]) := by
  refine ⟨convex_Icc 0 1, fun b hb b' hb' p q hp hq hpq => ?_⟩
  have hv : ∀ c ∈ Set.Icc (0:ℝ) 1, g ![a, c] = if 0 < a then 1 else c := by
    intro c hc
    have hm : (![a, c] : Fin 2 → ℝ) ∈ cube := by
      intro w; fin_cases w
      · exact ha
      · exact hc
    by_cases h : 0 < a
    · rw [if_pos h]; exact g_pos hm (by simpa using h)
    · rw [if_neg h]; exact g_zero hm (by simpa using h)
  have hm : p • b + q • b' ∈ Set.Icc (0:ℝ) 1 := convex_Icc 0 1 hb hb' hp hq hpq
  simp only [smul_eq_mul] at hm ⊢
  rw [hv b hb, hv b' hb', hv _ hm]
  split_ifs
  · linarith
  · exact le_refl _

/-- submodularity on the cube -/
theorem g_submodular (x y : Fin 2 → ℝ) (hx : x ∈ cube) (hy : y ∈ cube) :
    g (x ⊔ y) + g (x ⊓ y) ≤ g x + g y := by
  have hsup : x ⊔ y ∈ cube := fun w => ⟨le_trans (hx w).1 (le_sup_left (a := x w) (b := y w)),
    sup_le (hx w).2 (hy w).2⟩
  have hinf : x ⊓ y ∈ cube := fun w => ⟨le_inf (hx w).1 (hy w).1,
    le_trans (inf_le_left (a := x w) (b := y w)) (hx w).2⟩
  have s0 : (x ⊔ y) 0 = max (x 0) (y 0) := rfl
  have s1 : (x ⊔ y) 1 = max (x 1) (y 1) := rfl
  have i0 : (x ⊓ y) 0 = min (x 0) (y 0) := rfl
  have i1 : (x ⊓ y) 1 = min (x 1) (y 1) := rfl
  by_cases hx0 : 0 < x 0 <;> by_cases hy0 : 0 < y 0
  · rw [g_pos hsup (by rw [s0]; exact lt_max_of_lt_left hx0), g_pos hinf (by rw [i0]; exact lt_min hx0 hy0),
      g_pos hx hx0, g_pos hy hy0]
  · rw [g_pos hsup (by rw [s0]; exact lt_max_of_lt_left hx0),
      g_zero hinf (by rw [i0]; intro h; exact hy0 (lt_of_lt_of_le h (min_le_right _ _))),
      g_pos hx hx0, g_zero hy hy0, i1]
    linarith [min_le_right (x 1) (y 1)]
  · rw [g_pos hsup (by rw [s0]; exact lt_max_of_lt_right hy0),
      g_zero hinf (by rw [i0]; intro h; exact hx0 (lt_of_lt_of_le h (min_le_left _ _))),
      g_zero hx hx0, g_pos hy hy0, i1]
    linarith [min_le_left (x 1) (y 1)]
  · have h1 : ¬ 0 < (x ⊔ y) 0 := by rw [s0]; intro h; rcases lt_max_iff.mp h with h | h <;> contradiction
    have h2 : ¬ 0 < (x ⊓ y) 0 := by
      rw [i0]; intro h; exact hx0 (lt_of_lt_of_le h (min_le_left _ _))
    rw [g_zero hsup h1, g_zero hinf h2, g_zero hx hx0, g_zero hy hy0, s1, i1]
    rcases le_total (x 1) (y 1) with h | h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h]

/-- **Non-representability**: `g` is not `g~ + φ ∘ π` with `g~` continuous on the cube. -/
theorem g_not_representable : ¬ Representable g := by
  rintro ⟨gt, hgt, φ, hrep⟩
  have key : ∀ b ∈ Set.Ioo (0:ℝ) 1, b - φ ![Pat.zero, Pat.star] = 1 - φ ![Pat.star, Pat.star] := by
    intro b hb
    have hp : (![0, b] : Fin 2 → ℝ) ∈ cube := by
      intro w; fin_cases w
      · simp
      · exact ⟨hb.1.le, hb.2.le⟩
    have hpat0 : pat ![0, b] = ![Pat.zero, Pat.star] := by
      funext w; fin_cases w
      · simp [pat]
      · simp [pat, hb.1.ne', hb.2.ne]
    have h0 := hrep _ hp
    rw [g_zero hp (by simp), hpat0] at h0
    -- along `(t, b)`, `t ↓ 0`
    have hpath : Tendsto (fun t : ℝ => (![t, b] : Fin 2 → ℝ)) (𝓝[>] 0) (𝓝[cube] ![0, b]) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ => (![t, b] : Fin 2 → ℝ)) := by
          refine continuous_pi (fun w => ?_)
          fin_cases w
          · exact continuous_id
          · exact continuous_const
        exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
        intro w; fin_cases w
        · exact ⟨by simpa using ht.1.le, by simpa using ht.2.le⟩
        · exact ⟨hb.1.le, hb.2.le⟩
    have hlim := (hgt _ hp).tendsto.comp hpath
    have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), (gt ∘ fun t : ℝ => (![t, b] : Fin 2 → ℝ)) t =
        1 - φ ![Pat.star, Pat.star] := by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      have hq : (![t, b] : Fin 2 → ℝ) ∈ cube := by
        intro w; fin_cases w
        · exact ⟨by simpa using ht.1.le, by simpa using ht.2.le⟩
        · exact ⟨hb.1.le, hb.2.le⟩
      have hpat : pat ![t, b] = ![Pat.star, Pat.star] := by
        funext w; fin_cases w
        · simp [pat, ht.1.ne', ht.2.ne]
        · simp [pat, hb.1.ne', hb.2.ne]
      have h1 := hrep _ hq
      rw [g_pos hq (by simpa using ht.1), hpat] at h1
      simp only [Function.comp]
      linarith
    have hlim2 : Tendsto (gt ∘ fun t : ℝ => (![t, b] : Fin 2 → ℝ)) (𝓝[>] 0)
        (𝓝 (1 - φ ![Pat.star, Pat.star])) := tendsto_const_nhds.congr' (hev.mono fun t h => h.symm)
    have := tendsto_nhds_unique hlim hlim2
    have hb1 : (![0, b] : Fin 2 → ℝ) 1 = b := rfl
    rw [hb1] at h0
    linarith
  have e1 := key (1/4) ⟨by norm_num, by norm_num⟩
  have e2 := key (1/2) ⟨by norm_num, by norm_num⟩
  linarith

/-- **Proposition rm:pool:cex**, the parts checked here. -/
theorem pool_cex : SDist g ∧ Cstar g ∧
    (∀ b ∈ Set.Icc (0:ℝ) 1, ConcaveOn ℝ (Set.Icc 0 1) (fun a => g ![a, b])) ∧
    (∀ a ∈ Set.Icc (0:ℝ) 1, ConcaveOn ℝ (Set.Icc 0 1) (fun b => g ![a, b])) ∧
    (∀ x ∈ cube, ∀ y ∈ cube, g (x ⊔ y) + g (x ⊓ y) ≤ g x + g y) ∧ ¬ Representable g :=
  ⟨g_sdist, g_cstar, g_concave_x1, g_concave_x2, fun x hx y hy => g_submodular x y hx hy,
   g_not_representable⟩

end RmPoolCex

#print axioms RmPoolCex.pool_cex
#print axioms RmPoolCex.g_not_representable
#print axioms RmPoolCex.g_cstar
