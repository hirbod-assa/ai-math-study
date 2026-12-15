/-
rdu wave 2.  CLAIM rdu:thmB (Theorem, additivity results with maxmin relatedness), parts (b) and (c) SPECIALISED
to a finite state space (part (a) is Lemma rdu:lemA, reproduced from PROOF/LEAN/LP-DEA/D448_CauchyTmin.lean, namespace
`LPDEA.D448`, with `Tmin`, `Tmax`, `Additive`, `lemmaA_Tmin`, `lemmaA_Tmax`).
Main theorems: `LPDEA.D448.thmB_a` (any T containing T_min or T_max: a T-additive functional is additive),
`thmB_b` (finite Omega; T-additive and (continuous or monotone) implies linear: I X = sum w_omega X omega), `thmB_c`
(finite Omega: I = E_w for non-negative weights of total mass 1 iff I normalised, monotone and T-additive; the weights
are unique).
Definitions against the document: acts are all functions Omega -> R for a `Fintype` Omega (bounded measurable maps
on a finite space with the power-set sigma-algebra); `Tmin`, `Tmax` as in the document; `Tcl T` says that T contains
T_min or T_max, which holds for each of the three classes of the statement (T_min, T_max, T_min ∪ T_max);
`TAdd T I`: I(X+Y)=I(X)+I(Y) for (X,Y) in T.  On a finite space a finitely additive probability is a family of atom
weights w_omega >= 0 with sum 1; I = E_P means I X = sum w_omega X omega; continuity is for the product topology (which
is the sup-norm topology on the finite-dimensional space).
Also `carry_c`: part (c) (bookmaking) of rdu:carry on a finite state space (see the docstring of the theorem).
Differences from the document: finite Omega only (the document allows an arbitrary state space and bounded
measurable acts, with sup-norm continuity; its argument passes to the infinite case through finite partitions and
density of simple acts, which is NOT formalised); T generalised to any class containing T_min or T_max.
-/
import Mathlib


namespace LPDEA.D448

open Finset

variable {Ω : Type*}

/-- `ω` is in `argmin X`. -/
def IsArgmin (X : Ω → ℝ) (ω : Ω) : Prop := ∀ ω', X ω ≤ X ω'
/-- `ω` is in `argmax X`. -/
def IsArgmax (X : Ω → ℝ) (ω : Ω) : Prop := ∀ ω', X ω' ≤ X ω

/-- `T_min = {(X,Y) : ∀ ω, ω ∈ argmin X ∪ argmin Y}`. -/
def Tmin (X Y : Ω → ℝ) : Prop := ∀ ω, IsArgmin X ω ∨ IsArgmin Y ω
/-- `T_max = {(X,Y) : ∀ ω, ω ∈ argmax X ∪ argmax Y}`. -/
def Tmax (X Y : Ω → ℝ) : Prop := ∀ ω, IsArgmax X ω ∨ IsArgmax Y ω

/-- Cauchy additivity of a real function. -/
def Additive (ψ : ℝ → ℝ) : Prop := ∀ a b, ψ (a + b) = ψ a + ψ b

/-- Key lemma on the extension: if `φ` is additive on `ℝ_+`, then
`ψ t = φ (max t 0) - φ (max (-t) 0)` satisfies `ψ (p - q) = φ p - φ q` for `p, q ≥ 0`. -/
lemma ext_diff (φ : ℝ → ℝ) (hφ : ∀ a b, 0 ≤ a → 0 ≤ b → φ (a + b) = φ a + φ b)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    φ (max (p - q) 0) - φ (max (-(p - q)) 0) = φ p - φ q := by
  -- (p-q)^+ + q = (p-q)^- + p
  have key : max (p - q) 0 + q = max (-(p - q)) 0 + p := by
    rcases le_total q p with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have h1 := hφ (max (p - q) 0) q (le_max_right _ _) hq
  have h2 := hφ (max (-(p - q)) 0) p (le_max_right _ _) hp
  rw [key] at h1
  linarith

lemma ext_additive (φ : ℝ → ℝ) (hφ : ∀ a b, 0 ≤ a → 0 ≤ b → φ (a + b) = φ a + φ b) :
    Additive (fun t => φ (max t 0) - φ (max (-t) 0)) := by
  intro a b
  have hab : a + b = (max a 0 + max b 0) - (max (-a) 0 + max (-b) 0) := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp [ha, hb] <;> ring
  have e := ext_diff φ hφ (max a 0 + max b 0) (max (-a) 0 + max (-b) 0)
    (by positivity) (by positivity)
  simp only at e ⊢
  rw [hab, e, hφ _ _ (le_max_right _ _) (le_max_right _ _),
    hφ _ _ (le_max_right _ _) (le_max_right _ _)]
  ring

/-- **Lemma 4.48 (T_min form).** -/
theorem lemmaA_Tmin [Fintype Ω] (I : (Ω → ℝ) → ℝ)
    (hI : ∀ X Y : Ω → ℝ, Tmin X Y → I (X + Y) = I X + I Y) :
    ∃ ψ : Ω → ℝ → ℝ, (∀ ω, Additive (ψ ω)) ∧ ∀ X : Ω → ℝ, I X = ∑ ω, ψ ω (X ω) := by
  classical
  -- constants
  have hconst : ∀ (c : ℝ) (Z : Ω → ℝ), I ((fun _ => c) + Z) = I (fun _ => c) + I Z := by
    intro c Z; apply hI; intro ω; left; intro ω'; exact le_refl _
  have hI0 : I 0 = 0 := by
    have := hconst 0 0
    have e : ((fun _ : Ω => (0:ℝ)) + 0) = 0 := by funext; simp
    have e' : (fun _ : Ω => (0:ℝ)) = 0 := rfl
    rw [e, e'] at this; linarith
  set h : ℝ → ℝ := fun c => I (fun _ => c) with hh
  have hadd : Additive h := by
    intro a b
    have := hconst a (fun _ => b)
    have e : ((fun _ : Ω => a) + fun _ => b) = fun _ => a + b := by funext; simp
    rw [e] at this; exact this
  set φ : Ω → ℝ → ℝ := fun ω t => I (Pi.single ω t) with hφdef
  -- nonnegative acts
  have hnonneg : ∀ U : Ω → ℝ, (∀ ω, 0 ≤ U ω) → I U = ∑ ω, φ ω (U ω) := by
    intro U hU
    have hs : ∀ s : Finset Ω,
        I (fun ω => if ω ∈ s then U ω else 0) = ∑ ω ∈ s, φ ω (U ω) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, ite_false, Finset.sum_empty]
        exact hI0
      | insert a s ha ih =>
        have e : (fun ω => if ω ∈ insert a s then U ω else 0)
            = Pi.single a (U a) + (fun ω => if ω ∈ s then U ω else 0) := by
          funext ω
          by_cases hω : ω = a
          · subst hω; simp [ha]
          · simp [hω]
        rw [e, hI, ih, Finset.sum_insert ha]
        intro ω
        by_cases hω : ω = a
        · subst hω; right; intro ω'
          simp only [ha, ite_false]
          split_ifs
          · exact hU ω'
          · exact le_refl _
        · left; intro ω'
          simp only [Pi.single_apply, hω, ite_false]
          split_ifs
          · subst_vars; exact hU _
          · exact le_refl _
    have := hs Finset.univ
    simp only [Finset.mem_univ, ite_true] at this
    exact this
  -- additivity of φ ω on ℝ_+
  have hφadd : ∀ ω a b, 0 ≤ a → 0 ≤ b → φ ω (a + b) = φ ω a + φ ω b := by
    intro ω a b ha hb
    -- V = (a+b) 1_ω + b 1_{Ω \ ω} = b 1 + a 1_ω
    set V : Ω → ℝ := fun ω' => if ω' = ω then a + b else b with hV
    have hV1 : I V = ∑ ω', φ ω' (V ω') :=
      hnonneg V (by intro ω'; simp only [hV]; split_ifs <;> linarith)
    have hV2 : V = (fun _ => b) + Pi.single ω a := by
      funext ω'; by_cases h' : ω' = ω
      · subst h'; simp [hV]; ring
      · simp [hV, h']
    have hV3 : I V = h b + φ ω a := by rw [hV2, hconst]
    have hb1 : h b = ∑ ω', φ ω' b := by
      simpa using hnonneg (fun _ => b) (fun _ => hb)
    have hsplit : ∑ ω', φ ω' (V ω') = φ ω (a + b) + ∑ ω' ∈ univ.erase ω, φ ω' b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω)]
      congr 1
      · simp [hV]
      · apply Finset.sum_congr rfl; intro x hx
        simp [hV, Finset.ne_of_mem_erase hx]
    have hsplit2 : ∑ ω', φ ω' b = φ ω b + ∑ ω' ∈ univ.erase ω, φ ω' b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω)]
    linarith
  -- the extension
  set ψ : Ω → ℝ → ℝ := fun ω t => φ ω (max t 0) - φ ω (max (-t) 0) with hψ
  have hψadd : ∀ ω, Additive (ψ ω) := fun ω => ext_additive (φ ω) (hφadd ω)
  have hψpos : ∀ ω t, 0 ≤ t → ψ ω t = φ ω t := by
    intro ω t ht
    have hφ0 : φ ω 0 = 0 := by have := hφadd ω 0 0 le_rfl le_rfl; simp at this; linarith
    simp [hψ, max_eq_left ht, max_eq_right (by linarith : -t ≤ 0), hφ0]
  -- h = ∑ ψ on ℝ
  have hhpos : ∀ u, 0 ≤ u → h u = ∑ ω, ψ ω u := by
    intro u hu
    rw [show h u = I (fun _ => u) from rfl, hnonneg _ (fun _ => hu)]
    exact Finset.sum_congr rfl (fun ω _ => (hψpos ω u hu).symm)
  have hall : ∀ u, h u = ∑ ω, ψ ω u := by
    intro u
    rcases le_total 0 u with hu | hu
    · exact hhpos u hu
    · have e1 : h u + h (-u) = 0 := by
        rw [← hadd]; simp only [add_neg_cancel]
        have := hadd 0 0; simp at this; linarith
      have e2 : ∀ ω, ψ ω u + ψ ω (-u) = 0 := by
        intro ω; rw [← hψadd ω]; simp only [add_neg_cancel]
        have := hψadd ω 0 0; simp at this; linarith
      have e3 := hhpos (-u) (by linarith)
      have e4 : ∑ ω, ψ ω u + ∑ ω, ψ ω (-u) = 0 := by
        rw [← Finset.sum_add_distrib]; simp [e2]
      linarith
  refine ⟨ψ, hψadd, ?_⟩
  intro X
  set m : ℝ := -∑ ω, |X ω| with hm
  have hXm : ∀ ω, 0 ≤ X ω - m := by
    intro ω
    have h1 : |X ω| ≤ ∑ ω', |X ω'| :=
      Finset.single_le_sum (f := fun ω' => |X ω'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ω)
    have h2 := neg_abs_le (X ω)
    simp only [hm]; linarith
  have eX : X = (fun _ => m) + (fun ω => X ω - m) := by funext ω; simp
  have hIX : I X = h m + ∑ ω, φ ω (X ω - m) := by
    conv_lhs => rw [eX]
    rw [hconst, hnonneg _ hXm]
  rw [hIX, hall m, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ω _
  rw [← hψpos ω _ (hXm ω), ← hψadd ω]
  congr 1; ring

/-- In particular `I` is additive. -/
theorem lemmaA_Tmin_additive [Fintype Ω] (I : (Ω → ℝ) → ℝ)
    (hI : ∀ X Y : Ω → ℝ, Tmin X Y → I (X + Y) = I X + I Y) :
    ∀ X Y : Ω → ℝ, I (X + Y) = I X + I Y := by
  classical
  obtain ⟨ψ, hψ, hrep⟩ := lemmaA_Tmin I hI
  intro X Y
  rw [hrep, hrep, hrep, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun ω _ => hψ ω _ _)

lemma tmax_neg (X Y : Ω → ℝ) : Tmin X Y → Tmax (-X) (-Y) := by
  intro h ω
  rcases h ω with h1 | h1
  · left; intro ω'; simp only [Pi.neg_apply, neg_le_neg_iff]; exact h1 ω'
  · right; intro ω'; simp only [Pi.neg_apply, neg_le_neg_iff]; exact h1 ω'

/-- **Lemma 4.48 (T_max form).** -/
theorem lemmaA_Tmax [Fintype Ω] (I : (Ω → ℝ) → ℝ)
    (hI : ∀ X Y : Ω → ℝ, Tmax X Y → I (X + Y) = I X + I Y) :
    ∃ ψ : Ω → ℝ → ℝ, (∀ ω, Additive (ψ ω)) ∧ ∀ X : Ω → ℝ, I X = ∑ ω, ψ ω (X ω) := by
  classical
  set J : (Ω → ℝ) → ℝ := fun X => -I (-X) with hJ
  have hJadd : ∀ X Y : Ω → ℝ, Tmin X Y → J (X + Y) = J X + J Y := by
    intro X Y hXY
    simp only [hJ, neg_add]
    rw [hI _ _ (tmax_neg X Y hXY)]; ring
  obtain ⟨ψ, hψ, hrep⟩ := lemmaA_Tmin J hJadd
  refine ⟨fun ω t => -ψ ω (-t), ?_, ?_⟩
  · intro ω a b
    show -ψ ω (-(a + b)) = -ψ ω (-a) + -ψ ω (-b)
    rw [neg_add, hψ ω]; ring
  · intro X
    have := hrep (-X)
    simp only [hJ, neg_neg, Pi.neg_apply] at this
    show I X = ∑ ω, -ψ ω (-X ω)
    rw [Finset.sum_neg_distrib]; linarith [this]

theorem lemmaA_Tmax_additive [Fintype Ω] (I : (Ω → ℝ) → ℝ)
    (hI : ∀ X Y : Ω → ℝ, Tmax X Y → I (X + Y) = I X + I Y) :
    ∀ X Y : Ω → ℝ, I (X + Y) = I X + I Y := by
  classical
  obtain ⟨ψ, hψ, hrep⟩ := lemmaA_Tmax I hI
  intro X Y
  rw [hrep, hrep, hrep, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun ω _ => hψ ω _ _)

end LPDEA.D448

namespace LPDEA.D448

open Finset

variable {Ω : Type*}

/-- `T` contains `T_min` or `T_max` (true for `T_min`, `T_max` and `T_min ∪ T_max`). -/
def Tcl (T : (Ω → ℝ) → (Ω → ℝ) → Prop) : Prop :=
  (∀ X Y, Tmin X Y → T X Y) ∨ (∀ X Y, Tmax X Y → T X Y)

/-- `I` is `T`-additive. -/
def TAdd (T : (Ω → ℝ) → (Ω → ℝ) → Prop) (I : (Ω → ℝ) → ℝ) : Prop :=
  ∀ X Y, T X Y → I (X + Y) = I X + I Y

theorem repr_of_Tcl [Fintype Ω] {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : Tcl T) {I : (Ω → ℝ) → ℝ}
    (hI : TAdd T I) : ∃ ψ : Ω → ℝ → ℝ, (∀ ω, Additive (ψ ω)) ∧ ∀ X : Ω → ℝ, I X = ∑ ω, ψ ω (X ω) := by
  rcases hT with h | h
  · exact lemmaA_Tmin I (fun X Y hXY => hI X Y (h X Y hXY))
  · exact lemmaA_Tmax I (fun X Y hXY => hI X Y (h X Y hXY))

/-- **rdu:thmB (a)**, any `T` containing `T_min` or `T_max`: a `T`-additive functional on a finite
state space is additive. -/
theorem thmB_a [Fintype Ω] {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : Tcl T) {I : (Ω → ℝ) → ℝ}
    (hI : TAdd T I) : ∀ X Y : Ω → ℝ, I (X + Y) = I X + I Y := by
  intro X Y
  obtain ⟨ψ, hψ, hrep⟩ := repr_of_Tcl hT hI
  rw [hrep, hrep, hrep, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun ω _ => hψ ω _ _)

/-- **rdu:thmB (b)**, finite state space: a `T`-additive functional that is continuous or monotone is
linear. -/
theorem thmB_b [Fintype Ω] [DecidableEq Ω] {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : Tcl T)
    {I : (Ω → ℝ) → ℝ} (hI : TAdd T I) (hc : Continuous I ∨ Monotone I) :
    ∃ w : Ω → ℝ, ∀ X : Ω → ℝ, I X = ∑ ω, w ω * X ω := by
  obtain ⟨ψ, hψ, hrep⟩ := repr_of_Tcl hT hI
  have hψ0 : ∀ ω, ψ ω 0 = 0 := fun ω => by
    have := hψ ω 0 0; simp at this; exact this
  have hsingle : ∀ ω t, ψ ω t = I (Pi.single ω t) := by
    intro ω t
    rw [hrep, Finset.sum_eq_single ω]
    · simp
    · intro ω' _ hne
      simp [Pi.single_apply, hne, hψ0]
    · intro h; exact absurd (Finset.mem_univ ω) h
  have hlin : ∀ ω t, ψ ω t = t * ψ ω 1 := by
    intro ω t
    let f : ℝ →+ ℝ := AddMonoidHom.mk' (ψ ω) (hψ ω)
    have hcont : Continuous f := by
      rcases hc with hc | hc
      · rw [show (f : ℝ → ℝ) = ψ ω from rfl, funext (hsingle ω)]
        exact hc.comp (continuous_pi (fun ω' => by
          by_cases h : ω' = ω
          · subst h; simpa using continuous_id'
          · simp [Pi.single_apply, h]; exact continuous_const))
      · refine MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable f ?_
        have hm : Monotone (ψ ω) := fun s t hst => by
          rw [hsingle, hsingle]
          exact hc (Pi.single_mono ω hst)
        exact hm.measurable
    have := map_real_smul f hcont t 1
    have e : ∀ s, f s = ψ ω s := fun s => rfl
    simp only [smul_eq_mul, mul_one, e] at this
    linarith
  refine ⟨fun ω => ψ ω 1, fun X => ?_⟩
  rw [hrep]
  exact Finset.sum_congr rfl (fun ω _ => by rw [hlin, mul_comm])

/-- **rdu:thmB (c)**, finite state space: `I` is an expectation under a probability (non-negative
weights of total mass `1`, i.e. a finitely additive probability on the finite space) iff `I` is
normalised, monotone and `T`-additive; the probability is unique. -/
theorem thmB_c [Fintype Ω] [DecidableEq Ω] {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : Tcl T)
    (I : (Ω → ℝ) → ℝ) :
    ((∃ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧ ∀ X, I X = ∑ ω, w ω * X ω) ↔
      (I (fun _ => 1) = 1 ∧ Monotone I ∧ TAdd T I)) ∧
    (∀ w w' : Ω → ℝ, (∀ X, I X = ∑ ω, w ω * X ω) → (∀ X, I X = ∑ ω, w' ω * X ω) → w = w') := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨w, hw0, hw1, hI⟩
    refine ⟨by rw [hI]; simp [hw1], fun X Y hXY => ?_, fun X Y _ => ?_⟩
    · rw [hI, hI]
      exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hXY ω) (hw0 ω))
    · rw [hI, hI, hI, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun ω _ => by simp [mul_add])
  · rintro ⟨h1, hmono, hadd⟩
    obtain ⟨w, hw⟩ := thmB_b hT hadd (Or.inr hmono)
    have hI0 : I 0 = 0 := by rw [hw]; simp
    refine ⟨w, fun ω => ?_, ?_, hw⟩
    · have := hmono (show (0 : Ω → ℝ) ≤ Pi.single ω 1 from fun ω' => by
        by_cases h : ω' = ω
        · subst h; simp
        · simp [Pi.single_apply, h])
      rw [hI0, hw] at this
      simpa [Pi.single_apply] using this
    · have := hw (fun _ => 1)
      rw [h1] at this
      simpa using this.symm
  · intro w w' hw hw'
    funext ω
    have := hw (Pi.single ω 1)
    have := hw' (Pi.single ω 1)
    simp [Pi.single_apply] at *
    linarith


/-- **rdu:carry (c)** (bookmaking), finite state space and outcome set `ℝ` with the usual order: a preference `pref`
(read `pref X Y` as `X ≽ Y`) is represented by `X ≽ Y ⇔ E_w X ≥ E_w Y` for non-negative weights of mass one iff every act
has a certainty equivalent and `≽` is a weak order, monotone, equal to the usual order on constant acts, and satisfies
`X ∼ x, (X,Z) ∈ T ⇒ X+Z ∼ x+Z`.  Here `T` contains `T_min` or `T_max`, and contains all pairs with a constant act
(`hconstT`, property (1) of the document, true for the three classes). -/
theorem carry_c [Fintype Ω] [DecidableEq Ω] {T : (Ω → ℝ) → (Ω → ℝ) → Prop} (hT : Tcl T)
    (hconstT : ∀ (Z : Ω → ℝ) (x : ℝ), T Z (fun _ => x))
    (pref : (Ω → ℝ) → (Ω → ℝ) → Prop) :
    (∃ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) ∧ ∑ ω, w ω = 1 ∧
        ∀ X Y, pref X Y ↔ ∑ ω, w ω * Y ω ≤ ∑ ω, w ω * X ω) ↔
      ((∀ X Y, pref X Y ∨ pref Y X) ∧ (∀ X Y Z, pref X Y → pref Y Z → pref X Z) ∧
        (∀ X Y : Ω → ℝ, (∀ ω, Y ω ≤ X ω) → pref X Y) ∧
        (∀ x y : ℝ, pref (fun _ => x) (fun _ => y) ↔ y ≤ x) ∧
        (∀ X : Ω → ℝ, ∃ x : ℝ, pref X (fun _ => x) ∧ pref (fun _ => x) X) ∧
        (∀ (X Z : Ω → ℝ) (x : ℝ), T X Z → pref X (fun _ => x) → pref (fun _ => x) X →
          pref (X + Z) (fun ω => x + Z ω) ∧ pref (fun ω => x + Z ω) (X + Z))) := by
  constructor
  · rintro ⟨w, hw0, hw1, hrep⟩
    have hc : ∀ x : ℝ, ∑ ω, w ω * (fun _ : Ω => x) ω = x := fun x => by
      simp [← Finset.sum_mul, hw1]
    refine ⟨fun X Y => ?_, fun X Y Z h1 h2 => ?_, fun X Y h => ?_, fun x y => ?_, fun X => ?_,
      fun X Z x _ h1 h2 => ?_⟩
    · rw [hrep, hrep]; exact le_total _ _
    · rw [hrep] at *; exact le_trans h2 h1
    · rw [hrep]; exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw0 ω))
    · rw [hrep, hc, hc]
    · refine ⟨∑ ω, w ω * X ω, ?_, ?_⟩ <;> rw [hrep, hc]
    · rw [hrep, hc] at h1 h2
      constructor <;> rw [hrep] <;> simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul] <;>
        linarith
  · rintro ⟨hweak, htrans, hmono, hconst, hCE, hTc⟩
    classical
    choose I hI using hCE
    have hI_unique : ∀ X x, pref X (fun _ => x) → pref (fun _ => x) X → x = I X := by
      intro X x h1 h2
      have a := hconst x (I X)
      have b := hconst (I X) x
      have c1 := htrans _ _ _ h2 (hI X).1
      have c2 := htrans _ _ _ (hI X).2 h1
      exact le_antisymm ((hconst (I X) x).1 c2) ((hconst x (I X)).1 c1)
    have hpref : ∀ X Y, pref X Y ↔ I Y ≤ I X := by
      intro X Y
      constructor
      · intro h
        exact (hconst _ _).1 (htrans _ _ _ (htrans _ _ _ (hI X).2 h) (hI Y).1)
      · intro h
        exact htrans _ _ _ (htrans _ _ _ (hI X).1 ((hconst _ _).2 h)) (hI Y).2
    have hI1 : I (fun _ => 1) = 1 :=
      (hI_unique (fun _ => 1) 1 (by simpa using (hconst 1 1).2 le_rfl) (by simpa using (hconst 1 1).2 le_rfl)).symm
    have hmonoI : Monotone I := fun Y X h => (hpref X Y).1 (hmono X Y h)
    have hadd : TAdd T I := by
      intro X Z hXZ
      have h1 := hTc X Z (I X) hXZ (hI X).1 (hI X).2
      have h2 := hTc Z (fun _ => I X) (I Z) (hconstT Z (I X)) (hI Z).1 (hI Z).2
      have e : (fun ω => I X + Z ω) = Z + fun _ : Ω => I X := by funext ω; simp [add_comm]
      have h1a : pref (X + Z) (Z + fun _ : Ω => I X) := by have := h1.1; rwa [e] at this
      have h1b : pref (Z + fun _ : Ω => I X) (X + Z) := by have := h1.2; rwa [e] at this
      have p1 : pref (X + Z) (fun _ : Ω => I Z + I X) := htrans _ _ _ h1a h2.1
      have p2 : pref (fun _ : Ω => I Z + I X) (X + Z) := htrans _ _ _ h2.2 h1b
      have := hI_unique (X + Z) (I Z + I X) p1 p2
      linarith
    obtain ⟨w, hw0, hw1, hw⟩ := ((thmB_c hT I).1).2 ⟨hI1, hmonoI, hadd⟩
    exact ⟨w, hw0, hw1, fun X Y => by rw [hpref, hw X, hw Y]⟩

end LPDEA.D448

#print axioms LPDEA.D448.thmB_a
#print axioms LPDEA.D448.thmB_b
#print axioms LPDEA.D448.thmB_c
#print axioms LPDEA.D448.carry_c
