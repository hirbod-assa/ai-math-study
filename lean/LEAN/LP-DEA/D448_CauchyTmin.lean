/-
CREDIT result: Part D, Lemma 4.48 (pD:lem:A, "Cauchy's equation on one half of the class")
Statement in words: Let Omega be finite and I : R^Omega -> R satisfy I(X+Y) = I(X) + I(Y) for all
  (X,Y) in T_min.  Then I(X) = sum_omega psi_omega(X(omega)) with each psi_omega : R -> R additive; in
  particular I is additive.  The same holds with T_max in place of T_min.  No regularity assumed.
Lean statement: `LPDEA.D448.lemmaA_Tmin`, `LPDEA.D448.lemmaA_Tmin_additive`,
  `LPDEA.D448.lemmaA_Tmax`, `LPDEA.D448.lemmaA_Tmax_additive`.
Definitions and fidelity:
  * Omega: any `Fintype` (empty allowed; CREDIT says "finite").  Acts = all functions Omega -> R
    (CREDIT partD.tex l.360: acts are bounded measurable maps; on a finite space with the power-set
    sigma-algebra these are all functions R^Omega, as in the lemma's own "I : R^Omega -> R").
  * `IsArgmin X w`  :<=> forall w', X w <= X w'   ("w in argmin X", partD.tex l.360).
  * `Tmin X Y` :<=> forall w, IsArgmin X w \/ IsArgmin Y w   (partD.tex l.361, T_min).
  * `Tmax X Y` :<=> forall w, IsArgmax X w \/ IsArgmax Y w   (partD.tex l.361, T_max).
  * additivity of psi: forall a b, psi (a+b) = psi a + psi b (Cauchy additivity, no regularity).
  The theorem's hypotheses are exactly the CREDIT hypotheses.  No difference.
Proof route: H12-note.tex l.1477-1483 (proof of Lemma A): constants give h(c)=I(c1) additive and
  I(Z+c)=I(Z)+h(c); induction over states for nonnegative acts using the minimum hedges
  (U(w1)1_{w1}, U 1_{Omega\w1}); additivity of phi_w on R_+ via the two decompositions of
  t1_w + u1_{Omega\w}; extension psi_w(t) = phi_w(t^+) - phi_w(t^-) (equivalent to the note's
  "odd additive extension"); h = sum psi on R_+, hence on R; shift by a constant making X >= 0
  (we shift by m = -sum|X| instead of min X, which avoids nonemptiness; same argument).
  T_max: apply the T_min result to J(X) = -I(-X), as in the note.
Not covered: nothing.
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

#print axioms LPDEA.D448.lemmaA_Tmin
#print axioms LPDEA.D448.lemmaA_Tmin_additive
#print axioms LPDEA.D448.lemmaA_Tmax
#print axioms LPDEA.D448.lemmaA_Tmax_additive
