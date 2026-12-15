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
