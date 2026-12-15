import FanDropBase
import FanEnum

/-!
# The random tests of `amb:prop:rays` (instances replayed from the recorded seeds)

For a rational instance `(v⁺, v⁻, Λ*)` the statement `RandOK` collects: `v±` are capacities, (i) and
(ii) hold, `Λ*` is exactly `LPF.LamStar v⁺ v⁻`, `V` is AC superadditive at `λ = Λ*` (for `n ≤ 5`, by
the enumeration route `suff_enum`), and at `λ = Λ* - 1/100` an explicit AC pair violates
superadditivity.
-/

set_option linter.all false

open Finset

namespace FanO

def RandOK (n : ℕ) (vp vm : Finset (Fin n) → ℝ) (L : ℝ) : Prop :=
  LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ LPF.PseudoConvex vp ∧ LPF.PseudoConvex (LPF.conj vm) ∧
  LPF.LamStar vp vm = (L : EReal) ∧ LPF.ACSuperadditive (LPF.PT vp vm L) ∧
  ∃ X Y : Fin n → ℝ, LPF.AntiComonotonic X Y ∧
    LPF.PT vp vm (L - 1/100) (X + Y) < LPF.PT vp vm (L - 1/100) X + LPF.PT vp vm (L - 1/100) Y

/-- `Λ*` is the exact threshold of (iii) -/
theorem lamStar_eq_of {n : ℕ} {vp vm : Finset (Fin n) → ℝ} (hvp : LPF.IsCapacity vp)
    (hvm : LPF.IsCapacity vm) (L : ℝ) (hL : 0 < L) (h3 : LPF.CondIII vp vm L)
    (h2 : ∀ l : ℝ, 0 < l → l < L → ¬ LPF.CondIII vp vm l) : LPF.LamStar vp vm = (L : EReal) := by
  apply le_antisymm
  · exact (LPF.lamStar_le_iff hvp hvm hL).2 h3
  · by_contra hlt
    push Not at hlt
    obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have h1 := LPF.one_le_lamStar hvp hvm
    have hx0 : (1 : EReal) < x := lt_of_le_of_lt h1 hx1
    have hx0' : (0 : ℝ) < x := by
      have : (1 : ℝ) < x := by exact_mod_cast hx0
      linarith
    have hxL : x < L := by exact_mod_cast hx2
    exact h2 x hx0' hxL ((LPF.lamStar_le_iff hvp hvm hx0').1 hx1.le)

lemma tightA {n : ℕ} {vp vm : Finset (Fin n) → ℝ} (L : ℝ) (B : Finset (Fin n))
    (he : 1 - vp (univ \ B) = L * vm B) (hp : 0 < vm B) :
    ∀ l : ℝ, 0 < l → l < L → ¬ LPF.CondIII vp vm l := by
  intro l _ hl h
  have := h.1 B
  rw [he] at this
  nlinarith

lemma tightB {n : ℕ} {vp vm : Finset (Fin n) → ℝ} (L : ℝ) (A : Finset (Fin n))
    (he : vp A = L * (1 - vm (univ \ A))) (hp : 0 < 1 - vm (univ \ A)) :
    ∀ l : ℝ, 0 < l → l < L → ¬ LPF.CondIII vp vm l := by
  intro l _ hl h
  have := h.2 A
  rw [he] at this
  nlinarith

def TightQ {n : ℕ} (P M : Finset (Fin n) → ℚ) (L : ℚ) : Prop :=
  (∃ B : Finset (Fin n), 1 - P (univ \ B) = L * M B ∧ 0 < M B) ∨
  (∃ A : Finset (Fin n), P A = L * (1 - M (univ \ A)) ∧ 0 < 1 - M (univ \ A))

/-- assembling one instance -/
theorem randOK_of (n : ℕ) (hn : n ≤ 5) (P M : Finset (Fin n) → ℚ) (L : ℚ) (hL : 0 < L)
    (hcp : CapQ P) (hcm : CapQ M) (h1 : FamI1Q P) (h2 : FamI2Q P) (h3 : FamI1Q (conjQ M))
    (h4 : FamI2Q (conjQ M)) (h5 : FamIIIaQ P M L) (h6 : FamIIIbQ P M L) (ht : TightQ P M L)
    (hctrl : ∃ X Y : Fin n → ℝ, LPF.AntiComonotonic X Y ∧
      LPF.PT (castQ P) (castQ M) ((L : ℝ) - 1/100) (X + Y) <
        LPF.PT (castQ P) (castQ M) ((L : ℝ) - 1/100) X + LPF.PT (castQ P) (castQ M) ((L : ℝ) - 1/100) Y) :
    RandOK n (castQ P) (castQ M) (L : ℝ) := by
  have cp := capQ_cast P hcp
  have cm := capQ_cast M hcm
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have pc1 : LPF.PseudoConvex (castQ P) :=
    fun A B hAB => ⟨famI1_cast P h1 A B hAB, famI2_cast P h2 A B hAB⟩
  have pc2 : LPF.PseudoConvex (LPF.conj (castQ M)) := by
    rw [conj_castQ]
    exact fun A B hAB => ⟨famI1_cast _ h3 A B hAB, famI2_cast _ h4 A B hAB⟩
  have c3 : LPF.CondIII (castQ P) (castQ M) (L : ℝ) := ⟨famIIIa_cast P M L h5, famIIIb_cast P M L h6⟩
  refine ⟨cp, cm, pc1, pc2, lamStar_eq_of cp cm L hL' c3 ?_, suff_enum n hn cp cm hL' ⟨pc1, pc2, c3⟩, hctrl⟩
  rcases ht with ⟨B, he, hp⟩ | ⟨A, he, hp⟩
  · exact tightA (L : ℝ) B (by simp only [castQ]; exact_mod_cast he) (by simp only [castQ]; exact_mod_cast hp)
  · exact tightB (L : ℝ) A (by simp only [castQ]; exact_mod_cast he) (by simp only [castQ]; exact_mod_cast hp)

/-- anticomonotonicity of an integer pair, checked on integers -/
def acZ (n : ℕ) (g : List ℤ) : Prop :=
  ∀ s t : Fin n, 0 ≤ (g.getD s 0 - g.getD t 0) * (-(g.getD (n + s) 0) + g.getD (n + t) 0)

instance (n : ℕ) (g : List ℤ) : Decidable (acZ n g) := by unfold acZ; infer_instance

lemma ac_ofZ (n : ℕ) (g : List ℤ) (h : acZ n g) : LPF.AntiComonotonic (ofZ n g).1 (ofZ n g).2 := by
  intro s t
  have := h s t
  simp only [ofZ]
  have e : (-(g.getD (n + s) 0 : ℝ) - -(g.getD (n + t) 0 : ℝ)) = ((-(g.getD (n + s) 0) + g.getD (n + t) 0 : ℤ) : ℝ) := by
    push_cast; ring
  rw [e]
  exact_mod_cast this

/-- the control: `F < 0` at an AC integer pair -/
lemma ctrl_of (n : ℕ) (vp vm : Finset (Fin n) → ℝ) (l : ℝ) (g : List ℤ) (hac : acZ n g)
    (hF : Fgap vp vm l (ofZ n g) < 0) :
    ∃ X Y : Fin n → ℝ, LPF.AntiComonotonic X Y ∧ LPF.PT vp vm l (X + Y) < LPF.PT vp vm l X + LPF.PT vp vm l Y := by
  refine ⟨(ofZ n g).1, (ofZ n g).2, ac_ofZ n g hac, ?_⟩
  unfold Fgap at hF
  have e : (ofZ n g).1 + (ofZ n g).2 = fun i => (ofZ n g).1 i + (ofZ n g).2 i := rfl
  rw [e]; linarith

end FanO
