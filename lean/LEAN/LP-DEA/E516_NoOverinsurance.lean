/-
CREDIT result: Part E, Proposition 5.16 (pE:prop:B7, "no over-insurance for comonotone losses")
Statement in words: Let the losses be comonotone with finite support, N >= 2, f concave, the premium
  (1+rho) rho_g(I_i(X)) for any distortion g.  At every symmetric Nash equilibrium the cession is zero
  on every segment with m_0 > 0, where m_0(t) = (1+rho) g(S_X(t)) - f(S_X(t)); hence the equilibrium
  contract is pointwise at most the no-default optimum I_0.
Lean statement: `LPDEA.E516.B7` (CREDIT form, f concave), `LPDEA.E516.B7_le_I0max` (the "hence"
  part), and the stronger `LPDEA.E516.no_overinsurance` (same conclusion WITHOUT concavity of f).
Definitions and fidelity (partE.tex l.125-127 setting of the pro-rata game, l.140-141 statement;
  H14-note.tex l.414-427):
  * Loss: finite support on the grid 0 = x_0 < x_1 < ... < x_n with probabilities q_k >= 0 summing
    to 1 (`Loss`); "comonotone losses with a common law" = all players face the same X (comonotone
    random variables with equal laws are a.s. equal), as in the note's proof ("symmetric profile").
  * contracts I ∈ C restricted to the grid: I(x_0) = I(0) = 0 and 0 <= I(x_k) - I(x_{k-1}) <=
    x_k - x_{k-1} (`IsAdm`); this is exactly the set of restrictions of admissible indemnities
    (linear interpolation extends any such vector), and only these values enter all costs.
    "Cession zero on segment j" = I(x_j) = I(x_{j-1}) (the MIF vanishes a.e. on (x_{j-1}, x_j]).
  * S_j = P(X >= x_j) = S_X(t) for t in (x_{j-1}, x_j]; m_0 on segment j is
    (1+rho) g(S_j) - f(S_j) (`m0`).
  * distortion (partE.tex l.15): nondecreasing on [0,1], value 0 at 0 and 1 at 1 (`Distortion`).
    rho_phi(Z) = ∫_0^∞ phi(P(Z > t)) dt (`rho`, written as an interval integral up to sum|z|,
    beyond which the integrand is phi(0) = 0; `rho_eq_of_ge`).
  * premium P(I) = (1+rho) rho_g(I(X)) (`prem`); insurer funds A + sum_j P_j; total promise
    T = sum_j I_j(X); paid fraction min{1, funds/T}, fraction 1 if T = 0 (`Rfrac`, partE.tex l.126);
    player's cost rho_f(X - R I_i(X)) + P_i (`J`).  Symmetric Nash equilibrium (`IsSymNE`): all use I
    and no player gains by any admissible unilateral deviation.
  * Parameters: N >= 2 players, capital A >= 0, loading rho >= 0 (CREDIT's setting has rho > 0;
    rho >= 0 is weaker, so the theorem is stronger).
  * I_0^max(x_k) = sum_{l<=k, m0_l <= 0} (x_l - x_{l-1}) (the no-default optimum with h = 1 on
    {m0 <= 0}, as in H14-note.tex l.415: CREDIT's "the no-default optimum I_0" is read as this
    maximal one; any I_0 of the sign rule agrees with it off {m0 = 0}).
Proof route: H14-note.tex l.417-420 (remove epsilon of segment j and compare costs), made exact:
  instead of a first-order expansion with o(epsilon) and subadditivity, we prove the pointwise bound
  X - Rec_eps <= (X - Rec_0) + eps (a 1{X >= x_j} + b) for an explicit small eps, where both
  X - Rec_0 = X - min(I(X), K) and the bump are nondecreasing functions of X; for nondecreasing
  functions of X, rho_f is the explicit sum  sum_k (z_k - z_{k-1}) f(S_k)  (`rho_formula`), so the
  bump costs exactly eps (a f(S_j) + b); monotonicity of rho_f finishes (`rho_mono`).  The two cases
  are those of the note: no default at or below x_{j-1} (a = max(1, Gamma), b = 0) and default below
  x_j (a = (1+theta)(N-1)/N, b = (1+theta) c/N); in both a f(S_j) + b < c = (1+rho) g(S_j).
FINDING: concavity of f is never used (only monotonicity of rho_f and its additivity for
  nondecreasing functions of X, which hold for every distortion).  So the proposition holds for every
  distortion f; the note (l.426) lists necessity of concavity as open and found no counterexample.
Not covered: nothing in the statement.
-/
import Mathlib

namespace LPDEA.E516

open Finset MeasureTheory Set

/-- A finite-support loss on the grid `0 = x_0 < … < x_n`. -/
structure Loss where
  n : ℕ
  x : ℕ → ℝ
  q : ℕ → ℝ
  x0 : x 0 = 0
  xinc : ∀ k < n, x k < x (k+1)
  q_nonneg : ∀ k, 0 ≤ q k
  q_sum : ∑ k ∈ range (n+1), q k = 1

/-- A distortion: nondecreasing on `[0,1]`, `0 ↦ 0`, `1 ↦ 1`. -/
structure Distortion where
  φ : ℝ → ℝ
  mono : MonotoneOn φ (Icc 0 1)
  zero : φ 0 = 0
  one : φ 1 = 1

variable (L : Loss)

/-- `P(z(X) > t)`. -/
noncomputable def Pgt (z : ℕ → ℝ) (t : ℝ) : ℝ := ∑ l ∈ range (L.n+1), if t < z l then L.q l else 0
/-- `S_k = P(X ≥ x_k)`. -/
def S (k : ℕ) : ℝ := ∑ l ∈ range (L.n+1), if k ≤ l then L.q l else 0
/-- `ρ_φ(z(X)) = ∫_0^∞ φ(P(z(X) > t)) dt`; the integrand vanishes beyond `Σ|z|`. -/
noncomputable def rho (D : Distortion) (z : ℕ → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..(∑ l ∈ range (L.n+1), |z l|), D.φ (Pgt L z t)

def prev (z : ℕ → ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else z (k-1)

lemma prev_succ (z : ℕ → ℝ) (k : ℕ) : prev z (k+1) = z k := by simp [prev]

lemma Pgt_mem (z : ℕ → ℝ) (t : ℝ) : Pgt L z t ∈ Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg (fun l _ => ?_), ?_⟩
  · split_ifs
    · exact L.q_nonneg l
    · exact le_rfl
  · rw [← L.q_sum]; apply sum_le_sum; intro l _
    split_ifs
    · exact le_rfl
    · exact L.q_nonneg l

lemma S_mem (k : ℕ) : S L k ∈ Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg (fun l _ => ?_), ?_⟩
  · split_ifs
    · exact L.q_nonneg l
    · exact le_rfl
  · rw [← L.q_sum]; apply sum_le_sum; intro l _
    split_ifs
    · exact le_rfl
    · exact L.q_nonneg l

lemma S_zero : S L 0 = 1 := by simp [S, L.q_sum]

lemma Pgt_anti (z : ℕ → ℝ) : Antitone (Pgt L z) := by
  intro t t' h
  apply sum_le_sum; intro l _
  by_cases h1 : t' < z l
  · have : t < z l := lt_of_le_of_lt h h1
    simp [h1, this]
  · simp only [h1, ite_false]
    split_ifs
    · exact L.q_nonneg l
    · exact le_rfl

lemma integrand_anti (D : Distortion) (z : ℕ → ℝ) : Antitone (fun t => D.φ (Pgt L z t)) :=
  fun _ _ h => D.mono (Pgt_mem L z _) (Pgt_mem L z _) (Pgt_anti L z h)

lemma integrand_zero (D : Distortion) (z : ℕ → ℝ) (t : ℝ)
    (ht : ∀ l ∈ range (L.n+1), z l ≤ t) : D.φ (Pgt L z t) = 0 := by
  have : Pgt L z t = 0 := sum_eq_zero (fun l hl => by simp [not_lt.mpr (ht l hl)])
  rw [this, D.zero]

lemma le_abs_sum (z : ℕ → ℝ) (l : ℕ) (hl : l ∈ range (L.n+1)) :
    z l ≤ ∑ m ∈ range (L.n+1), |z m| :=
  le_trans (le_abs_self _) (single_le_sum (f := fun m => |z m|) (fun _ _ => abs_nonneg _) hl)

/-- `ρ` is the integral up to any bound beyond `Σ|z|` (so it is `∫_0^∞`). -/
lemma rho_eq_of_ge (D : Distortion) (z : ℕ → ℝ) (B : ℝ)
    (hB : ∑ m ∈ range (L.n+1), |z m| ≤ B) :
    rho L D z = ∫ t in (0:ℝ)..B, D.φ (Pgt L z t) := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := 0) (b := ∑ m ∈ range (L.n+1), |z m|) (c := B)
    ((integrand_anti L D z).intervalIntegrable) ((integrand_anti L D z).intervalIntegrable)
  have h0 : ∫ t in (∑ m ∈ range (L.n+1), |z m|)..B, D.φ (Pgt L z t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le hB] at ht
      exact integrand_zero L D z t (fun l hl => le_trans (le_abs_sum L z l hl) ht.1)
  unfold rho; rw [← h, h0, add_zero]

/-- Monotonicity of `ρ`. -/
lemma rho_mono (D : Distortion) (z z' : ℕ → ℝ) (h : ∀ l ∈ range (L.n+1), z l ≤ z' l) :
    rho L D z ≤ rho L D z' := by
  set B := ∑ m ∈ range (L.n+1), |z m| + ∑ m ∈ range (L.n+1), |z' m| with hB
  have h1 : 0 ≤ ∑ m ∈ range (L.n+1), |z m| := sum_nonneg (fun _ _ => abs_nonneg _)
  have h2 : 0 ≤ ∑ m ∈ range (L.n+1), |z' m| := sum_nonneg (fun _ _ => abs_nonneg _)
  rw [rho_eq_of_ge L D z B (by linarith), rho_eq_of_ge L D z' B (by linarith)]
  apply intervalIntegral.integral_mono_on (by linarith)
    ((integrand_anti L D z).intervalIntegrable) ((integrand_anti L D z').intervalIntegrable)
  intro t _
  apply D.mono (Pgt_mem L z t) (Pgt_mem L z' t)
  apply sum_le_sum; intro l hl
  by_cases h1 : t < z l
  · simp [h1, lt_of_lt_of_le h1 (h l hl)]
  · simp only [h1, ite_false]
    split_ifs
    · exact L.q_nonneg l
    · exact le_rfl

/-- `ρ` of a nondecreasing function of `X`: `Σ_k (z_k - z_{k-1}) φ(S_k)`. -/
lemma rho_formula (D : Distortion) (z : ℕ → ℝ) (hz0 : 0 ≤ z 0)
    (hmono : ∀ k < L.n, z k ≤ z (k+1)) :
    rho L D z = ∑ k ∈ range (L.n+1), (z k - prev z k) * D.φ (S L k) := by
  have hmono' : ∀ l m, l ≤ m → m ≤ L.n → z l ≤ z m := by
    intro l m hlm hm
    induction m, hlm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hlm ih => exact le_trans (ih (by omega)) (hmono m (by omega))
  have hzn : z L.n ≤ ∑ m ∈ range (L.n+1), |z m| := le_abs_sum L z L.n (mem_range.mpr (by omega))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := 0) (b := z L.n) (c := ∑ m ∈ range (L.n+1), |z m|)
    ((integrand_anti L D z).intervalIntegrable) ((integrand_anti L D z).intervalIntegrable)
  have htail : ∫ t in (z L.n)..(∑ m ∈ range (L.n+1), |z m|), D.φ (Pgt L z t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le hzn] at ht
      exact integrand_zero L D z t (fun l hl => le_trans (hmono' l L.n
        (by have := mem_range.mp hl; omega) le_rfl) ht.1)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t => D.φ (Pgt L z t)) (a := prev z) (n := L.n+1)
    (fun k _ => (integrand_anti L D z).intervalIntegrable)
  have ha0 : prev z 0 = 0 := by simp [prev]
  rw [ha0, prev_succ] at hsum
  have hpiece : ∀ k ∈ range (L.n+1),
      ∫ t in (prev z k)..(prev z (k+1)), D.φ (Pgt L z t) = (z k - prev z k) * D.φ (S L k) := by
    intro k hk
    have hk' := mem_range.mp hk
    rw [prev_succ]
    have hle : prev z k ≤ z k := by
      unfold prev; split_ifs with h0
      · subst h0; exact hz0
      · exact hmono' (k-1) k (by omega) (by omega)
    rw [intervalIntegral.integral_congr_ae (g := fun _ => D.φ (S L k))]
    · rw [intervalIntegral.integral_const, smul_eq_mul]
    · filter_upwards [Measure.ae_ne volume (z k)] with t hne hmem
      rw [uIoc_of_le hle] at hmem
      have ht1 : prev z k < t := hmem.1
      have ht2 : t < z k := lt_of_le_of_ne hmem.2 hne
      congr 1
      unfold Pgt S
      apply sum_congr rfl; intro l hl
      have hl' := mem_range.mp hl
      by_cases hkl : k ≤ l
      · have : t < z l := lt_of_lt_of_le ht2 (hmono' k l hkl (by omega))
        simp [hkl, this]
      · have hk0 : k ≠ 0 := by omega
        have : z l ≤ prev z k := by
          simp only [prev, hk0, ite_false]; exact hmono' l (k-1) (by omega) (by omega)
        simp [hkl, not_lt.mpr (le_trans this ht1.le)]
  unfold rho
  rw [← hsplit, htail, add_zero, ← hsum]
  exact sum_congr rfl hpiece

/-! ### The pro-rata recovery game with identical (comonotone) losses -/

def IsAdm (I : ℕ → ℝ) : Prop :=
  I 0 = 0 ∧ ∀ k < L.n, 0 ≤ I (k+1) - I k ∧ I (k+1) - I k ≤ L.x (k+1) - L.x k

noncomputable def prem (ρ : ℝ) (g : Distortion) (I : ℕ → ℝ) : ℝ := (1 + ρ) * rho L g I

noncomputable def funds (N : ℕ) (A ρ : ℝ) (g : Distortion) (I I' : ℕ → ℝ) : ℝ :=
  A + ((N:ℝ) - 1) * prem L ρ g I + prem L ρ g I'

def Tot (N : ℕ) (I I' : ℕ → ℝ) (k : ℕ) : ℝ := ((N:ℝ) - 1) * I k + I' k

open Classical in
/-- Paid fraction: `min{1, funds/T}`, and `1` if `T = 0`. -/
noncomputable def Rfrac (N : ℕ) (A ρ : ℝ) (g : Distortion) (I I' : ℕ → ℝ) (k : ℕ) : ℝ :=
  if Tot N I I' k = 0 then 1 else min 1 (funds L N A ρ g I I' / Tot N I I' k)

/-- Retained loss of a player using `I'` while the others use `I`. -/
noncomputable def ret (N : ℕ) (A ρ : ℝ) (g : Distortion) (I I' : ℕ → ℝ) (k : ℕ) : ℝ :=
  L.x k - Rfrac L N A ρ g I I' k * I' k

/-- Cost of a player using `I'` while the others use `I`. -/
noncomputable def J (N : ℕ) (A ρ : ℝ) (f g : Distortion) (I I' : ℕ → ℝ) : ℝ :=
  rho L f (ret L N A ρ g I I') + prem L ρ g I'

def IsSymNE (N : ℕ) (A ρ : ℝ) (f g : Distortion) (I : ℕ → ℝ) : Prop :=
  IsAdm L I ∧ ∀ I', IsAdm L I' → J L N A ρ f g I I ≤ J L N A ρ f g I I'

noncomputable def m0 (ρ : ℝ) (f g : Distortion) (j : ℕ) : ℝ :=
  (1 + ρ) * g.φ (S L j) - f.φ (S L j)

lemma adm_mono (I : ℕ → ℝ) (hI : IsAdm L I) : ∀ l m, l ≤ m → m ≤ L.n → I l ≤ I m := by
  intro l m hlm hm
  induction m, hlm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hlm ih => have := (hI.2 m (by omega)).1; linarith [ih (by omega)]

lemma adm_nonneg (I : ℕ → ℝ) (hI : IsAdm L I) (k : ℕ) (hk : k ≤ L.n) : 0 ≤ I k := by
  have := adm_mono L I hI 0 k (Nat.zero_le _) hk; rw [hI.1] at this; exact this

lemma prem_formula (ρ : ℝ) (g : Distortion) (I : ℕ → ℝ) (hI : IsAdm L I) :
    prem L ρ g I = (1 + ρ) * ∑ k ∈ range (L.n+1), (I k - prev I k) * g.φ (S L k) := by
  unfold prem
  rw [rho_formula L g I (by rw [hI.1]) (fun k hk => by linarith [(hI.2 k hk).1])]

lemma prem_nonneg (ρ : ℝ) (hρ : 0 ≤ ρ) (g : Distortion) (I : ℕ → ℝ) (hI : IsAdm L I) :
    0 ≤ prem L ρ g I := by
  rw [prem_formula L ρ g I hI]
  apply mul_nonneg (by linarith)
  apply sum_nonneg; intro k hk
  apply mul_nonneg
  · unfold prev; split_ifs with h0
    · subst h0; rw [hI.1]; simp
    · have := (hI.2 (k-1) (by have := mem_range.mp hk; omega)).1
      have e : k - 1 + 1 = k := by omega
      rw [e] at this; exact this
  · have := g.mono (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ Set.Icc 0 1) (S_mem L k) (S_mem L k).1
    rw [g.zero] at this; exact this

/-- Finite positive lower bound. -/
lemma exists_pos_lb (s : Finset ℕ) (h : ℕ → ℝ) (hpos : ∀ k ∈ s, 0 < h k) :
    ∃ η > 0, ∀ k ∈ s, η ≤ h k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | insert a s ha ih =>
    obtain ⟨η, hη, hηs⟩ := ih (fun k hk => hpos k (mem_insert_of_mem hk))
    refine ⟨min (h a) η, lt_min (hpos a (mem_insert_self a s)) hη, fun k hk => ?_⟩
    rcases mem_insert.mp hk with e | e
    · subst e; exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (hηs k e)

/-- Lower bound for the received amount `R · v` with `R = min{1, Φ/T}`. -/
lemma rec_ge (v T Φ Lb : ℝ) (hv : 0 ≤ v) (hT : 0 < T) (h1 : Lb ≤ v) (h2 : Lb ≤ Φ / T * v) :
    Lb ≤ (if T = 0 then 1 else min 1 (Φ / T)) * v := by
  rw [if_neg hT.ne', min_mul_of_nonneg _ _ hv, one_mul]
  exact le_min h1 h2

/-- The key algebraic inequality in default states. -/
lemma alg (F I ε c Nr θ : ℝ) (hN : 1 ≤ Nr) (hF : F ≤ Nr * I) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hD : 0 < Nr * I - ε) (hθ : (1 + θ) * ε ≤ θ * Nr * I) (hθ0 : 0 ≤ θ) (hIε : 0 ≤ I - ε) :
    F / Nr - ε * ((1 + θ) * (Nr - 1 + c) / Nr) ≤ (F - ε * c) / (Nr * I - ε) * (I - ε) := by
  have hNpos : 0 < Nr := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hD]
  -- (F/N)(NI-ε) - (F-εc)(I-ε) = ε((N-1)F/N + Ic - εc)
  have key : F / Nr * (Nr * I - ε) - (F - ε * c) * (I - ε)
      = ε * ((Nr - 1) * F / Nr + I * c - ε * c) := by field_simp; ring
  have b1 : (Nr - 1) * F / Nr ≤ (Nr - 1) * I := by
    rw [div_le_iff₀ hNpos]; nlinarith
  have b2 : (Nr - 1) * F / Nr + I * c - ε * c ≤ (Nr - 1 + c) * I := by nlinarith
  have b3 : Nr * I ≤ (1 + θ) * (Nr * I - ε) := by nlinarith
  have hc' : 0 ≤ Nr - 1 + c := by linarith
  have b4 : (Nr - 1 + c) * I ≤ (1 + θ) * (Nr - 1 + c) / Nr * (Nr * I - ε) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos]
    nlinarith [mul_le_mul_of_nonneg_left b3 hc']
  have e : (F / Nr - ε * ((1 + θ) * (Nr - 1 + c) / Nr)) * (Nr * I - ε)
      = F / Nr * (Nr * I - ε) - ε * ((1 + θ) * (Nr - 1 + c) / Nr * (Nr * I - ε)) := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (le_trans b2 b4) hε]

set_option maxHeartbeats 4000000 in
/-- **Main theorem** (no concavity of `f` needed). -/
theorem no_overinsurance (N : ℕ) (hN : 2 ≤ N) (A ρ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ)
    (f g : Distortion) (I : ℕ → ℝ) (hNE : IsSymNE L N A ρ f g I)
    (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ L.n) (hm : 0 < m0 L ρ f g j) :
    I j = I (j-1) := by
  by_contra hne
  obtain ⟨hadm, hbest⟩ := hNE
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  set Nr : ℝ := (N:ℝ) with hNrdef
  have hjj : j - 1 + 1 = j := by omega
  set dj := I j - I (j-1) with hdjdef
  have hdj : 0 < dj := by
    have := (hadm.2 (j-1) (by omega)).1
    rw [hjj] at this
    exact lt_of_le_of_ne this (fun h => hne (by linarith))
  have hImono := adm_mono L I hadm
  have hInn := adm_nonneg L I hadm
  have hIj : dj ≤ I j := by have := hInn (j-1) (by omega); linarith
  set fS := f.φ (S L j) with hfS
  set c := (1 + ρ) * g.φ (S L j) with hc
  have hfS0 : 0 ≤ fS := by
    have := f.mono (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ Set.Icc 0 1) (S_mem L j) (S_mem L j).1
    rw [f.zero] at this; exact this
  have hfS1 : fS ≤ 1 := by
    have := f.mono (S_mem L j) (⟨zero_le_one, le_rfl⟩ : (1:ℝ) ∈ Set.Icc 0 1) (S_mem L j).2
    rw [f.one] at this; exact this
  have hcf : fS < c := by unfold m0 at hm; linarith
  have hcpos : 0 < c := lt_of_le_of_lt hfS0 hcf
  set P := prem L ρ g I with hPdef
  have hP0 : 0 ≤ P := prem_nonneg L ρ hρ g I hadm
  set F := A + Nr * P with hFdef
  have hF0 : 0 ≤ F := by positivity
  set K := F / Nr with hKdef
  have hK0 : 0 ≤ K := div_nonneg hF0 (by linarith)
  have hFK : F = Nr * K := by rw [hKdef]; field_simp
  -- the deviation
  set dev : ℝ → ℕ → ℝ := fun ε k => I k - (if j ≤ k then ε else 0) with hdev
  have dev_adm : ∀ ε, 0 ≤ ε → ε ≤ dj → IsAdm L (dev ε) := by
    intro ε h0 h1
    refine ⟨by simp [hdev, hadm.1]; omega, fun k hk => ?_⟩
    have hk2 := hadm.2 k hk
    simp only [hdev]
    by_cases h1k : j ≤ k
    · have : j ≤ k + 1 := by omega
      simp only [h1k, this, ite_true]; constructor <;> linarith [hk2.1, hk2.2]
    · by_cases h2k : j ≤ k + 1
      · have hkj : k + 1 = j := by omega
        simp only [h1k, h2k, ite_true, ite_false]
        have e : k = j - 1 := by omega
        subst e; rw [hjj] at hk2 ⊢
        constructor <;> linarith [hk2.1, hk2.2]
      · simp only [h1k, h2k, ite_false, sub_zero]; exact hk2
  have prem_dev : ∀ ε, 0 ≤ ε → ε ≤ dj → prem L ρ g (dev ε) = P - ε * c := by
    intro ε h0 h1
    rw [prem_formula L ρ g (dev ε) (dev_adm ε h0 h1), hPdef, prem_formula L ρ g I hadm]
    have : ∀ k ∈ range (L.n+1), (dev ε k - prev (dev ε) k) * g.φ (S L k)
        = (I k - prev I k) * g.φ (S L k) - (if k = j then ε * g.φ (S L j) else 0) := by
      intro k _
      simp only [hdev, prev]
      by_cases hk0 : k = 0
      · subst hk0
        have : ¬ j ≤ 0 := by omega
        have : (0:ℕ) ≠ j := by omega
        simp [*]
      · simp only [hk0, ite_false]
        by_cases hkj : k = j
        · subst hkj
          have : ¬ k ≤ k - 1 := by omega
          simp [this] <;> ring
        · have e : (j ≤ k) ↔ (j ≤ k - 1) := by omega
          by_cases h' : j ≤ k
          · simp [h', e.mp h', hkj] <;> ring
          · have : ¬ j ≤ k - 1 := fun hh => h' (e.mpr hh)
            simp [h', this, hkj]
    rw [sum_congr rfl this, sum_sub_distrib, sum_ite_eq' (range (L.n+1)) j,
      if_pos (Finset.mem_range.mpr (by omega))]
    simp only [hc]; ring
  -- retained loss at the symmetric profile
  have rec0 : ∀ k ≤ L.n, Rfrac L N A ρ g I I k * I k = min (I k) K := by
    intro k hk
    unfold Rfrac
    have hT : Tot N I I k = Nr * I k := by simp only [Tot, hNrdef]; ring
    have hfu : funds L N A ρ g I I = F := by simp only [funds, hFdef, hNrdef, ← hPdef]; ring
    rcases eq_or_lt_of_le (hInn k hk) with h0 | hpos
    · rw [← h0]; simp [hK0]
    · have hT0 : Tot N I I k ≠ 0 := by rw [hT]; positivity
      rw [if_neg hT0, min_mul_of_nonneg _ _ hpos.le, one_mul, hT, hfu]
      congr 1; rw [hKdef]; field_simp
  set z0 : ℕ → ℝ := fun k => L.x k - min (I k) K with hz0def
  have ret0_eq : ∀ k ≤ L.n, ret L N A ρ g I I k = z0 k := by
    intro k hk; simp only [ret, hz0def, rec0 k hk]
  have z0_nn : 0 ≤ z0 0 := by simp [hz0def, L.x0, hadm.1, hK0]
  have z0_mono : ∀ k < L.n, z0 k ≤ z0 (k+1) := by
    intro k hk
    have h1 := (hadm.2 k hk).2
    have h2 := (hadm.2 k hk).1
    simp only [hz0def]
    have : min (I (k+1)) K - min (I k) K ≤ I (k+1) - I k := by
      rcases le_total (I (k+1)) K with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right h]
        rcases le_total (I k) K with h' | h'
        · rw [min_eq_left h']; linarith
        · rw [min_eq_right h']; linarith
    linarith
  -- choice of θ and the final strict inequality
  set Q := max ((Nr - 1 + c) * fS) ((Nr - 1) * fS + c) with hQ
  have hQ0 : 0 ≤ Q := le_trans (by nlinarith) (le_max_right _ _)
  have hQlt : Q < Nr * c := by
    apply max_lt
    · rcases le_or_gt c 1 with h | h
      · nlinarith
      · nlinarith
    · nlinarith
  set θ := (Nr * c - Q) / (2 * (Q + 1)) with hθ
  have hθpos : 0 < θ := div_pos (by linarith) (by linarith)
  have hθQ : (1 + θ) * Q < Nr * c := by
    have : θ * Q ≤ (Nr * c - Q) / 2 := by
      rw [hθ, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    nlinarith
  set Γ := (1 + θ) * (Nr - 1 + c) / Nr with hΓ
  -- bump bound ⟹ contradiction
  have finish : ∀ (ε a b : ℝ), 0 < ε → ε ≤ dj → 0 ≤ a → 0 ≤ b → a * fS + b < c →
      (∀ k ≤ L.n, ret L N A ρ g I (dev ε) k ≤ z0 k + ε * ((if j ≤ k then a else 0) + b)) →
      False := by
    intro ε a b hε hεd ha hb habc hbound
    set z' : ℕ → ℝ := fun k => z0 k + ε * ((if j ≤ k then a else 0) + b) with hz'
    have hz'0 : 0 ≤ z' 0 := by
      have : ¬ j ≤ 0 := by omega
      simp only [hz', this, ite_false, zero_add]; nlinarith
    have hz'mono : ∀ k < L.n, z' k ≤ z' (k+1) := by
      intro k hk
      simp only [hz']
      have := z0_mono k hk
      by_cases h1 : j ≤ k
      · have : j ≤ k + 1 := by omega
        simp only [h1, this, ite_true]; linarith
      · simp only [h1, ite_false]
        split_ifs <;> nlinarith
    have hrho' : rho L f z' = rho L f z0 + ε * (a * fS + b) := by
      rw [rho_formula L f z' hz'0 hz'mono, rho_formula L f z0 z0_nn z0_mono]
      have : ∀ k ∈ range (L.n+1), (z' k - prev z' k) * f.φ (S L k)
          = (z0 k - prev z0 k) * f.φ (S L k) + (if k = j then ε * a * fS else 0)
            + (if k = 0 then ε * b else 0) := by
        intro k _
        simp only [hz', prev]
        by_cases hk0 : k = 0
        · subst hk0
          have h1 : ¬ j ≤ 0 := by omega
          have h2 : (0:ℕ) ≠ j := by omega
          simp only [h1, h2, ite_false, ite_true, S_zero, f.one]; ring
        · simp only [hk0, ite_false, add_zero]
          by_cases hkj : k = j
          · subst hkj
            have : ¬ k ≤ k - 1 := by omega
            simp only [le_refl, this, ite_true, ite_false, hfS]; ring
          · have e : (j ≤ k) ↔ (j ≤ k - 1) := by omega
            by_cases h' : j ≤ k
            · simp only [h', e.mp h', hkj, ite_true, ite_false]; ring
            · have : ¬ j ≤ k - 1 := fun hh => h' (e.mpr hh)
              simp only [h', this, hkj, ite_false]; ring
      rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, sum_ite_eq' (range (L.n+1)) j,
        sum_ite_eq' (range (L.n+1)) 0, if_pos (Finset.mem_range.mpr (by omega)),
        if_pos (Finset.mem_range.mpr (by omega))]
      ring
    have hJdev : J L N A ρ f g I (dev ε) ≤ rho L f z0 + ε * (a * fS + b) + (P - ε * c) := by
      unfold J
      rw [prem_dev ε hε.le hεd, ← hrho']
      have := rho_mono L f (ret L N A ρ g I (dev ε)) z'
        (fun k hk => hbound k (by have := Finset.mem_range.mp hk; omega))
      linarith
    have hJ0 : J L N A ρ f g I I = rho L f z0 + P := by
      unfold J
      congr 1
      unfold rho
      have : ∀ t, Pgt L (ret L N A ρ g I I) t = Pgt L z0 t := by
        intro t; unfold Pgt; apply sum_congr rfl; intro k hk
        rw [ret0_eq k (by have := Finset.mem_range.mp hk; omega)]
      have hs : ∑ l ∈ range (L.n+1), |ret L N A ρ g I I l| = ∑ l ∈ range (L.n+1), |z0 l| :=
        sum_congr rfl (fun k hk => by rw [ret0_eq k (by have := Finset.mem_range.mp hk; omega)])
      simp only [this, hs]
    have := hbest (dev ε) (dev_adm ε hε.le hεd)
    have hgain : ε * (a * fS + b) < ε * c := mul_lt_mul_of_pos_left habc hε
    linarith
  -- facts for the deviation
  have hfunds_dev : ∀ ε, 0 ≤ ε → ε ≤ dj → funds L N A ρ g I (dev ε) = F - ε * c := by
    intro ε h0 h1
    simp only [funds, prem_dev ε h0 h1, hFdef, hNrdef, ← hPdef]; ring
  have hTot_dev : ∀ ε k, Tot N I (dev ε) k = Nr * I k - (if j ≤ k then ε else 0) := by
    intro ε k; simp only [Tot, hdev, hNrdef]; ring
  -- received amounts below j and above j
  have below : ∀ ε, 0 ≤ ε → ε ≤ dj → ∀ k ≤ L.n, ¬ j ≤ k → ∀ Lb, Lb ≤ I k →
      Lb ≤ (F - ε * c) / Nr → Lb ≤ min (I k) K →
      Lb ≤ Rfrac L N A ρ g I (dev ε) k * dev ε k := by
    intro ε h0 h1 k hk hjk Lb hL1 hL2 hL3
    have hdk : dev ε k = I k := by simp [hdev, hjk]
    rw [hdk]
    rcases eq_or_lt_of_le (hInn k hk) with h | hpos
    · rw [← h] at hL3 ⊢; simp only [mul_zero]; rw [min_eq_left hK0] at hL3; exact hL3
    · unfold Rfrac
      rw [hfunds_dev ε h0 h1, hTot_dev, if_neg hjk, sub_zero]
      apply rec_ge _ _ _ _ hpos.le (by positivity) hL1
      have hIk0 : I k ≠ 0 := hpos.ne'
      have hNr0 : Nr ≠ 0 := by linarith
      have : (F - ε * c) / (Nr * I k) * I k = (F - ε * c) / Nr := by field_simp
      rw [this]; exact hL2
  have above : ∀ ε, 0 < ε → ε ≤ dj → ∀ k ≤ L.n, j ≤ k → ∀ Lb, Lb ≤ I k - ε →
      Lb ≤ (F - ε * c) / (Nr * I k - ε) * (I k - ε) →
      Lb ≤ Rfrac L N A ρ g I (dev ε) k * dev ε k := by
    intro ε h0 h1 k hk hjk Lb hL1 hL2
    have hIk : I j ≤ I k := hImono j k hjk hk
    have hdk : dev ε k = I k - ε := by simp [hdev, hjk]
    rw [hdk]
    unfold Rfrac
    rw [hfunds_dev ε h0.le h1, hTot_dev, if_pos hjk]
    have hT : 0 < Nr * I k - ε := by nlinarith
    exact rec_ge _ _ _ _ (by linarith) hT hL1 hL2
  -- the two cases
  by_cases hα : ∀ k < j, I k < K
  · -- Case α: no default strictly below x_j
    obtain ⟨η, hη, hηs⟩ := exists_pos_lb ((range (L.n+1)).filter (fun k => Nr * I k < F))
      (fun k => F - Nr * I k) (fun k hk => by have := (mem_filter.mp hk).2; simp; linarith)
    have hgap : ∀ k ≤ L.n, Nr * I k < F → η ≤ F - Nr * I k := fun k hk h =>
      hηs k (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)
    set ε := min (min dj (η / c)) (θ * Nr * I j / (1 + θ)) with hεdef
    have hε0 : 0 < ε := lt_min (lt_min hdj (div_pos hη hcpos))
      (div_pos (by have := lt_of_lt_of_le hdj hIj; positivity) (by linarith))
    have hεd : ε ≤ dj := le_trans (min_le_left _ _) (min_le_left _ _)
    have hεc : ε * c ≤ η := by
      have h1 : ε ≤ min dj (η / c) := min_le_left _ _
      have h2 : min dj (η / c) ≤ η / c := min_le_right _ _
      have := le_trans h1 h2
      rw [le_div_iff₀ hcpos] at this; linarith
    have hεθ : (1 + θ) * ε ≤ θ * Nr * I j := by
      have := (min_le_right _ _ : ε ≤ θ * Nr * I j / (1 + θ))
      rw [le_div_iff₀ (by linarith)] at this; linarith
    have hθk : ∀ k, I j ≤ I k → (1 + θ) * ε ≤ θ * Nr * I k := fun k h => le_trans hεθ (by
      have := mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos hθpos (by linarith : (0:ℝ) < Nr)))
      linarith)
    have hDk : ∀ k, I j ≤ I k → 0 < Nr * I k - ε := fun k h => by
      have : 2 * I k ≤ Nr * I k := mul_le_mul_of_nonneg_right hNr (by linarith)
      linarith
    set a := max 1 Γ with ha
    refine finish ε a 0 hε0 hεd (le_trans zero_le_one (le_max_left _ _)) le_rfl ?_ ?_
    · rw [add_zero]
      rcases le_total 1 Γ with h | h
      · rw [ha, max_eq_right h, hΓ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        have := mul_le_mul_of_nonneg_left (le_max_left ((Nr - 1 + c) * fS) ((Nr - 1) * fS + c))
          (by linarith : (0:ℝ) ≤ 1 + θ)
        rw [← hQ] at this
        nlinarith
      · rw [ha, max_eq_left h, one_mul]; exact hcf
    · intro k hk
      simp only [ret, hz0def]
      have key : min (I k) K - ε * ((if j ≤ k then a else 0) + 0) ≤
          Rfrac L N A ρ g I (dev ε) k * dev ε k := by
        by_cases hjk : j ≤ k
        · simp only [hjk, ite_true, add_zero]
          have hIk : I j ≤ I k := hImono j k hjk hk
          have ha1 : 1 ≤ a := le_max_left _ _
          have haΓ : Γ ≤ a := le_max_right _ _
          have h1 : min (I k) K - ε * a ≤ I k - ε := by
            have := min_le_left (I k) K
            have := mul_le_mul_of_nonneg_left ha1 hε0.le
            linarith
          apply above ε hε0 hεd k hk hjk _ h1
          by_cases hdef : Nr * I k < F
          · -- non-default: ratio ≥ 1
            have hg := hgap k hk hdef
            have hT : 0 < Nr * I k - ε := by nlinarith
            have hr : 1 ≤ (F - ε * c) / (Nr * I k - ε) := by
              rw [le_div_iff₀ hT]; linarith
            have : I k - ε ≤ (F - ε * c) / (Nr * I k - ε) * (I k - ε) := by
              nlinarith
            linarith
          · push Not at hdef
            have hal := alg F (I k) ε c Nr θ (by linarith) hdef hε0.le hcpos.le (hDk k hIk)
              (hθk k hIk) hθpos.le (by linarith)
            have : min (I k) K - ε * a ≤ K - ε * Γ := by
              have := min_le_right (I k) K
              have := mul_le_mul_of_nonneg_left haΓ hε0.le
              linarith
            rw [hKdef] at this; rw [hΓ] at this; linarith
        · simp only [hjk, ite_false, add_zero, mul_zero, sub_zero]
          have hkj : k < j := by omega
          have hIK := hα k hkj
          have hg := hgap k hk (by rw [hFK]; nlinarith)
          apply below ε hε0.le hεd k hk hjk _ (min_le_left _ _)
          · rw [min_eq_left hIK.le, le_div_iff₀ (by linarith)]; linarith
          · exact le_rfl
      linarith
  · -- Case β: default (or boundary) strictly below x_j
    push Not at hα
    obtain ⟨k0, hk0, hk0K⟩ := hα
    have hIjK : K < I j := by
      have := hImono k0 (j-1) (by omega) (by omega)
      linarith
    set ε := min (min dj (I j - K)) (θ * Nr * I j / (1 + θ)) with hεdef
    have hε0 : 0 < ε := lt_min (lt_min hdj (by linarith))
      (div_pos (by have := lt_of_lt_of_le hdj hIj; positivity) (by linarith))
    have hεd : ε ≤ dj := le_trans (min_le_left _ _) (min_le_left _ _)
    have hεK : ε ≤ I j - K := le_trans (min_le_left _ _) (min_le_right _ _)
    have hεθ : (1 + θ) * ε ≤ θ * Nr * I j := by
      have := (min_le_right _ _ : ε ≤ θ * Nr * I j / (1 + θ))
      rw [le_div_iff₀ (by linarith)] at this; linarith
    have hθk : ∀ k, I j ≤ I k → (1 + θ) * ε ≤ θ * Nr * I k := fun k h => le_trans hεθ (by
      have := mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos hθpos (by linarith : (0:ℝ) < Nr)))
      linarith)
    have hDk : ∀ k, I j ≤ I k → 0 < Nr * I k - ε := fun k h => by
      have : 2 * I k ≤ Nr * I k := mul_le_mul_of_nonneg_right hNr (by linarith)
      linarith
    set a := (1 + θ) * (Nr - 1) / Nr with ha
    set b := (1 + θ) * c / Nr with hb
    have hb0 : 0 ≤ b := by rw [hb]; exact div_nonneg (by nlinarith) (by linarith)
    have hεb : 0 ≤ ε * b := mul_nonneg hε0.le hb0
    have hab : a + b = Γ := by rw [ha, hb, hΓ]; field_simp
    refine finish ε a b hε0 hεd (by rw [ha]; exact div_nonneg (by nlinarith) (by linarith))
      hb0 ?_ ?_
    · rw [ha, hb, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left (le_max_right ((Nr - 1 + c) * fS) ((Nr - 1) * fS + c))
        (by linarith : (0:ℝ) ≤ 1 + θ)
      rw [← hQ] at this
      nlinarith
    · intro k hk
      simp only [ret, hz0def]
      have key : min (I k) K - ε * ((if j ≤ k then a else 0) + b) ≤
          Rfrac L N A ρ g I (dev ε) k * dev ε k := by
        by_cases hjk : j ≤ k
        · simp only [hjk, ite_true]
          rw [hab]
          have hIk : I j ≤ I k := hImono j k hjk hk
          have hΓ0 : 0 ≤ Γ := by rw [hΓ]; exact div_nonneg (by nlinarith) (by linarith)
          have hmin : min (I k) K = K := min_eq_right (by linarith)
          rw [hmin]
          apply above ε hε0 hεd k hk hjk
          · have := mul_nonneg hε0.le hΓ0
            have : ε ≤ I j - K := hεK
            linarith
          · have hdef : F ≤ Nr * I k := by
              rw [hFK]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            have hal := alg F (I k) ε c Nr θ (by linarith) hdef hε0.le hcpos.le (hDk k hIk)
              (hθk k hIk) hθpos.le (by linarith)
            rw [hKdef, hΓ]; exact hal
        · simp only [hjk, ite_false, zero_add]
          have hb' : ε * c / Nr ≤ ε * b := by
            rw [hb, div_le_iff₀ (by linarith)]
            have : ε * ((1 + θ) * c / Nr) * Nr = ε * (1 + θ) * c := by field_simp
            rw [this]; nlinarith [mul_nonneg (mul_nonneg hε0.le hθpos.le) hcpos.le]
          apply below ε hε0.le hεd k hk hjk
          · have := min_le_left (I k) K; linarith
          · have e : (F - ε * c) / Nr = K - ε * c / Nr := by rw [hKdef]; ring
            rw [e]; have := min_le_right (I k) K; linarith
          · linarith
      linarith

/-- **Proposition 5.16 (CREDIT form, `f` concave).** -/
theorem B7 (N : ℕ) (hN : 2 ≤ N) (A ρ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ)
    (f g : Distortion) (_hfconc : ConcaveOn ℝ (Icc 0 1) f.φ) (I : ℕ → ℝ)
    (hNE : IsSymNE L N A ρ f g I) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ L.n)
    (hm : 0 < m0 L ρ f g j) : I j = I (j-1) :=
  no_overinsurance L N hN A ρ hA hρ f g I hNE j hj1 hjn hm

/-- The no-default optimum with `h = 1` on `{m0 ≤ 0}`. -/
noncomputable def I0max (ρ : ℝ) (f g : Distortion) (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 k, if m0 L ρ f g l ≤ 0 then L.x l - L.x (l-1) else 0

/-- "Hence the equilibrium contract is pointwise at most the no-default optimum." -/
theorem B7_le_I0max (N : ℕ) (hN : 2 ≤ N) (A ρ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ)
    (f g : Distortion) (I : ℕ → ℝ) (hNE : IsSymNE L N A ρ f g I) :
    ∀ k ≤ L.n, I k ≤ I0max L ρ f g k := by
  intro k hk
  induction k with
  | zero => simp [I0max, hNE.1.1]
  | succ k ih =>
    have ih' := ih (by omega)
    have hsplit : I0max L ρ f g (k+1) = I0max L ρ f g k +
        (if m0 L ρ f g (k+1) ≤ 0 then L.x (k+1) - L.x k else 0) := by
      unfold I0max
      rw [Finset.sum_Icc_succ_top (by omega)]
      simp
    rw [hsplit]
    have hinc := hNE.1.2 k (by omega)
    by_cases hm : m0 L ρ f g (k+1) ≤ 0
    · rw [if_pos hm]; linarith [hinc.2]
    · rw [if_neg hm]
      push Not at hm
      have := no_overinsurance L N hN A ρ hA hρ f g I hNE (k+1) (by omega) hk hm
      simp only [Nat.add_sub_cancel] at this
      linarith

end LPDEA.E516

#print axioms LPDEA.E516.rho_formula
#print axioms LPDEA.E516.rho_mono
#print axioms LPDEA.E516.no_overinsurance
#print axioms LPDEA.E516.B7
#print axioms LPDEA.E516.B7_le_I0max
