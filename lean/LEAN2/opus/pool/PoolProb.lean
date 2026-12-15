/-
# rm:pool:thm — the probabilistic model and the implications that are proved

Faithful model of the setting of subsection `rm:pool` (`ROOT/APPROACH/claims/rm.tex`):

* an atomless probability space `(Ω, μ)` with `s` scenarios `S 0, …, S (s-1)` (disjoint
  measurable events of positive probability with union `Ω`), `P_j = μ[· | S j]` (`Scen`);
* `surv X z = (P_j (X > z))_j`, and the S-distortion risk measure
  `rho g X = ∫_{[0,1)} g (surv X z) dz` (`rho`);
* admissible sequences: values in `[0,1]`, and for every scenario `j` a finite-valued random
  variable `Z_j` such that, under `P_j` conditioned on `{Z_j = c}`, the `L_n` are independent and
  identically distributed (`Admissible`).  (The document allows an arbitrary `Z_j`; here `Z_j`
  takes finitely many values, which is the only kind of `Z_j` used in its proofs,
  Lemma rmP:pool:real(b).  This makes the hypothesis "admissible" *stronger*, i.e. the class of
  admissible sequences slightly smaller; the theorem below is therefore about a possibly smaller
  class of sequences than in the document.)
* pooled loss `pool L ℓ = (L 0 + … + L (ℓ-1))/ℓ`, tranche `T K`, the properties
  [S-PE] (`SPE`), [S-PM] (`SPM`), (iii) (`P3`), (iv) (`P4`) and (C*) (`RMPoolReal.CStar`).

Proved here: (i) ⇒ (ii) ⇒ (iii) ⇒ (iv) for every `g`, on every such space (`spe_to_spm`,
`spm_to_p3`, `p3_to_p4`).  Necessity (iv) ⇒ (v) is proved *under the hypothesis `Rich`*, which
packages the document's Lemma rmP:pool:real(b) (existence of admissible sequences with
prescribed conditionally-iid finite structure) together with the survival-function computation in
the proof of Lemma rmP:pool:identity; see `Rich` and `necessity_cstar`.
Sufficiency (v) ⇒ (i) is NOT proved.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import PoolCore

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RMPoolProb

variable {Ω : Type*} [MeasurableSpace Ω] {s : ℕ}

/-- Atomless probability space with `s` scenarios. -/
structure Scen (μ : Measure Ω) (S : Fin s → Set Ω) : Prop where
  prob : IsProbabilityMeasure μ
  noAtoms : NoAtoms μ
  meas : ∀ j, MeasurableSet (S j)
  disj : Pairwise (fun a b => Disjoint (S a) (S b))
  cover : ⋃ j, S j = univ
  pos : ∀ j, μ (S j) ≠ 0

variable (μ : Measure Ω) (S : Fin s → Set Ω)

/-- The survival vector `(P_1(X>z), …, P_s(X>z))`. -/
def surv (X : Ω → ℝ) (z : ℝ) : Fin s → ℝ :=
  fun j => (ProbabilityTheory.cond μ (S j)).real {ω | z < X ω}

/-- The S-distortion risk measure `∫_0^1 g(P_1(X>z),…,P_s(X>z)) dz`. -/
def rho (g : (Fin s → ℝ) → ℝ) (X : Ω → ℝ) : ℝ :=
  ∫ z in Ico (0:ℝ) 1, g (surv μ S X z)

/-- Random variables with values in `[0,1]`. -/
def L01 (X : Ω → ℝ) : Prop := Measurable X ∧ ∀ ω, X ω ∈ Icc (0:ℝ) 1

/-- Admissible sequences (conditionally i.i.d. under every scenario law; see header). -/
def Admissible (L : ℕ → Ω → ℝ) : Prop :=
  (∀ n, L01 (L n)) ∧ ∀ j : Fin s, ∃ (m : ℕ) (Z : Ω → Fin m), Measurable Z ∧
    ∀ c : Fin m, ProbabilityTheory.cond μ (S j) (Z ⁻¹' {c}) ≠ 0 →
      iIndepFun L (ProbabilityTheory.cond (ProbabilityTheory.cond μ (S j)) (Z ⁻¹' {c})) ∧
      ∀ n, IdentDistrib (L n) (L 0)
        (ProbabilityTheory.cond (ProbabilityTheory.cond μ (S j)) (Z ⁻¹' {c}))
        (ProbabilityTheory.cond (ProbabilityTheory.cond μ (S j)) (Z ⁻¹' {c}))

/-- The pooled loss `L^{(ℓ)} = (L_1+…+L_ℓ)/ℓ` (our `L 0` is the document's `L_1`). -/
def pool (L : ℕ → Ω → ℝ) (ℓ : ℕ) : Ω → ℝ :=
  fun ω => (∑ i ∈ Finset.range ℓ, L i ω) / ℓ

/-- The normalised senior tranche `T_K(x) = (x-K)_+/(1-K)`. -/
def T (K x : ℝ) : ℝ := max (x - K) 0 / (1 - K)

/-- S-distortion function: increasing on the cube, `g 0 = 0`, `g 1 = 1`. -/
def SDist (g : (Fin s → ℝ) → ℝ) : Prop :=
  RMPoolReal.CMono g ∧ g 0 = 0 ∧ g (fun _ => 1) = 1

/-- [S-PE]. -/
def SPE (g : (Fin s → ℝ) → ℝ) : Prop :=
  ∀ L, Admissible μ S L → ∀ ℓ ℓ' : ℕ, 1 ≤ ℓ → ℓ ≤ ℓ' → ∀ K : ℝ, 0 ≤ K → K < 1 →
    rho μ S g (fun ω => T K (pool L ℓ' ω)) ≤ rho μ S g (fun ω => T K (pool L ℓ ω))

/-- [S-PM]. -/
def SPM (g : (Fin s → ℝ) → ℝ) : Prop :=
  ∀ L, Admissible μ S L → ∀ ℓ ℓ' : ℕ, 1 ≤ ℓ → ℓ ≤ ℓ' →
    rho μ S g (pool L ℓ') ≤ rho μ S g (pool L ℓ)

/-- (iii): `ρ(L_1) ≥ ρ(L^{(n)})`. -/
def P3 (g : (Fin s → ℝ) → ℝ) : Prop :=
  ∀ L, Admissible μ S L → ∀ n : ℕ, 1 ≤ n → rho μ S g (pool L n) ≤ rho μ S g (L 0)

/-- (iv): `ρ(L^{(1)}) ≥ ρ(L^{(2)})`. -/
def P4 (g : (Fin s → ℝ) → ℝ) : Prop :=
  ∀ L, Admissible μ S L → rho μ S g (pool L 2) ≤ rho μ S g (pool L 1)

lemma pool_one (L : ℕ → Ω → ℝ) : pool L 1 = L 0 := by
  funext ω; simp [pool]

lemma pool_nonneg {L : ℕ → Ω → ℝ} (hL : ∀ n, L01 (L n)) (ℓ : ℕ) (ω : Ω) :
    0 ≤ pool L ℓ ω := by
  unfold pool
  apply div_nonneg
  · exact Finset.sum_nonneg (fun i _ => (hL i).2 ω |>.1)
  · exact Nat.cast_nonneg ℓ

theorem spe_to_spm (g : (Fin s → ℝ) → ℝ) : SPE μ S g → SPM μ S g := by
  intro h L hL ℓ ℓ' h1 h2
  have := h L hL ℓ ℓ' h1 h2 0 le_rfl zero_lt_one
  have e : ∀ m : ℕ, (fun ω => T 0 (pool L m ω)) = pool L m := by
    intro m; funext ω
    have := pool_nonneg hL.1 m ω
    simp [T, max_eq_left this]
  rwa [e ℓ', e ℓ] at this

theorem spm_to_p3 (g : (Fin s → ℝ) → ℝ) : SPM μ S g → P3 μ S g := by
  intro h L hL n hn
  have := h L hL 1 n le_rfl hn
  rwa [pool_one] at this

theorem p3_to_p4 (g : (Fin s → ℝ) → ℝ) : P3 μ S g → P4 μ S g := by
  intro h L hL
  have := h L hL 2 (by norm_num)
  rw [pool_one]; exact this

/-! ### Integration of a four-step function -/

lemma piece {f : ℝ → ℝ} {p q c : ℝ} (hpq : p ≤ q) (h : ∀ z ∈ Ico p q, f z = c) :
    IntegrableOn f (Ico p q) ∧ ∫ z in Ico p q, f z = (q - p) * c := by
  have hI : IntegrableOn f (Ico p q) := by
    have : IntegrableOn (fun _ : ℝ => c) (Ico p q) := integrableOn_const (by simp)
    exact this.congr_fun (fun z hz => (h z hz).symm) measurableSet_Ico
  refine ⟨hI, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ico (fun z hz => h z hz)]
  simp [hpq]

lemma union_step {f : ℝ → ℝ} {p q r : ℝ} (hpq : p ≤ q) (hqr : q ≤ r)
    (h1 : IntegrableOn f (Ico p q)) (h2 : IntegrableOn f (Ico q r)) :
    IntegrableOn f (Ico p r) ∧
      ∫ z in Ico p r, f z = (∫ z in Ico p q, f z) + ∫ z in Ico q r, f z := by
  rw [← Set.Ico_union_Ico_eq_Ico hpq hqr]
  exact ⟨integrableOn_union.mpr ⟨h1, h2⟩,
    setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico h1 h2⟩

lemma integral_four (f : ℝ → ℝ) (a b c d : ℝ)
    (h1 : ∀ z ∈ Ico (0:ℝ) (1/4), f z = a) (h2 : ∀ z ∈ Ico (1/4:ℝ) (1/2), f z = b)
    (h3 : ∀ z ∈ Ico (1/2:ℝ) (3/4), f z = c) (h4 : ∀ z ∈ Ico (3/4:ℝ) 1, f z = d) :
    ∫ z in Ico (0:ℝ) 1, f z = (a + b + c + d) / 4 := by
  obtain ⟨i1, v1⟩ := piece (by norm_num) h1
  obtain ⟨i2, v2⟩ := piece (by norm_num) h2
  obtain ⟨i3, v3⟩ := piece (by norm_num) h3
  obtain ⟨i4, v4⟩ := piece (by norm_num) h4
  obtain ⟨i12, v12⟩ := union_step (by norm_num) (by norm_num) i1 i2
  obtain ⟨i123, v123⟩ := union_step (by norm_num) (by norm_num) i12 i3
  obtain ⟨_, v1234⟩ := union_step (by norm_num) (by norm_num) i123 i4
  rw [v1234, v123, v12, v1, v2, v3, v4]
  ring

/-! ### Necessity, under the realisation hypothesis -/

open RMPoolReal in
/-- Realisation hypothesis (the document's Lemma rmP:pool:real(b) plus the survival-function
computation in Lemma rmP:pool:identity): for every test datum `(x,k,i,η,δ)` there is an admissible
sequence whose first loss and pooled loss of size two have the survival vectors tabulated in the
document (four windows of length `1/4`). -/
def Rich : Prop :=
  ∀ (x : Fin s → ℝ), InCube x → ∀ (k i : Fin s) (η δ : ℝ), 0 < η →
    2 * η ≤ min (x k) (1 - x k) → 0 ≤ δ → x i + δ ≤ 1 → (i ≠ k ∨ δ = 0) →
    ∃ L : ℕ → Ω → ℝ, Admissible μ S L ∧
      (∀ z ∈ Ico (0:ℝ) (1/4), surv μ S (L 0) z = x + (2 * η) • e k + δ • e i ∧
          surv μ S (pool L 2) z = x + (2 * η) • e k + δ • e i) ∧
      (∀ z ∈ Ico (1/4:ℝ) (1/2), surv μ S (L 0) z = x + δ • e i ∧
          surv μ S (pool L 2) z = x + η • e k + δ • e i) ∧
      (∀ z ∈ Ico (1/2:ℝ) (3/4), surv μ S (L 0) z = x ∧
          surv μ S (pool L 2) z = x - η • e k) ∧
      (∀ z ∈ Ico (3/4:ℝ) 1, surv μ S (L 0) z = x - (2 * η) • e k ∧
          surv μ S (pool L 2) z = x - (2 * η) • e k)

open RMPoolReal in
/-- Document's Lemma rmP:pool:identity combined with (iv): the second clause of (F) (stated for
`x` in the cube, `i ≠ k` or `δ = 0`). -/
theorem four_window (hR : Rich μ S) (g : (Fin s → ℝ) → ℝ) (h4 : P4 μ S g)
    (x : Fin s → ℝ) (hx : InCube x) (k i : Fin s) (η δ : ℝ) (hη : 0 < η)
    (hb : 2 * η ≤ min (x k) (1 - x k)) (hδ : 0 ≤ δ) (hxi : x i + δ ≤ 1)
    (hik : i ≠ k ∨ δ = 0) :
    g (x + η • e k + δ • e i) + g (x - η • e k) ≤ g (x + δ • e i) + g x := by
  obtain ⟨L, hL, t1, t2, t3, t4⟩ := hR x hx k i η δ hη hb hδ hxi hik
  have h := h4 L hL
  rw [pool_one] at h
  unfold rho at h
  have e2 : ∫ z in Ico (0:ℝ) 1, g (surv μ S (pool L 2) z) =
      (g (x + (2 * η) • e k + δ • e i) + g (x + η • e k + δ • e i) + g (x - η • e k)
        + g (x - (2 * η) • e k)) / 4 :=
    integral_four _ _ _ _ _
      (fun z hz => by rw [(t1 z hz).2]) (fun z hz => by rw [(t2 z hz).2])
      (fun z hz => by rw [(t3 z hz).2]) (fun z hz => by rw [(t4 z hz).2])
  have e1 : ∫ z in Ico (0:ℝ) 1, g (surv μ S (L 0) z) =
      (g (x + (2 * η) • e k + δ • e i) + g (x + δ • e i) + g x
        + g (x - (2 * η) • e k)) / 4 :=
    integral_four _ _ _ _ _
      (fun z hz => by rw [(t1 z hz).1]) (fun z hz => by rw [(t2 z hz).1])
      (fun z hz => by rw [(t3 z hz).1]) (fun z hz => by rw [(t4 z hz).1])
  rw [e1, e2] at h
  linarith

open RMPoolReal in
theorem necessity_condF (hR : Rich μ S) (g : (Fin s → ℝ) → ℝ) (h4 : P4 μ S g) : CondF g := by
  refine ⟨?_, ?_⟩
  · intro x hx k η hη hb
    have h := four_window μ S hR g h4 x hx k k η 0 hη hb le_rfl (by simpa using (hx k).2)
      (Or.inr rfl)
    have h' : g (x + η • e k + (0:ℝ) • e k) + g (x - η • e k) ≤ g (x + (0:ℝ) • e k) + g x := h
    simp only [zero_smul, add_zero] at h'
    linarith
  · intro x hx k i hik η δ hη hb hδ hxi
    exact four_window μ S hR g h4 x hx k i η δ hη hb hδ hxi (Or.inl hik)

open RMPoolReal in
/-- Necessity (iv) ⇒ (v), conditional on `Rich`. -/
theorem necessity_cstar (hR : Rich μ S) (g : (Fin s → ℝ) → ℝ) (hg : SDist g) (h4 : P4 μ S g) :
    CStar g :=
  Ftocstar g hg.1 (necessity_condF μ S hR g h4)

open RMPoolReal in
/-- [S-PE] ⇒ (C*), conditional on `Rich` (the chain (i)⇒(ii)⇒(iii)⇒(iv)⇒(v)). -/
theorem spe_implies_cstar (hR : Rich μ S) (g : (Fin s → ℝ) → ℝ) (hg : SDist g) (h : SPE μ S g) :
    CStar g :=
  necessity_cstar μ S hR g hg (p3_to_p4 μ S g (spm_to_p3 μ S g (spe_to_spm μ S g h)))

#print axioms spe_implies_cstar
#print axioms spe_to_spm
#print axioms spm_to_p3
#print axioms p3_to_p4
#print axioms four_window
#print axioms necessity_cstar

end RMPoolProb
