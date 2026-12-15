import Mathlib

/-!
Shared definitions for the LP-F files (CREDIT Part F, finite state spaces). Not itself a CREDIT result.

Each result file in this folder is self-contained (it compiles alone with `lake env lean`), so these
definitions are COPIED into the result files, not imported; this file is the reference copy and is
checked to compile on its own. Fidelity to CREDIT partF.tex (line numbers of partF.tex):
* `IsCapacity`, `conj`, `IsGame` (l.12): capacity = monotone, v(∅) = 0, v(S) = 1 (values in [0,1] follow);
  conjugate v̄(A) = 1 - v(S \ A); game = any W with W(∅) = 0.
* `Additive` (l.12): μ(A) = Σ_{x∈A} μ{x}; `IsProb` / `Simplex`: probability vectors; `pr P A` = P(A).
* `upper X t` = {X > t}; `choquet W X` = ∫_0^∞ W(X>t) dt + ∫_{-∞}^0 (W(X>t) - W(S)) dt (l.12), as Lebesgue
  integrals over `Set.Ioi 0`, `Set.Iic 0`; `choquet_eq_interval` reduces it to a W(S) + ∫_a^b W(X>t) dt.
* `Comonotonic`, `AntiComonotonic` (l.12); `PseudoConvex` (l.249).
* Matching-probability indices (l.21-23): `Part S` = partitions of S into nonempty cells (`Finpartition`),
  `kk` = number of cells k, `Ss` = Σ_s, `Sc` = Σ_c, `msb` = m_s = Σ_s/k, `mcb` = m_c = Σ_c/k,
  `slope` = s(π) = k(m_c - m_s)/(k-2), `icpt` = c(π) = m_s - s(π)/k; `inv_iff` is (eq:inv).
* `AffineInProb` (l.23): m(A) = c + s P(A) on interior events, s ≥ 0.
* `PT vp vm lam X` = C_{v+}(X^+) - λ C_{v-}(X^-) (l.249), `ACConvex`, `ACSuperadditive` (l.249).
-/

open Finset MeasureTheory

namespace LPF

section Choquet

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- strict upper level set `{X > t}` -/
noncomputable def upper (X : S → ℝ) (t : ℝ) : Finset S := univ.filter (fun s => t < X s)

/-- Choquet integral of a game, CREDIT's integral formula. -/
noncomputable def choquet (W : Finset S → ℝ) (X : S → ℝ) : ℝ :=
  (∫ t in Set.Ioi (0:ℝ), W (upper X t)) + ∫ t in Set.Iic (0:ℝ), (W (upper X t) - W univ)

lemma upper_anti (X : S → ℝ) {t t' : ℝ} (h : t ≤ t') : upper X t' ⊆ upper X t := by
  intro s hs; simp only [upper, mem_filter, mem_univ, true_and] at hs ⊢; linarith

lemma ii_indicator (T : Set ℝ) (hT : MeasurableSet T) (w a b : ℝ) :
    IntervalIntegrable (T.indicator (fun _ => w)) volume a b := by
  constructor <;> exact (integrableOn_const (by simp) (by simp)).indicator hT

lemma ii_upper (W : Finset S → ℝ) (X : S → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t => W (upper X t)) volume a b := by
  have hfun : (fun t => W (upper X t)) =
      ∑ A : Finset S, ({t | upper X t = A} : Set ℝ).indicator (fun _ => W A) := by
    funext t
    simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_ite_eq]; simp
  rw [hfun]
  refine IntervalIntegrable.sum _ (fun A _ => ii_indicator _ ?_ _ _ _)
  apply Set.OrdConnected.measurableSet
  refine ⟨fun x hx y hy t ht => ?_⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  apply le_antisymm
  · rw [← hx]; exact upper_anti X ht.1
  · rw [← hy]; exact upper_anti X ht.2

lemma integral_const_of_Ioo {f : ℝ → ℝ} {a b w : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Ioo a b, f t = w) : ∫ t in a..b, f t = (b - a) * w := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hf, setIntegral_const]
  simp [Real.volume_real_Ioo_of_le hab]

/-- The Choquet integral as `a W(S) + ∫_a^b W(X>t) dt` for any `a < min X`, `b ≥ max X` -/
theorem choquet_eq_interval (W : Finset S → ℝ) (hW : W ∅ = 0) (X : S → ℝ) (a b : ℝ)
    (ha : ∀ s, a < X s) (hb : ∀ s, X s ≤ b) :
    choquet W X = a * W univ + ∫ t in a..b, W (upper X t) := by
  have hlow : ∀ t, t ≤ a → upper X t = univ := by
    intro t ht; ext s; simp only [upper, mem_filter, mem_univ, true_and, iff_true]; linarith [ha s]
  have hhigh : ∀ t, b ≤ t → upper X t = ∅ := by
    intro t ht; ext s; simp only [upper, mem_filter, mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt]; linarith [hb s]
  set a' := min a 0 with ha'
  set b' := max b 0 with hb'
  have ha'a : a' ≤ a := min_le_left _ _
  have hbb' : b ≤ b' := le_max_left _ _
  have ha'0 : a' ≤ 0 := min_le_right _ _
  have h0b' : 0 ≤ b' := le_max_right _ _
  have I1 : (∫ t in Set.Ioi (0:ℝ), W (upper X t)) = ∫ t in (0:ℝ)..b', W (upper X t) := by
    rw [intervalIntegral.integral_of_le h0b']
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at hx
    rw [hhigh x (by linarith [hx.2 hx.1])]; exact hW
  have I2 : (∫ t in Set.Iic (0:ℝ), (W (upper X t) - W univ))
      = ∫ t in a'..0, (W (upper X t) - W univ) := by
    rw [intervalIntegral.integral_of_le ha'0]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic Set.Ioc_subset_Iic_self
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_and, not_le] at hx
    have : x ≤ a' := by
      by_contra h; push Not at h; exact absurd (hx.2 h) (not_lt.mpr hx.1)
    rw [hlow x (by linarith)]; ring
  have I3 : ∫ t in a'..0, (W (upper X t) - W univ)
      = (∫ t in a'..0, W (upper X t)) - (0 - a') * W univ := by
    rw [intervalIntegral.integral_sub (ii_upper W X _ _) intervalIntegrable_const]
    simp
  have I4 : ∫ t in a'..a, W (upper X t) = (a - a') * W univ := by
    apply integral_const_of_Ioo ha'a
    intro t ht; rw [hlow t ht.2.le]
  have I5 : ∫ t in b..b', W (upper X t) = (b' - b) * 0 := by
    apply integral_const_of_Ioo hbb'
    intro t ht; rw [hhigh t ht.1.le]; exact hW
  have hii := ii_upper W X
  unfold choquet
  rw [I1, I2, I3]
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hii a' 0) (hii 0 b')
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hii a' a) (hii a b')
  have e3 := intervalIntegral.integral_add_adjacent_intervals (hii a b) (hii b b')
  linarith

end Choquet

section Defs

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- capacity (CREDIT l.12) -/
structure IsCapacity (v : Finset S → ℝ) : Prop where
  empty : v ∅ = 0
  univ : v univ = 1
  mono : ∀ A B, A ⊆ B → v A ≤ v B

lemma IsCapacity.nonneg {v : Finset S → ℝ} (hv : IsCapacity v) (A : Finset S) : 0 ≤ v A :=
  hv.empty ▸ hv.mono ∅ A (empty_subset A)

lemma IsCapacity.le_one {v : Finset S → ℝ} (hv : IsCapacity v) (A : Finset S) : v A ≤ 1 :=
  hv.univ ▸ hv.mono A Finset.univ (subset_univ A)

/-- game (CREDIT l.12) -/
def IsGame (W : Finset S → ℝ) : Prop := W ∅ = 0

/-- conjugate `v̄(A) = 1 - v(S \ A)` -/
def conj (v : Finset S → ℝ) (A : Finset S) : ℝ := 1 - v (univ \ A)

/-- additive set function (CREDIT l.12) -/
def Additive (μ : Finset S → ℝ) : Prop := ∀ A : Finset S, μ A = ∑ x ∈ A, μ {x}

def IsProb (P : S → ℝ) : Prop := (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

def Simplex (S : Type*) [Fintype S] : Set (S → ℝ) := {p | (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1}

def pr (P : S → ℝ) (A : Finset S) : ℝ := ∑ x ∈ A, P x

/-- comonotonic vectors (CREDIT l.12) -/
def Comonotonic (X Y : S → ℝ) : Prop := ∀ s t, 0 ≤ (X s - X t) * (Y s - Y t)

/-- anticomonotonic: `X` and `-Y` comonotonic (CREDIT l.12) -/
def AntiComonotonic (X Y : S → ℝ) : Prop := Comonotonic X (fun s => -Y s)

/-- pseudo-convex game (CREDIT l.249) -/
def PseudoConvex (W : Finset S → ℝ) : Prop :=
  ∀ A B : Finset S, Disjoint A B → W A ≤ W (A ∪ B) - W B ∧ W (A ∪ B) - W B ≤ W univ - W (univ \ A)

/-- partitions of `S` into nonempty cells -/
abbrev Part (S : Type*) [Fintype S] [DecidableEq S] := Finpartition (univ : Finset S)

/-- number of cells -/
def kk (π : Part S) : ℕ := π.parts.card
/-- Σ_s(π) -/
def Ss (m : Finset S → ℝ) (π : Part S) : ℝ := ∑ E ∈ π.parts, m E
/-- Σ_c(π) -/
def Sc (m : Finset S → ℝ) (π : Part S) : ℝ := ∑ E ∈ π.parts, m (univ \ E)
noncomputable def msb (m : Finset S → ℝ) (π : Part S) : ℝ := Ss m π / kk π
noncomputable def mcb (m : Finset S → ℝ) (π : Part S) : ℝ := Sc m π / kk π
/-- slope index `s(π) = k(m_c - m_s)/(k-2)` -/
noncomputable def slope (m : Finset S → ℝ) (π : Part S) : ℝ :=
  (kk π : ℝ) * (mcb m π - msb m π) / ((kk π : ℝ) - 2)
/-- intercept index `c(π) = m_s - s(π)/k` -/
noncomputable def icpt (m : Finset S → ℝ) (π : Part S) : ℝ := msb m π - slope m π / kk π

/-- (eq:inv) of CREDIT l.23 -/
theorem inv_iff (m : Finset S → ℝ) (π : Part S) (hk : 3 ≤ kk π) (c s : ℝ) :
    (icpt m π = c ∧ slope m π = s) ↔
      (Ss m π = kk π * c + s ∧ Sc m π = kk π * c + (kk π - 1) * s) := by
  have hk' : (3:ℝ) ≤ kk π := by exact_mod_cast hk
  have h0 : (kk π : ℝ) ≠ 0 := by linarith
  have h2 : (kk π : ℝ) - 2 ≠ 0 := by linarith
  unfold icpt slope msb mcb
  constructor
  · rintro ⟨h1, h3⟩
    have e3 : Sc m π - Ss m π = (kk π - 2) * s := by
      rw [← h3]; field_simp
    have e1 : Ss m π = kk π * c + s := by
      rw [← h1, ← h3]; field_simp; ring
    exact ⟨e1, by linarith⟩
  · rintro ⟨h1, h3⟩
    have e : (kk π : ℝ) * (Sc m π / kk π - Ss m π / kk π) / (kk π - 2) = s := by
      rw [h1, h3]; field_simp; ring
    refine ⟨?_, e⟩
    rw [e, h1]; field_simp; ring

/-- affine in a probability (CREDIT l.23) -/
def AffineInProb (m : Finset S → ℝ) : Prop :=
  ∃ c s : ℝ, ∃ P : S → ℝ, 0 ≤ s ∧ IsProb P ∧ ∀ A : Finset S, A.Nonempty → A ≠ univ → m A = c + s * pr P A

/-- prospect theory under uncertainty with linear utility (CREDIT l.249) -/
noncomputable def PT (vp vm : Finset S → ℝ) (lam : ℝ) (X : S → ℝ) : ℝ :=
  choquet vp (fun s => max (X s) 0) - lam * choquet vm (fun s => max (-X s) 0)

/-- AC convexity (CREDIT l.249) -/
def ACConvex (V : (S → ℝ) → ℝ) : Prop :=
  ∀ X Y : S → ℝ, AntiComonotonic X Y → V X = V Y → ∀ α : ℝ, 0 < α → α < 1 →
    V X ≤ V (fun s => α * X s + (1 - α) * Y s)

/-- AC superadditivity (CREDIT l.249) -/
def ACSuperadditive (V : (S → ℝ) → ℝ) : Prop :=
  ∀ X Y : S → ℝ, AntiComonotonic X Y → V X + V Y ≤ V (X + Y)

end Defs

end LPF

#print axioms LPF.choquet_eq_interval
#print axioms LPF.inv_iff
