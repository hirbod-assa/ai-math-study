/-
CREDIT result: Part E, Proposition 5.20 (pE:prop:C1, "who serves which layer")
Statement in words: Let psi_i = g1(s_i)/g2(s_i).  In every outcome, reinsurer 1 is strictly cheaper
  than reinsurer 2 on layer i iff psi_i < (1+theta2)/(1+theta1); the layers served by reinsurer 1 are
  those in a lower set of psi intersected with {i : its price <= f(s_i)}, reinsurer 2's are an upper
  set.  If psi is monotone in s, the market splits into at most two adjacent tranches; if g1 = g2,
  one reinsurer serves each layer alone except at exact ties.  Specialisation is driven by the
  shapes g_j, not by the risk costs r_j.
Lean statement: `LPDEA.E520.cheaper_iff` (the iff), `served1_cond`, `served2_cond` (served sets are
  inside the psi-threshold set intersected with the "price <= f" set), `wins1`, `wins2` (and they
  contain the strict versions of those sets: then the reinsurer takes the whole layer),
  `psi_separation` (any layer served by 1 has psi no larger than any layer served by 2: lower set /
  upper set), `tranches_cheaper` and `tranches_served` (psi monotone in s: the strict-cheapness
  regions are a lower and an upper s-segment; with psi strictly monotone the served layers of 1 and 2
  are separated in s), `same_base` (g1 = g2: a reinsurer with the strictly higher loading serves
  nothing; ties only at theta1 = theta2).
Definitions and fidelity (partE.tex l.168-172, H14-note.tex l.474-482):
  * layers: an arbitrary index type `ι`; per layer the data are the numbers f(s_i), g1(s_i) > 0,
    g2(s_i) > 0, s_i (given as functions `f g1 g2 s : ι → ℝ`); loadings theta_j > -1 (Theta has
    theta_min > -1); price P_ji = (1+theta_j) g_j(s_i).
  * an "outcome" for given loadings = an insurer response that, on each layer, buys from a cheapest
    source among retention (cost f(s_i)) and the two reinsurers (partE.tex l.170 "Insurer
    response"): shares w0,w1,w2 >= 0 summing to 1, and a source with positive share has the minimal
    price on that layer (`IsOutcome`).  Any tie rule is allowed, so "in every outcome" is literal.
  * "served by j" = w_ji > 0.
  * "lower set of psi intersected with {price <= f}": formalised as the two inclusions
    {served by 1} ⊆ {psi <= kappa} ∩ {P1 <= f} and {psi < kappa} ∩ {P1 < f} ⊆ {1 takes the whole layer},
    with kappa = (1+theta2)/(1+theta1); equality holds off exact ties.  This is the referee-fixed
    reading recorded in the status line (served set = threshold set ∩ layers priced below f,
    not contiguous).
  * "market splits into at most two adjacent tranches" is read as the split between the reinsurers
    (where each is strictly cheaper), which is the reading compatible with the referee fix; the ceded
    sets themselves need not be tranches (H14-note.tex l.481 gives the example).
  * "driven by the shapes g_j, not by r_j": interpretive; reflected in the fact that no r_j occurs in
    any hypothesis or conclusion here.
Proof route: H14-note.tex l.480-482 (elementary; no written proof there beyond the statement):
  P1 < P2 <-> (1+theta1) g1 < (1+theta2) g2 <-> psi < kappa, using g2 > 0, 1+theta1 > 0.
Not covered: nothing (the r_j sentence is interpretive, see above).
-/
import Mathlib

namespace LPDEA.E520

variable {ι : Type*}

/-- The data of the loading game on the layers. -/
structure Data (ι : Type*) where
  f : ι → ℝ
  g1 : ι → ℝ
  g2 : ι → ℝ
  s : ι → ℝ
  g1pos : ∀ i, 0 < g1 i
  g2pos : ∀ i, 0 < g2 i

variable (D : Data ι) (θ1 θ2 : ℝ)

def P1 (i : ι) : ℝ := (1 + θ1) * D.g1 i
def P2 (i : ι) : ℝ := (1 + θ2) * D.g2 i
noncomputable def ψ (i : ι) : ℝ := D.g1 i / D.g2 i
noncomputable def κ : ℝ := (1 + θ2) / (1 + θ1)

/-- An outcome: on each layer, shares on cheapest sources only. -/
structure IsOutcome (w0 w1 w2 : ι → ℝ) : Prop where
  nonneg0 : ∀ i, 0 ≤ w0 i
  nonneg1 : ∀ i, 0 ≤ w1 i
  nonneg2 : ∀ i, 0 ≤ w2 i
  sum1 : ∀ i, w0 i + w1 i + w2 i = 1
  cheap0 : ∀ i, 0 < w0 i → D.f i ≤ P1 D θ1 i ∧ D.f i ≤ P2 D θ2 i
  cheap1 : ∀ i, 0 < w1 i → P1 D θ1 i ≤ D.f i ∧ P1 D θ1 i ≤ P2 D θ2 i
  cheap2 : ∀ i, 0 < w2 i → P2 D θ2 i ≤ D.f i ∧ P2 D θ2 i ≤ P1 D θ1 i

variable {θ1 θ2}

/-- Reinsurer 1 strictly cheaper than 2 on layer `i` iff `ψ_i < (1+θ2)/(1+θ1)`. -/
theorem cheaper_iff (h1 : -1 < θ1) (i : ι) :
    P1 D θ1 i < P2 D θ2 i ↔ ψ D i < κ θ1 θ2 := by
  have hg2 := D.g2pos i
  have ht1 : 0 < 1 + θ1 := by linarith
  unfold P1 P2 ψ κ
  rw [div_lt_div_iff₀ hg2 ht1]
  constructor <;> intro h <;> linarith [mul_comm (1 + θ1) (D.g1 i), mul_comm (1 + θ2) (D.g2 i)]

/-- Weak version: `P1 ≤ P2 ↔ ψ ≤ κ`. -/
theorem cheaper_le_iff (h1 : -1 < θ1) (i : ι) :
    P1 D θ1 i ≤ P2 D θ2 i ↔ ψ D i ≤ κ θ1 θ2 := by
  have hg2 := D.g2pos i
  have ht1 : 0 < 1 + θ1 := by linarith
  unfold P1 P2 ψ κ
  rw [div_le_div_iff₀ hg2 ht1]
  constructor <;> intro h <;> linarith [mul_comm (1 + θ1) (D.g1 i), mul_comm (1 + θ2) (D.g2 i)]

variable {w0 w1 w2 : ι → ℝ}

/-- Layers served by reinsurer 1 lie in `{ψ ≤ κ} ∩ {P1 ≤ f}`. -/
theorem served1_cond (h1 : -1 < θ1) (hO : IsOutcome D θ1 θ2 w0 w1 w2) (i : ι) (hi : 0 < w1 i) :
    ψ D i ≤ κ θ1 θ2 ∧ P1 D θ1 i ≤ D.f i :=
  ⟨(cheaper_le_iff D h1 i).mp (hO.cheap1 i hi).2, (hO.cheap1 i hi).1⟩

/-- Layers served by reinsurer 2 lie in `{ψ ≥ κ} ∩ {P2 ≤ f}`. -/
theorem served2_cond (h1 : -1 < θ1) (hO : IsOutcome D θ1 θ2 w0 w1 w2) (i : ι) (hi : 0 < w2 i) :
    κ θ1 θ2 ≤ ψ D i ∧ P2 D θ2 i ≤ D.f i := by
  refine ⟨?_, (hO.cheap2 i hi).1⟩
  by_contra h
  push Not at h
  have := (cheaper_iff D h1 i).mpr h
  linarith [(hO.cheap2 i hi).2]

/-- On `{ψ < κ} ∩ {P1 < f}` reinsurer 1 takes the whole layer. -/
theorem wins1 (h1 : -1 < θ1) (hO : IsOutcome D θ1 θ2 w0 w1 w2) (i : ι)
    (hψ : ψ D i < κ θ1 θ2) (hf : P1 D θ1 i < D.f i) : w1 i = 1 ∧ w0 i = 0 ∧ w2 i = 0 := by
  have hc := (cheaper_iff D h1 i).mpr hψ
  have h0 : w0 i = 0 := by
    rcases (hO.nonneg0 i).lt_or_eq with h | h
    · linarith [(hO.cheap0 i h).1]
    · exact h.symm
  have h2 : w2 i = 0 := by
    rcases (hO.nonneg2 i).lt_or_eq with h | h
    · linarith [(hO.cheap2 i h).2]
    · exact h.symm
  refine ⟨?_, h0, h2⟩
  have := hO.sum1 i; linarith

/-- On `{ψ > κ} ∩ {P2 < f}` reinsurer 2 takes the whole layer. -/
theorem wins2 (h1 : -1 < θ1) (hO : IsOutcome D θ1 θ2 w0 w1 w2) (i : ι)
    (hψ : κ θ1 θ2 < ψ D i) (hf : P2 D θ2 i < D.f i) : w2 i = 1 ∧ w0 i = 0 ∧ w1 i = 0 := by
  have hc : P2 D θ2 i < P1 D θ1 i := by
    by_contra h; push Not at h
    have := (cheaper_le_iff D h1 i).mp h; linarith
  have h0 : w0 i = 0 := by
    rcases (hO.nonneg0 i).lt_or_eq with h | h
    · linarith [(hO.cheap0 i h).2]
    · exact h.symm
  have h1' : w1 i = 0 := by
    rcases (hO.nonneg1 i).lt_or_eq with h | h
    · linarith [(hO.cheap1 i h).2]
    · exact h.symm
  refine ⟨?_, h0, h1'⟩
  have := hO.sum1 i; linarith

/-- Lower set / upper set: every layer served by 1 has `ψ` at most that of every layer served
by 2. -/
theorem psi_separation (h1 : -1 < θ1) (hO : IsOutcome D θ1 θ2 w0 w1 w2) (i k : ι)
    (hi : 0 < w1 i) (hk : 0 < w2 k) : ψ D i ≤ ψ D k :=
  le_trans (served1_cond D h1 hO i hi).1 (served2_cond D h1 hO k hk).1

/-- `ψ` monotone in `s`: the layers where 1 is strictly cheaper form a lower `s`-segment and
those where 2 is strictly cheaper an upper `s`-segment (two adjacent tranches). -/
theorem tranches_cheaper (h1 : -1 < θ1) (hmono : ∀ i k, D.s i ≤ D.s k → ψ D i ≤ ψ D k) :
    (∀ i k, D.s k ≤ D.s i → P1 D θ1 i < P2 D θ2 i → P1 D θ1 k < P2 D θ2 k) ∧
    (∀ i k, D.s i ≤ D.s k → P2 D θ2 i < P1 D θ1 i → P2 D θ2 k < P1 D θ1 k) := by
  constructor
  · intro i k hs hc
    rw [cheaper_iff D h1] at hc ⊢
    exact lt_of_le_of_lt (hmono k i hs) hc
  · intro i k hs hc
    have hc' : κ θ1 θ2 < ψ D i := by
      by_contra h; push Not at h
      have := (cheaper_le_iff D h1 i).mpr h; linarith
    have : κ θ1 θ2 < ψ D k := lt_of_lt_of_le hc' (hmono i k hs)
    by_contra h; push Not at h
    have := (cheaper_le_iff D h1 k).mp h; linarith

/-- The same for nonincreasing `ψ` (segments swapped). -/
theorem tranches_cheaper_anti (h1 : -1 < θ1) (hanti : ∀ i k, D.s i ≤ D.s k → ψ D k ≤ ψ D i) :
    (∀ i k, D.s i ≤ D.s k → P1 D θ1 i < P2 D θ2 i → P1 D θ1 k < P2 D θ2 k) ∧
    (∀ i k, D.s k ≤ D.s i → P2 D θ2 i < P1 D θ1 i → P2 D θ2 k < P1 D θ1 k) := by
  constructor
  · intro i k hs hc
    rw [cheaper_iff D h1] at hc ⊢
    exact lt_of_le_of_lt (hanti i k hs) hc
  · intro i k hs hc
    have hc' : κ θ1 θ2 < ψ D i := by
      by_contra h; push Not at h
      have := (cheaper_le_iff D h1 i).mpr h; linarith
    have : κ θ1 θ2 < ψ D k := lt_of_lt_of_le hc' (hanti k i hs)
    by_contra h; push Not at h
    have := (cheaper_le_iff D h1 k).mp h; linarith

/-- With `ψ` strictly increasing in `s`, served layers of 1 and of 2 are separated in `s`. -/
theorem tranches_served (h1 : -1 < θ1) (hO : IsOutcome D θ1 θ2 w0 w1 w2)
    (hsmono : ∀ i k, D.s i < D.s k → ψ D i < ψ D k) (i k : ι)
    (hi : 0 < w1 i) (hk : 0 < w2 k) : D.s i ≤ D.s k := by
  by_contra h; push Not at h
  have := hsmono k i h
  have := psi_separation D h1 hO i k hi hk
  linarith

/-- `g1 = g2`: the reinsurer with the strictly higher loading serves no layer; so each layer is
served by one reinsurer alone except at an exact tie `θ1 = θ2`. -/
theorem same_base (h1 : -1 < θ1) (h2 : -1 < θ2) (hg : D.g1 = D.g2)
    (hO : IsOutcome D θ1 θ2 w0 w1 w2) :
    (θ1 < θ2 → ∀ i, w2 i = 0) ∧ (θ2 < θ1 → ∀ i, w1 i = 0) ∧
    (θ1 ≠ θ2 → ∀ i, w1 i = 0 ∨ w2 i = 0) := by
  have key1 : θ1 < θ2 → ∀ i, w2 i = 0 := by
    intro hlt i
    rcases (hO.nonneg2 i).lt_or_eq with h | h
    · have := (hO.cheap2 i h).2
      unfold P1 P2 at this
      rw [hg] at this
      have := D.g2pos i
      nlinarith
    · exact h.symm
  have key2 : θ2 < θ1 → ∀ i, w1 i = 0 := by
    intro hlt i
    rcases (hO.nonneg1 i).lt_or_eq with h | h
    · have := (hO.cheap1 i h).2
      unfold P1 P2 at this
      rw [hg] at this
      have := D.g2pos i
      nlinarith
    · exact h.symm
  refine ⟨key1, key2, fun hne i => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr (key1 h i)
  · exact Or.inl (key2 h i)

end LPDEA.E520

#print axioms LPDEA.E520.cheaper_iff
#print axioms LPDEA.E520.served1_cond
#print axioms LPDEA.E520.served2_cond
#print axioms LPDEA.E520.wins1
#print axioms LPDEA.E520.wins2
#print axioms LPDEA.E520.psi_separation
#print axioms LPDEA.E520.tranches_cheaper
#print axioms LPDEA.E520.tranches_cheaper_anti
#print axioms LPDEA.E520.tranches_served
#print axioms LPDEA.E520.same_base
