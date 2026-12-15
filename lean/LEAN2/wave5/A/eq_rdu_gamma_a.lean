/-
eq:rdu:gamma, part (a) (Claude, wave 4, 11 Dec 2026).

Document (APPROACH/claims/eq.tex, Theorem eq:rdu:gamma): "Let P be atomless, w continuous nondecreasing
with beta(w) > 0, w = wbar on [0, beta(w)] and (W3_gamma). Write gamma = gamma(w). (a) If b_1 <= gamma,
a jackpot allocation with P(A_i) = b_i and Q = P is an equilibrium." Setting of the subsection: X = 1,
distortion agents rho_w, choice set {0 <= Y <= 1}, endowments xi in A_n(1), b_i = E xi_i, b_1 = max b_i.

Lean (FULL-stronger for part (a)):
* `mean_bound`: for a weighting function w with concave envelope wb (EqBase.IsConcEnv: concave on
  [0,1], above w, below every concave majorant) and 0 < b < 1, every measurable 0 <= Z <= 1 with
  E Z <= b has rho_w(Z) <= wb(b) (the document's mean bound rho_w(Y) <= wbar(E Y), in the form used;
  proved with a supporting line of wb at b, no continuity of wb needed).
* `part_a`: P atomless (EqAtomless.Atomless), w : IsWeight, wb its concave envelope, gamma with
  w = wb on [0, gamma] (so any gamma <= gamma(w) works), endowments xi an allocation of 1 (pointwise,
  measurable) with E xi_i <= gamma for all i. Then there is a measurable partition (A_i) with
  P(A_i) = E xi_i such that Y_i = 1_{A_i} is an equilibrium at the price Q = P
  (EqRduCor.IsEquilibriumAtReference with x = 1: allocation of 1, budgets E Y_i <= E xi_i, and Y_i
  maximises rho_w over measurable 0 <= Z <= 1 with E Z <= E xi_i).
Differences: stronger -- continuity of w, beta > 0, w = wbar on [0, beta] and (W3_gamma) are not used
(they are needed only for (b), (c)); the agents may be labelled in any order.
Parts (b) and (c) are not checked here; the arbitrary-price clause of (b) is refuted in
eq_rdu_gamma.lean when endowments clear only a.s.
-/
import EqBase
import EqAtomless
import eq_rdu_cor

open MeasureTheory Set Filter EqBase

namespace EqRduGammaA

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {w wb : ℝ → ℝ}

/-- three-slope inequality for a concave function: `slope(b,t) ≤ slope(x,b)` for `x < b < t` -/
lemma slope_le {x b t : ℝ} (hc : ConcaveOn ℝ (Icc 0 1) wb) (hx : 0 ≤ x) (hxb : x < b)
    (hbt : b < t) (ht : t ≤ 1) :
    (wb t - wb b) / (t - b) ≤ (wb b - wb x) / (b - x) := by
  have h := concave_chord hc hx (hxb.trans hbt) ht hxb.le hbt.le
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- envelope facts: `wb ≤ 1` on `[0,1]` and `wb 1 ≥ 1` -/
lemma env_le_one (hw : IsWeight w) (henv : IsConcEnv w wb) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    wb s ≤ 1 := by
  have h1 : ConcaveOn ℝ (Icc 0 1) (fun _ : ℝ => (1:ℝ)) := by
    simpa using concaveOn_affine (Icc 0 1) (convex_Icc 0 1) 1 0
  exact henv.2.2 _ h1 (fun s hs => hw.one ▸ hw.mono hs (by simp) hs.2) s hs

/-- mean bound: `ρ_w(Z) ≤ wb(b)` when `E Z ≤ b`, `0 < b < 1` -/
theorem mean_bound (hw : IsWeight w) (henv : IsConcEnv w wb) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {Z : Ω → ℝ} (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1)
    (hEZ : ∫ ω, Z ω ∂μ ≤ b) : rho μ w Z ≤ wb b := by
  have hc := henv.1
  let S : Set ℝ := (fun x => (wb b - wb x) / (b - x)) '' Ico 0 b
  have hSne : S.Nonempty := ⟨_, 0, ⟨le_rfl, hb0⟩, rfl⟩
  have hlow : ∀ r ∈ S, (wb 1 - wb b) / (1 - b) ≤ r := by
    rintro r ⟨x, hx, rfl⟩
    exact slope_le hc hx.1 hx.2 hb1 le_rfl
  have hSbdd : BddBelow S := ⟨_, hlow⟩
  set k := sInf S
  have hk0 : 0 ≤ k := by
    have h1 : 1 ≤ wb 1 := by have := henv.2.1 1 (by simp); rwa [hw.one] at this
    have h2 : wb b ≤ 1 := env_le_one hw henv ⟨hb0.le, hb1.le⟩
    exact (div_nonneg (by linarith) (by linarith)).trans (le_csInf hSne hlow)
  -- supporting line `ℓ(t) = wb b + k (t - b)` above `wb`, hence above `w`
  have hline : ∀ s ∈ Icc (0:ℝ) 1, w s ≤ (wb b - k * b) + k * s := by
    intro s hs
    have hws := henv.2.1 s hs
    rcases lt_trichotomy s b with hsb | hsb | hsb
    · have hk : k ≤ (wb b - wb s) / (b - s) := csInf_le hSbdd ⟨s, ⟨hs.1, hsb⟩, rfl⟩
      rw [le_div_iff₀ (by linarith)] at hk
      nlinarith
    · subst hsb; linarith
    · have hk : (wb s - wb b) / (s - b) ≤ k :=
        le_csInf hSne (by rintro r ⟨x, hx, rfl⟩; exact slope_le hc hx.1 hx.2 hsb hs.2)
      rw [div_le_iff₀ (by linarith)] at hk
      nlinarith
  have hrho := rho_le_affine (μ := μ) hw hline hZm hZ0 hZ1
  nlinarith

/-- part (a): a jackpot allocation with `P(A_i) = E xi_i` is an equilibrium at the price `P` when
every endowment mean is at most `γ` (contact of `w` with its envelope on `[0,γ]`) -/
theorem part_a {n : ℕ} (ha : EqAtomless.Atomless μ) (hw : IsWeight w) (henv : IsConcEnv w wb)
    {γ : ℝ} (hγ : ∀ s ∈ Icc 0 γ, w s = wb s)
    {xi : Fin (n+1) → Ω → ℝ} (hxi : IsAlloc (fun _ => (1:ℝ)) xi)
    (hb : ∀ i, ∫ ω, xi i ω ∂μ ≤ γ) :
    ∃ A : Fin (n+1) → Set Ω, (∀ i, MeasurableSet (A i)) ∧
      (Pairwise fun i j => Disjoint (A i) (A j)) ∧ (⋃ i, A i) = univ ∧
      (∀ i, μ.real (A i) = ∫ ω, xi i ω ∂μ) ∧
      EqRduCor.IsEquilibriumAtReference μ w 1 xi (fun i => (A i).indicator (fun _ => (1:ℝ))) := by
  classical
  let p (i : Fin (n+1)) := ∫ ω, xi i ω ∂μ
  have hi (i) : Integrable (xi i) μ := integrable_of_bounded (hxi.1 i) (hxi.2.1 i)
    (EqRduCor.alloc_bound hxi i)
  have hp (i) : 0 ≤ p i := integral_nonneg (hxi.2.1 i)
  have hps : ∑ i, p i = 1 := by
    unfold p
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    simp [hxi.2.2]
  obtain ⟨A, hm, hd, hu, hA⟩ :=
    EqAtomless.partition μ ha MeasurableSet.univ p hp (by simpa using hps)
  let Y (i : Fin (n+1)) := (A i).indicator (fun _ => (1:ℝ))
  have hcost (i) : (∫ ω, Y i ω ∂μ) = p i := by
    rw [show Y i = _ from rfl, integral_indicator_const _ (hm i), hA]
    simp
  refine ⟨A, hm, hd, hu, hA, ⟨fun i => measurable_const.indicator (hm i),
    fun i => indicator_nonneg (fun _ _ => zero_le_one), ?_⟩, fun i => ⟨(hcost i).le, ?_⟩⟩
  · intro ω
    have hh : ω ∈ ⋃ i, A i := by rw [hu]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    rw [Fintype.sum_eq_single i]
    · simp [hi]
    · intro j hij
      have hnj : ω ∉ A j := fun hj => disjoint_left.mp (hd hij) hj hi
      simp [hnj]
  · intro Z hZm hZn hZx hbZ
    have hval : rho μ w (Y i) = w (p i) := by
      rw [show Y i = _ from rfl, rho_ind hw (A i) zero_le_one, hA, one_mul]
    rw [hval]
    have hp1 : p i ≤ 1 := by
      rw [← hps]; exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    rcases (hp i).lt_or_eq with hpos | hzero
    · rcases hp1.lt_or_eq with hlt1 | heq1
      · rw [hγ (p i) ⟨hp i, hb i⟩]
        exact mean_bound hw henv hpos hlt1 hZm hZn hZx hbZ
      · -- budget 1: the bound `ρ_w ≤ 1 = w 1`
        rw [heq1, hw.one]
        have := rho_le_affine (μ := μ) (a := 1) (b := 0) hw
          (fun s hs => by simpa using hw.one ▸ hw.mono hs (by simp) hs.2) hZm hZn hZx
        simpa using this
    · -- budget 0: `Z = 0` a.s.
      have hZi : Integrable Z μ := integrable_of_bounded hZm hZn hZx
      have hint0 : ∫ ω, Z ω ∂μ = 0 :=
        le_antisymm (by rw [hzero]; exact hbZ) (integral_nonneg hZn)
      have hae : Z =ᵐ[μ] fun _ => (0:ℝ) :=
        (integral_eq_zero_iff_of_nonneg (fun ω => hZn ω) hZi).1 hint0
      rw [rho_congr_ae hae, rho_const hw le_rfl, ← hzero, hw.zero]

#print axioms mean_bound
#print axioms part_a

end EqRduGammaA
