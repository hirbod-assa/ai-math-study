/-
eq:ups:dom. The current text gives a dominant-weight jackpot criterion and
restricts its non-voidness equivalence to strictly positive weights.
Here w(s) = max(0,2s-1), the envelope is the identity with right slope 1
at the contact cutoff 0, and lowerSlope is the infimum of secant slopes.
The checked weights (1,0) illustrate the current statement's explicit
boundary case. The optimality implication and the positive-weight
equivalence are outside this check.
Update (Claude, wave 4, 11 Dec): the last sentence above is outdated.
`positive_weights_iff` proves the positive-weight equivalence for n >= 2
(weights and m, k in [0,inf]), with k != 0 (from gamma < 1: k = 0 would
force w(gamma) = 1, hence w = envelope = 1 on [gamma,1] and gamma = 1;
argued by hand, not in Lean) and m finite as hypotheses. `cap_transfer`
is the finite step h_c(lambda) <= h(lambda); `dom_conditional` combines it
with the centre bound (eq:ups:centre), taken as hypothesis `hcentre`,
to give V(lambda) <= h(lambda). Attainment by a jackpot is not formalised.
-/
import Mathlib

open Set
open scoped ENNReal
namespace EqUpsDom

def w (s : ℝ) : ℝ := max 0 (2*s - 1)

def unitInterval : Set ℝ := Icc 0 1

noncomputable def lowerSlope : ℝ := sInf {r | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
  r = (w b - w a) / (b - a)}

theorem nonvoid_counterexample :
    Continuous w ∧ Monotone w ∧ w 0 = 0 ∧ w 1 = 1 ∧
    (∀ s ∈ unitInterval, w s ≤ s) ∧
    (∀ f : ℝ → ℝ, ConcaveOn ℝ unitInterval f →
      (∀ s ∈ unitInterval, w s ≤ f s) → ∀ s ∈ unitInterval, s ≤ f s) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, w s < s) ∧
    HasDerivWithinAt (fun s : ℝ => s) 1 (Ici 0) 0 ∧
    lowerSlope = 0 ∧ ∃ c j : ℝ, 0 < c ∧ 0 ≤ j ∧ c * lowerSlope ≥ 1 * j := by
  have hw : Monotone w := fun a b hab => max_le_max le_rfl (by linarith)
  have h0 : w 0 = 0 := by norm_num [w]
  have h1 : w 1 = 1 := by norm_num [w]
  have hlower : lowerSlope = 0 := by
    have hm : (0 : ℝ) ∈ {r | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        r = (w b - w a) / (b - a)} := by
      exact ⟨0, 1/2, by norm_num, by norm_num, by norm_num, by norm_num [w]⟩
    have hl : ∀ r ∈ {r | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        r = (w b - w a) / (b - a)}, 0 ≤ r := by
      rintro r ⟨a,b,_,hab,_,rfl⟩
      exact div_nonneg (sub_nonneg.mpr (hw hab.le)) (sub_nonneg.mpr hab.le)
    exact le_antisymm (csInf_le ⟨0,hl⟩ hm) (le_csInf ⟨0,hm⟩ hl)
  refine ⟨by unfold w; fun_prop, hw, h0, h1, ?_, ?_, ?_,
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt, hlower, ?_⟩
  · intro s hs
    exact max_le hs.1 (by linarith [hs.2])
  · intro f hf hm s hs
    have hh := hf.2 (show 0 ∈ unitInterval by norm_num [unitInterval])
      (show 1 ∈ unitInterval by norm_num [unitInterval])
      (show 0 ≤ 1 - s by linarith [hs.2]) hs.1
      (show 1 - s + s = 1 by ring)
    have hfa := hm 0 (by norm_num [unitInterval])
    have hfb := hm 1 (by norm_num [unitInterval])
    rw [h0] at hfa
    rw [h1] at hfb
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hh
    calc
      s ≤ (1 - s) * f 0 + s * f 1 := by
        have hleft := mul_nonneg (sub_nonneg.mpr hs.2) hfa
        have hright := mul_nonneg hs.1 (sub_nonneg.mpr hfb)
        nlinarith
      _ ≤ f s := hh
  · intro s hs
    exact max_lt hs.1 (by linarith [hs.2])
  · exact ⟨1,0,by norm_num,le_rfl,by simp [hlower]⟩

#print axioms nonvoid_counterexample
/-- Capping each non-centre coordinate at the contact cutoff preserves
simplex mass and improves the centre score under the secant bounds. -/
theorem cap_transfer {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (w env : ℝ → ℝ) (l p : ι → ℝ) (g m k : ℝ)
    (hg : 0 ≤ g) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hl : ∀ i, 0 ≤ l i)
    (hcontact : ∀ s ∈ Icc 0 g, env s = w s)
    (hsec : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1-g → m*(b-a) ≤ w b - w a)
    (henv : ∀ s ∈ Icc g 1, env s - env g ≤ k*(s-g))
    (hweight : ∀ i, i ≠ c → l i*k ≤ l c*m) :
    ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      (∑ i, l i * (if i = c then w (p i) else env (p i))) ≤ ∑ i, l i * w (q i) := by
  let d (i : ι) := if i = c then 0 else max (p i-g) 0
  let D := ∑ i, d i
  let q (i : ι) := p i - d i + if i = c then D else 0
  have hd (i : ι) : 0 ≤ d i := by
    by_cases h : i = c <;> simp [d, h]
  have hdn (i : ι) : d i ≤ p i := by
    by_cases h : i = c
    · simpa [d, h] using hp i
    · dsimp only [d]
      rw [ite_eq_right h]
      exact max_le (by linarith) (hp i)
  have hq (i : ι) : 0 ≤ q i := by
    apply add_nonneg (sub_nonneg.mpr (hdn i))
    split
    · exact Finset.sum_nonneg fun j _ => hd j
    · exact le_rfl
  have hqc : q c = p c + D := by simp [q,d]
  have hqi (i : ι) (hi : i ≠ c) : q i = min (p i) g := by
    by_cases h : p i ≤ g
    · simp [q, d, hi, max_eq_right (sub_nonpos.mpr h), min_eq_left h]
    · simp [q,d,hi,max_eq_left (sub_nonneg.mpr (le_of_not_ge h)),min_eq_right (le_of_not_ge h)]
  have hsum : ∑ i, q i = 1 := by
    simp [q, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, D]
  have henv' (i : ι) (hi : i ≠ c) :
      l i * (env (p i) - w (q i)) ≤ l c * m * d i := by
    by_cases h : p i ≤ g
    · rw [hqi i hi, min_eq_left h, hcontact _ ⟨hp i,h⟩]
      simp [d, hi, max_eq_right (sub_nonpos.mpr h)]
    · have hp1 : p i ≤ 1 := by
        rw [← hs]
        exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ _)
      have hgi := (le_of_not_ge h : g ≤ p i)
      rw [hqi i hi, min_eq_right hgi, ← hcontact g ⟨hg, le_rfl⟩, show d i = max (p i-g) 0 by simp [d,hi],
        max_eq_left (sub_nonneg.mpr hgi)]
      calc
        _ ≤ l i * (k * (p i - g)) :=
          mul_le_mul_of_nonneg_left (henv _ ⟨hgi,hp1⟩) (hl i)
        _ = (l i * k) * (p i - g) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hweight i hi) (sub_nonneg.mpr hgi)
  refine ⟨q,hq,hsum,?_⟩
  by_cases hD : D = 0
  · have hdi (i : ι) : d i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hd i).mp hD i
      (Finset.mem_univ _)
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = c
    · subst i; simp [hqc,hD]
    · have hh := henv' i hi
      simp only [hdi i, mul_zero] at hh
      simp only [ite_eq_right hi]
      linarith
  · have hDpos : 0 < D := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hd i) (Ne.symm hD)
    obtain ⟨j,hj⟩ : ∃ j, 0 < d j := by
      by_contra! h
      have hh : D ≤ 0 := Finset.sum_nonpos fun i _ => h i
      linarith
    have hjc : j ≠ c := by rintro rfl; simp [d] at hj
    have hgj : g ≤ p j := by
      by_contra! hg'
      simp [d, hjc, max_eq_right (sub_nonpos.mpr hg'.le)] at hj
    have hmax : q c ≤ 1-g := by
      have hh := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({c,j} : Finset ι))
        (f := q) (fun i _ _ => hq i)
      have hn : c ∉ ({j} : Finset ι) := by simpa using hjc.symm
      rw [Finset.sum_insert hn, Finset.sum_singleton, hsum, hqi j hjc, min_eq_right hgj] at hh
      linarith
    have hcentre : l c * m * D ≤ l c * (w (q c) - w (p c)) := by
      have hh := hsec (p c) (q c) (hp c) (by rw [hqc]; linarith) hmax
      have he : q c - p c = D := by rw [hqc]; ring
      rw [he] at hh
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (hl c)
    have hpair (i : ι) : l i * (if i = c then w (p i) else env (p i)) -
        l i * w (q i) ≤ l c * m * d i - (if i = c then l c * m * D else 0) := by
      by_cases hi : i = c
      · subst i
        simp [d]
        linarith
      · simp only [ite_eq_right hi, sub_zero]
        linarith [henv' i hi]
    have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpair i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at htot
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at htot
    change _ ≤ l c * m * D - l c * m * D at htot
    linarith

theorem positive_weights_iff {ι : Type*} [DecidableEq ι] (c : ι)
    (hother : ∃ i, i ≠ c) (m : ℝ≥0∞) (k : ℝ≥0∞) (hk : k ≠ 0) (hm : m ≠ ⊤) :
    (∃ l : ι → ℝ≥0∞, (∀ i, 0 < l i ∧ l i ≠ ⊤) ∧
      ∀ i, i ≠ c → k * l i ≤ m * l c) ↔ 0 < m ∧ k ≠ ⊤ := by
  constructor
  · rintro ⟨l, hl, hle⟩
    obtain ⟨i, hi⟩ := hother
    have h := hle i hi
    have hpos : 0 < k * l i := pos_iff_ne_zero.mpr (mul_ne_zero hk (hl i).1.ne')
    refine ⟨?_, ?_⟩
    · by_contra! hn
      rw [le_antisymm hn bot_le, zero_mul] at h
      exact hpos.not_ge h
    · rintro rfl
      have htop : (⊤ : ℝ≥0∞) * l i = ⊤ := ENNReal.top_mul (hl i).1.ne'
      rw [htop] at h
      exact (ENNReal.mul_lt_top hm.lt_top (hl c).2.lt_top).not_ge h
  · rintro ⟨hm0, hkf⟩
    refine ⟨fun i => if i = c then k else m, ?_, ?_⟩
    · intro i
      by_cases hi : i = c
      · simp [hi, pos_iff_ne_zero.mpr hk, hkf]
      · simp [hi, hm0, hm]
    · intro i hi
      simp [hi, mul_comm]

#print axioms cap_transfer
#print axioms positive_weights_iff

/-- CONDITIONAL form of the main implication of eq:ups:dom (added by Claude, wave 4): if every
attainable weighted utility `u` is bounded by the centre-bound objective at some simplex point
(the centre bound of eq:ups:centre, `hcentre`, taken as a hypothesis), then under the dominance
condition `l i * k ≤ l c * m` (`m` = infimum of secant slopes of `w` on `[0,1-γ]`, `k` = a slope bound
of the envelope right of `γ`) every such `u` is bounded by a pure jackpot score `∑ l i w(q i)`,
i.e. `V(λ) ≤ h(λ)`; with `h ≤ V` (jackpots) this is `V = h`. -/
theorem dom_conditional {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (w env : ℝ → ℝ) (l : ι → ℝ) (g m k : ℝ)
    (hg : 0 ≤ g) (hl : ∀ i, 0 ≤ l i)
    (hcontact : ∀ s ∈ Icc 0 g, env s = w s)
    (hsec : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1-g → m*(b-a) ≤ w b - w a)
    (henv : ∀ s ∈ Icc g 1, env s - env g ≤ k*(s-g))
    (hweight : ∀ i, i ≠ c → l i*k ≤ l c*m)
    (U : Set ℝ)
    (hcentre : ∀ u ∈ U, ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      u ≤ ∑ i, l i * (if i = c then w (p i) else env (p i))) :
    ∀ u ∈ U, ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧ u ≤ ∑ i, l i * w (q i) := by
  intro u hu
  obtain ⟨p, hp, hs, hle⟩ := hcentre u hu
  obtain ⟨q, hq, hqs, hqle⟩ := cap_transfer c w env l p g m k hg hp hs hl hcontact hsec henv hweight
  exact ⟨q, hq, hqs, hle.trans hqle⟩

#print axioms dom_conditional

end EqUpsDom
