/-
DecrAtom (mixdecr, 11 Dec 2026): the document's Lemma depP:mix:decr-lem-atomCM ("An extension", in
APPROACH/proofs/dep.tex) with w = 0, derived from the document's external results (E1) and (E2), and
the final form of Theorem dep:mix:decr (APPROACH/claims/dep.tex) with exactly (E1) and (E2) as
hypotheses.

(a) What is proved:
  * `hypE1open_of`: (E1) and (E2) imply `HypE1open` (Lemma atomCM with w = 0: a law P with a density
    p >= 0 non-increasing on the open interval (a,b), possibly unbounded near a, vanishing outside
    (a,b), with mean(P) >= a + (b-a)/n, is n-completely mixable).
  * `dep_mix_decr_E12`: Theorem dep:mix:decr, all three parts, assuming (E1) and (E2) only.

(b) Definitions against the document.
  * `CMn n P`: "P is n-completely mixable": a joint law on R^n with all marginals P and
    Σ z_i = n mean(P) a.s. (document: "random variables Y_1..Y_n with law P and Y_1+...+Y_n almost
    surely constant (if P has a finite mean, the constant is n times the mean)").
  * `HypE2`: the document's (E2): if P, P_1, P_2, ... are probability laws supported in a fixed compact
    set C (P(C^c) = P_k(C^c) = 0), each P_k is n-CM, and P_k -> P weakly (∫ h dP_k -> ∫ h dP for every
    bounded continuous h), then P is n-CM.
  * `HypE1` (DecrCoupling): the document's (E1) at m = n.
  * The approximating laws are the document's P_eps: the mass of P on [a, a+eps] is spread uniformly
    (density c_eps = (1/eps) ∫_a^{a+eps} p on [a, a+eps], p elsewhere), eps = (b-a)/(k+2).

(c) Differences: the document's P_eps spreads the mass of [a, a+eps) (half-open); here [a, a+eps]
  (closed; the same law, since P has a density). The mean inequality mean(P_eps) >= mean(P) is proved
  with the pointwise form of Chebyshev's inequality ((x - m)(p(x) - p(m)) <= 0, m = a + eps/2) instead
  of Chebyshev's integral inequality. The atom w at a is not treated (w = 0 is the only case needed:
  the claim's G has a density).
-/
import DecrMain

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology NNReal

namespace MixDecr
open MixWeak MixEng

/-- `n`-complete mixability in joint-law form -/
def CMn (n : ℕ) (P : Measure ℝ) : Prop :=
  ∃ π : Measure (Fin n → ℝ), IsProbabilityMeasure π ∧ (∀ i, π.map (fun z => z i) = P) ∧
    ∀ᵐ z ∂π, ∑ i, z i = n * ∫ x, x ∂P

/-- the document's external result (E2) (closure of complete mixability under weak convergence) -/
def HypE2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (C : Set ℝ), IsCompact C → ∀ (P : Measure ℝ) (Pk : ℕ → Measure ℝ),
    IsProbabilityMeasure P → (∀ k, IsProbabilityMeasure (Pk k)) → P Cᶜ = 0 → (∀ k, Pk k Cᶜ = 0) →
    (∀ k, CMn n (Pk k)) →
    (∀ h : ℝ → ℝ, Continuous h → (∃ M, ∀ x, |h x| ≤ M) →
      Tendsto (fun k => ∫ x, h x ∂(Pk k)) atTop (𝓝 (∫ x, h x ∂P))) → CMn n P

theorem int_wd {q : ℝ → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hqm : Measurable q) (g : ℝ → ℝ) :
    ∫ x, g x ∂(volume.withDensity fun x => ENNReal.ofReal (q x)) = ∫ x, q x * g x := by
  rw [show (volume.withDensity fun x => ENNReal.ofReal (q x)) =
    volume.withDensity (fun x => ((q x).toNNReal : ℝ≥0∞)) from rfl,
    integral_withDensity_eq_integral_smul hqm.real_toNNReal]
  congr 1; funext x
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hq0 x)]

theorem int_supp {q g : ℝ → ℝ} {a b : ℝ} (hq : ∀ x, x ∉ Icc a b → q x = 0) (hab : a ≤ b) :
    ∫ x, q x * g x = ∫ x in a..b, q x * g x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hq x hx, zero_mul])]

theorem wd_compl_zero {q : ℝ → ℝ} {a b : ℝ} (hq : ∀ x, x ∉ Icc a b → q x = 0) :
    (volume.withDensity fun x => ENNReal.ofReal (q x)) (Icc a b)ᶜ = 0 := by
  rw [withDensity_apply _ measurableSet_Icc.compl,
    setLIntegral_congr_fun measurableSet_Icc.compl (g := fun _ => (0 : ℝ≥0∞))
      (fun x hx => by rw [hq x hx, ENNReal.ofReal_zero])]
  simp

/-- the approximating density: `c` on `[a, a+ε]`, `p` elsewhere -/
noncomputable def peps (p : ℝ → ℝ) (a ε c : ℝ) (x : ℝ) : ℝ := if x ∈ Icc a (a + ε) then c else p x

theorem peps_eq (p : ℝ → ℝ) (a ε c : ℝ) :
    peps p a ε c = fun x => (Icc a (a + ε)).indicator (fun _ => c) x +
      (Icc a (a + ε))ᶜ.indicator p x := by
  funext x
  by_cases hx : x ∈ Icc a (a + ε)
  · simp [peps, hx]
  · simp [peps, hx]

theorem peps_int {p : ℝ → ℝ} (hpi : Integrable p) (a ε c : ℝ) : Integrable (peps p a ε c) := by
  rw [peps_eq]
  exact ((integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc).add
    (hpi.indicator measurableSet_Icc.compl)

theorem split_eps {p g : ℝ → ℝ} {a b ε c : ℝ} (hε : 0 < ε) (hεb : a + ε ≤ b) (hpi : Integrable p)
    (hg : Continuous g) :
    ∫ x in a..b, peps p a ε c x * g x = c * (∫ x in a..a + ε, g x) + ∫ x in a + ε..b, p x * g x := by
  have hj : ∀ u v, IntervalIntegrable (fun x => peps p a ε c x * g x) volume u v := fun u v =>
    (peps_int hpi a ε c).intervalIntegrable.mul_continuousOn hg.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hj a (a + ε)) (hj (a + ε) b)]
  have e1 : ∫ x in a..a + ε, peps p a ε c x * g x = ∫ x in a..a + ε, c * g x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [peps, if_pos hx]
  have e2 : ∫ x in a + ε..b, peps p a ε c x * g x = ∫ x in a + ε..b, p x * g x := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le hεb] at hx
    have : x ∉ Icc a (a + ε) := fun h => absurd h.2 (not_le.2 hx.1)
    simp only [peps, if_neg this]
  rw [e1, e2, intervalIntegral.integral_const_mul]

theorem split_p {p g : ℝ → ℝ} {a b ε : ℝ} (hpi : Integrable p) (hg : Continuous g) :
    ∫ x in a..b, p x * g x = (∫ x in a..a + ε, p x * g x) + ∫ x in a + ε..b, p x * g x := by
  have hj : ∀ u v, IntervalIntegrable (fun x => p x * g x) volume u v := fun u v =>
    hpi.intervalIntegrable.mul_continuousOn hg.continuousOn
  rw [intervalIntegral.integral_add_adjacent_intervals (hj _ _) (hj _ _)]

/-- **Lemma atomCM** (`w = 0`) from (E1) and (E2). -/
theorem hypE1open_of (hE1 : HypE1) (hE2 : HypE2) : HypE1open := by
  intro n hn a b p hab hp0 hpm hanti hzero hprob hmean
  set P := volume.withDensity fun x => ENNReal.ofReal (p x)
  have hzero' : ∀ x, x ∉ Icc a b → p x = 0 := fun x hx => hzero x (fun h => hx (Ioo_subset_Icc_self h))
  have hpi : Integrable p := by
    refine ⟨hpm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp0)]
    have : (∫⁻ x, ENNReal.ofReal (p x)) = P univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [this]; exact measure_lt_top _ _
  have hintP : ∀ g : ℝ → ℝ, ∫ x, g x ∂P = ∫ x in a..b, p x * g x := fun g => by
    rw [int_wd hp0 hpm, int_supp hzero' hab.le]
  have htot : ∫ x in a..b, p x * 1 = 1 := by
    rw [← hintP (fun _ => 1), integral_const, smul_eq_mul, mul_one, probReal_univ]
  have hp1 : ∫ x in a..b, p x = 1 := by simpa using htot
  -- the approximations
  set ε : ℕ → ℝ := fun k => (b - a) / (k + 2)
  have hε0 : ∀ k, 0 < ε k := fun k => div_pos (by linarith) (by positivity)
  have hεb : ∀ k, ε k < b - a := fun k => by
    simp only [ε]; rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < k + 2 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    nlinarith
  set cε : ℕ → ℝ := fun k => (∫ x in a..a + ε k, p x) / ε k
  set q : ℕ → ℝ → ℝ := fun k => peps p a (ε k) (cε k)
  have hpint : ∀ u v, IntervalIntegrable p volume u v := fun u v => hpi.intervalIntegrable
  have hlow0 : ∀ k, 0 ≤ ∫ x in a..a + ε k, p x := fun k =>
    intervalIntegral.integral_nonneg (by linarith [hε0 k]) (fun x _ => hp0 x)
  have hc0 : ∀ k, 0 ≤ cε k := fun k => div_nonneg (hlow0 k) (hε0 k).le
  have hcε : ∀ k, cε k * ε k = ∫ x in a..a + ε k, p x := fun k => by
    simp only [cε]; field_simp [(hε0 k).ne']
  have hq0 : ∀ k x, 0 ≤ q k x := fun k x => by
    simp only [q, peps]; split_ifs
    · exact hc0 k
    · exact hp0 x
  have hqm : ∀ k, Measurable (q k) := fun k =>
    Measurable.ite measurableSet_Icc measurable_const hpm
  have hqz : ∀ k x, x ∉ Icc a b → q k x = 0 := fun k x hx => by
    have : x ∉ Icc a (a + ε k) := fun h => hx ⟨h.1, h.2.trans (by linarith [hεb k])⟩
    simp only [q, peps, if_neg this]; exact hzero' x hx
  have hqa : ∀ k, AntitoneOn (q k) (Icc a b) := by
    intro k x hx y hy hxy
    have hεk := hεb k
    simp only [q, peps]
    by_cases hxS : x ∈ Icc a (a + ε k)
    · by_cases hyS : y ∈ Icc a (a + ε k)
      · rw [if_pos hxS, if_pos hyS]
      · rw [if_pos hxS, if_neg hyS]
        have hy1 : a + ε k < y := by
          by_contra h; exact hyS ⟨hx.1.trans hxy, not_lt.1 h⟩
        rcases eq_or_lt_of_le hy.2 with hyb | hyb
        · rw [hyb, hzero b (fun h => lt_irrefl b h.2)]; exact hc0 k
        · -- `c ≥ p(y)`: `p ≥ p(y)` on `(a, a+ε)`
          have hyI : y ∈ Ioo a b := ⟨by linarith [hε0 k], hyb⟩
          have h1 : ∫ _ in a..a + ε k, p y ≤ ∫ x in a..a + ε k, p x :=
            intervalIntegral.integral_mono_on_of_le_Ioo (by linarith [hε0 k])
              intervalIntegrable_const (hpint _ _) (fun t ht => hanti ⟨ht.1, by linarith [ht.2]⟩
                hyI (by linarith [ht.2]))
          rw [intervalIntegral.integral_const, smul_eq_mul, show a + ε k - a = ε k by ring,
            ← hcε k] at h1
          exact le_of_mul_le_mul_right (by linarith) (hε0 k)
    · have hx1 : a + ε k < x := by
        by_contra h; exact hxS ⟨hx.1, not_lt.1 h⟩
      have hyS : y ∉ Icc a (a + ε k) := fun h => absurd (hxy.trans h.2) (not_le.2 hx1)
      rw [if_neg hxS, if_neg hyS]
      rcases eq_or_lt_of_le hy.2 with hyb | hyb
      · rw [hyb, hzero b (fun h => lt_irrefl b h.2)]; exact hp0 x
      · exact hanti ⟨by linarith [hε0 k], lt_of_le_of_lt hxy hyb⟩ ⟨by linarith [hε0 k], hyb⟩ hxy
  set Pk : ℕ → Measure ℝ := fun k => volume.withDensity fun x => ENNReal.ofReal (q k x)
  have hintPk : ∀ k (g : ℝ → ℝ), Continuous g → ∫ x, g x ∂(Pk k) =
      cε k * (∫ x in a..a + ε k, g x) + ∫ x in a + ε k..b, p x * g x := fun k g hg => by
    simp only [Pk]
    rw [int_wd (hq0 k) (hqm k), int_supp (hqz k) hab.le]
    exact split_eps (hε0 k) (by linarith [hεb k]) hpi hg
  have hintP' : ∀ k (g : ℝ → ℝ), Continuous g → ∫ x, g x ∂P =
      (∫ x in a..a + ε k, p x * g x) + ∫ x in a + ε k..b, p x * g x := fun k g hg => by
    rw [hintP]; exact split_p hpi hg
  -- probability
  have hPkp : ∀ k, IsProbabilityMeasure (Pk k) := by
    intro k
    constructor
    have hqi : Integrable (q k) := peps_int hpi _ _ _
    have h1 : (Pk k) univ = ENNReal.ofReal (∫ x, q k x) := by
      simp only [Pk]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ofReal_integral_eq_lintegral_ofReal hqi (Eventually.of_forall (hq0 k))]
    have h2 : ∫ x, q k x = 1 := by
      have := int_wd (hq0 k) (hqm k) (fun _ => (1 : ℝ))
      simp only [mul_one] at this
      have h3 := hintPk k (fun _ => (1 : ℝ)) continuous_const
      simp only [Pk, mul_one, intervalIntegral.integral_const, smul_eq_mul] at h3
      rw [← this, h3, show a + ε k - a = ε k by ring, hcε k,
        intervalIntegral.integral_add_adjacent_intervals (hpint _ _) (hpint _ _), hp1]
    rw [h1, h2, ENNReal.ofReal_one]
  -- the mean does not decrease
  have hmeanPk : ∀ k, ∫ x, x ∂P ≤ ∫ x, x ∂(Pk k) := by
    intro k
    rw [hintP' k (fun x => x) continuous_id, hintPk k (fun x => x) continuous_id]
    set e := ε k
    set m := a + e / 2
    have he := hε0 k
    have hmI : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith [hεb k]⟩
    have hpos : ∀ x ∈ Ioo a (a + e), (x - m) * p x ≤ (x - m) * p m := by
      intro x hx
      have hxI : x ∈ Ioo a b := ⟨hx.1, by linarith [hx.2, hεb k]⟩
      rcases le_or_gt x m with hxm | hxm
      · have := hanti hxI hmI hxm
        nlinarith
      · have := hanti hmI hxI hxm.le
        nlinarith
    have i1 : IntervalIntegrable (fun x => (x - m) * p x) volume a (a + e) :=
      (hpint _ _).continuousOn_mul (continuous_id.sub continuous_const).continuousOn
    have h1 := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : a ≤ a + e) i1
      ((by fun_prop : Continuous fun x : ℝ => (x - m) * p m).intervalIntegrable _ _) hpos
    have h2 : ∫ x in a..a + e, (x - m) * p m = 0 := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_right (fun x => x) m, integral_id]
      simp only [m]; ring
    have h3 : ∫ x in a..a + e, (x - m) * p x =
        (∫ x in a..a + e, p x * x) - m * ∫ x in a..a + e, p x := by
      have j : IntervalIntegrable (fun x => p x * x) volume a (a + e) :=
        (hpint _ _).mul_continuousOn continuous_id.continuousOn
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub j
        ((hpint _ _).const_mul m)]
      congr 1; funext x; ring
    have h4 : ∫ x in a..a + e, x = e * m := by rw [integral_id]; simp only [m]; ring
    have h5 := hcε k
    rw [h4]
    have : cε k * (e * m) = m * ∫ x in a..a + e, p x := by rw [← h5]; ring
    linarith
  -- each approximation is n-completely mixable, by (E1)
  have hCM : ∀ k, CMn n (Pk k) := fun k =>
    hE1 n hn a b (q k) hab (hq0 k) (hqm k) (hqa k) (hqz k) (hPkp k)
      (hmean.trans (hmeanPk k))
  -- weak convergence
  have hweak : ∀ h : ℝ → ℝ, Continuous h → (∃ M, ∀ x, |h x| ≤ M) →
      Tendsto (fun k => ∫ x, h x ∂(Pk k)) atTop (𝓝 (∫ x, h x ∂P)) := by
    intro h hh _
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨η, hη, hηh⟩ := Metric.continuous_iff.1 hh a (δ / 4) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / η)
    refine ⟨N, fun k hk => ?_⟩
    have he := hε0 k
    have heη : ε k < η := by
      simp only [ε]
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hη] at hN
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    rw [hintPk k h hh, hintP' k h hh, Real.dist_eq]
    have hD : cε k * (∫ x in a..a + (ε k), h x) + (∫ x in a + (ε k)..b, p x * h x) -
        ((∫ x in a..a + (ε k), p x * h x) + ∫ x in a + (ε k)..b, p x * h x) =
        ∫ x in a..a + (ε k), (cε k - p x) * (h x - h a) := by
      have j1 : IntervalIntegrable (fun x => cε k * h x) volume a (a + (ε k)) :=
        (continuous_const.mul hh).intervalIntegrable _ _
      have j2 : IntervalIntegrable (fun x => p x * h x) volume a (a + (ε k)) :=
        (hpint _ _).mul_continuousOn hh.continuousOn
      have j3 : IntervalIntegrable (fun x => h a * (cε k - p x)) volume a (a + (ε k)) :=
        (intervalIntegrable_const.sub (hpint _ _)).const_mul _
      have e1 : ∫ x in a..a + (ε k), (cε k - p x) * (h x - h a) =
          ∫ x in a..a + (ε k), ((cε k * h x - p x * h x) - h a * (cε k - p x)) := by
        congr 1; funext x; ring
      rw [e1, intervalIntegral.integral_sub (j1.sub j2) j3, intervalIntegral.integral_sub j1 j2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const (hpint _ _),
        intervalIntegral.integral_const, smul_eq_mul, show a + (ε k) - a = (ε k) by ring,
        mul_comm (ε k), hcε k]
      ring
    rw [hD]
    have hab' : a ≤ a + (ε k) := by linarith
    have hp_le : ∫ x in a..a + (ε k), p x ≤ 1 := by
      rw [← hp1, ← intervalIntegral.integral_add_adjacent_intervals (hpint a (a + (ε k)))
        (hpint (a + (ε k)) b)]
      have : 0 ≤ ∫ x in a + (ε k)..b, p x :=
        intervalIntegral.integral_nonneg (by linarith [hεb k]) (fun x _ => hp0 x)
      linarith
    have hbound : ∀ x ∈ Icc a (a + (ε k)), |(cε k - p x) * (h x - h a)| ≤ (cε k + p x) * (δ / 4) := by
      intro x hx
      rw [abs_mul]
      have hx1 : |h x - h a| < δ / 4 := by
        have := hηh x (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
        rwa [Real.dist_eq] at this
      have hx2 : |cε k - p x| ≤ cε k + p x := by
        rw [abs_le]; constructor <;> linarith [hc0 k, hp0 x]
      exact mul_le_mul hx2 hx1.le (abs_nonneg _) (by linarith [hc0 k, hp0 x])
    have hI := intervalIntegral.abs_integral_le_integral_abs (f := fun x => (cε k - p x) * (h x - h a))
      (μ := volume) hab'
    have hint2 : IntervalIntegrable (fun x => |(cε k - p x) * (h x - h a)|) volume a (a + ε k) := by
      have hc : Continuous fun x => h x - h a := by fun_prop
      have := ((intervalIntegrable_const (c := cε k)).sub (hpint a (a + ε k))).mul_continuousOn
        hc.continuousOn
      exact this.abs
    have hI2 := intervalIntegral.integral_mono_on hab' hint2
      ((intervalIntegrable_const.add (hpint _ _)).mul_const (δ / 4)) hbound
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add intervalIntegrable_const
      (hpint _ _), intervalIntegral.integral_const, smul_eq_mul, show a + ε k - a = ε k by ring,
      mul_comm (ε k), hcε k] at hI2
    have h5 : ((∫ x in a..a + ε k, p x) + ∫ x in a..a + ε k, p x) * (δ / 4) ≤ (1 + 1) * (δ / 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  exact hE2 n hn (Icc a b) isCompact_Icc P Pk hprob hPkp (wd_compl_zero hzero')
    (fun k => wd_compl_zero (hqz k)) hCM hweak

/-- **Theorem dep:mix:decr**, all parts, assuming exactly the document's external results (E1) and
(E2) ((E3) is proved). -/
theorem dep_mix_decr_E12 {G : Measure ℝ} {f : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ha : EqAtomless.Atomless P) (hE1 : HypE1) (hE2 : HypE2)
    (hG : LossLaw G) (hf : DecrDensity G f) (hinf : EssInfZero G) :
    (Unbdd G → Tendsto (fun n : ℕ => Delta P G n / b G n) atTop (𝓝 1)) ∧
    (Kinf G < ⊤ → Tendsto (fun n : ℕ => Delta P G n - b G n) atTop (𝓝 0) ∧
      limsup (fun n : ℕ => ENNReal.ofReal (Delta P G n)) atTop ≤
        Kinf G / ENNReal.ofReal (mean G)) ∧
    (∀ β : ℝ, (2 < β ∨ (β = 2 ∧ Kinf G < ⊤)) → RegVar G β →
      Tendsto (fun n : ℕ => Delta P G n /
        ((n * mean G) ^ 2 * surv G (n * mean G) / ((β - 1) * mean G))) atTop (𝓝 1)) :=
  dep_mix_decr ha (hypE1open_of hE1 hE2) hG hf hinf

end MixDecr

#print axioms MixDecr.hypE1open_of
#print axioms MixDecr.dep_mix_decr_E12
