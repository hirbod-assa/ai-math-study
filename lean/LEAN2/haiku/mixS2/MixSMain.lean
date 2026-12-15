/-
dep:mix:S, the reduction of the claim to its quantitative form (haiku/mixS, 11 Dec 2026).

(a) Statement in words (APPROACH/claims/dep.tex, Theorem dep:mix:S, label dep:mix:S):
  "Let G have essential infimum 0, mu in (0,inf) and K < inf, and assume either that the atoms of G
   are not contained in one arithmetic progression a + h Z, or that G has a non-zero absolutely
   continuous part. Then Delta_n = b_n + o(1)."
  The proof in APPROACH/proofs/dep.tex (proof of Theorem dep:mix:S) is one line: the hypotheses are
  (H1)-(H4) of Lemma depP:mix:sharp-thmS, whose conclusion includes Delta_n = b_n + o(1).

  What this file proves (with no extra postulate): for every G satisfying the document's hypotheses,
  IF the quantitative form of Lemma depP:mix:sharp-thmS holds for G (stated below as the hypothesis
  `QuantS`), THEN Delta_n - b_n -> 0. The lower bound b_n <= Delta_n is proved (MixWeak.b_le_Delta),
  and b_n is eventually bounded from the proved limsup bound (MixWeak.limsup_b_le). The limit
  deduction is `squeeze` (copied unchanged from codex2/B/dep_mix_S.lean).

  The part NOT proved here is the coupling construction behind QuantS (absorber lemma, core lemma,
  main estimate, Lemmas depP:mix:sharp-lem-T2, -T3, -propM in dep.tex). So the verdict on dep:mix:S is
  CONDITIONAL on QuantS, and the hypothesis is the document's own unformalised lemma, not an external
  published theorem.

(b) Lean definitions against the document:
  * G is a law on [0,inf) with mean mu in (0,inf), finite: `LossLaw G` (MixWeakA; document convention).
  * Delta_n = n mu - W_n, b_n = n E(X - n mu)_+, Gbar(x) = G((x,inf)), K_inf: MixWeak.Delta, MixWeak.b,
    MixWeak.surv, MixWeak.Kinf (MixWeakA, unchanged).
  * H1 (essential infimum 0: G([0,eta]) > 0 for every eta > 0): `H1 : ∀ η, 0 < η → 0 < G (Icc 0 η)`.
  * H3 (K = sup_{x>=0} x^2 Gbar(x) < inf): given as `K` with `hK : ∀ x, 0 ≤ x → x^2 * surv G x ≤ K`.
    Difference: K is any real bound, not the least one (see (c)).
  * H4 (N1 or N2): `H4 : (¬ ∃ a h, 0 < h ∧ atomsOf G ⊆ {x | ∃ k : ℤ, x = a + h k}) ∨ ¬ (G.rnDeriv volume =ᵐ[volume] 0)`
    with `atomsOf G = {x | G {x} ≠ 0}` (the atoms). (N2): the Lebesgue decomposition of G w.r.t.
    volume has non-zero absolutely continuous part iff `G.rnDeriv volume` is not a.e. zero.
    H4 is carried but NOT used: in the document it enters only through Lemma depP:mix:sharp-thmS.
  * Quantitative form (document: Lemma depP:mix:sharp-thmS, display (sharp-eq-main)), as the Prop
    `QuantS P G K`: for every eps > 0 there are eta0 > 0 and R1 >= 0 such that for every eta in
    (0, eta0) and C > 0 with C^2 >= max(2K/G([0,eta]), 4K) there is n0 with, for all n >= n0,
      b_n <= Delta_n <= b_n + eps + 4K/(n mu^2 (1 - K/C^2)) (b_n + (n-1) eta + R1).
    (Lean: `G.real (Icc 0 η)` for G([0,eta]), `((n:ℝ) - 1)` for n - 1.)

(c) Differences from the document:
  * K is any real number with x^2 Gbar(x) <= K for x >= 0, not necessarily the supremum. Since the
    right-hand side of QuantS is increasing in K, a hypothesis QuantS(K') for K' >= sup is implied by
    QuantS(sup), so this is no stronger an assumption than the document's; the theorem is stated for
    the more general K.
  * The conclusion is the document's Delta_n = b_n + o(1) in the form Tendsto (Delta - b) atTop (nhds 0),
    which is what the document means by o(1).
  * Atoms are the points x with G {x} ≠ 0 (document: atoms = points of positive mass; same set).
  * Hypothesis QuantS is a Prop about the specific probability space P (atomless, as the document's
    convention for joint laws) and G; it is a hypothesis of the theorem, not a declared postulate, and is not assumed for all G.
-/
import MixWeakA

open MeasureTheory Filter Topology Set MixWeak
open scoped ENNReal

namespace MixS

/-- the atoms of `G` (points of positive mass) -/
def atomsOf (G : Measure ℝ) : Set ℝ := {x | G {x} ≠ 0}

/-- the quantitative form of Lemma depP:mix:sharp-thmS, used as a hypothesis (CONDITIONAL) -/
def QuantS {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : Measure ℝ) (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η0 : ℝ, 0 < η0 ∧ ∃ R1 : ℝ, 0 ≤ R1 ∧
    ∀ η : ℝ, 0 < η → η < η0 → ∀ C : ℝ, 0 < C →
      max (2 * K / G.real (Icc 0 η)) (4 * K) ≤ C ^ 2 →
      ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        b G n ≤ Delta P G n ∧
        Delta P G n ≤ b G n + ε + 4 * K / ((n : ℝ) * (mean G) ^ 2 * (1 - K / C ^ 2)) *
          (b G n + ((n : ℝ) - 1) * η + R1)

/-- the limit deduction from eventual bounds (copied unchanged from codex2/B/dep_mix_S.lean) -/
theorem squeeze (Delta b : ℕ → ℝ)
    (lower : ∀ᶠ n in atTop, b n ≤ Delta n)
    (upper : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ᶠ n in atTop,
      Delta n ≤ b n + ε + A / (n : ℝ)) :
    Tendsto (fun n => Delta n - b n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA⟩ := upper (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (2 * A / ε))
  filter_upwards [lower, hA, eventually_ge_atTop N] with n hl hu hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN) hn'
  have hquot : A / (n : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hpos).2
    have hh := (div_lt_iff₀ hε).1 (lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN hn'))
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

/-- **dep:mix:S, reduction.** Under the document's hypotheses, Delta_n - b_n -> 0 provided the
quantitative form `QuantS` holds (CONDITIONAL on the coupling construction of Lemma
depP:mix:sharp-thmS, which is not formalised here). -/
theorem dep_mix_S_of_quant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ha : EqAtomless.Atomless P) {G : Measure ℝ} (hG : LossLaw G) (K : ℝ)
    (hK : ∀ x : ℝ, 0 ≤ x → x ^ 2 * surv G x ≤ K)
    (H1 : ∀ η : ℝ, 0 < η → 0 < G (Icc 0 η))
    (H4 : (¬ ∃ a h : ℝ, 0 < h ∧ atomsOf G ⊆ {x | ∃ k : ℤ, x = a + h * k}) ∨
      ¬ (G.rnDeriv volume =ᵐ[volume] 0))
    (quant : QuantS P G K) :
    Tendsto (fun n : ℕ => Delta P G n - b G n) atTop (𝓝 0) := by
  have hμ : 0 < mean G := hG.pos
  have hGp : IsProbabilityMeasure G := hG.prob
  have : IsFiniteMeasure G := inferInstance
  -- K is nonnegative (take x = 1)
  have hK0 : 0 ≤ K := by
    have h1 := hK 1 zero_le_one
    have h2 := surv_nonneg (G := G) 1
    norm_num at h1
    linarith
  -- lower bound, for every n
  have lower : ∀ᶠ n : ℕ in atTop, b G n ≤ Delta P G n :=
    Eventually.of_forall fun n => b_le_Delta ha hG n
  -- K_inf <= K, hence limsup b_n <= K/mu < infinity, hence b_n is eventually bounded
  have hKinf : Kinf G ≤ ENNReal.ofReal K := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact ENNReal.ofReal_le_ofReal (hK x hx)
  set L : ℝ≥0∞ := ENNReal.ofReal K / ENNReal.ofReal (mean G) with hLdef
  have hL : L ≠ ⊤ :=
    (ENNReal.div_lt_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hμ).ne').ne
  have hlim : limsup (fun n : ℕ => ENNReal.ofReal (b G n)) atTop ≤ L :=
    (limsup_b_le hG).trans (ENNReal.div_le_div_right hKinf _)
  set B0 : ℝ := L.toReal + 1 with hB0
  have hB0pos : 0 < B0 := by
    have := ENNReal.toReal_nonneg (a := L)
    linarith
  have hLB : L < ENNReal.ofReal B0 := by
    calc L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hL).symm
      _ < ENNReal.ofReal B0 := (ENNReal.ofReal_lt_ofReal_iff hB0pos).2 (by linarith)
  have hb : ∀ᶠ n : ℕ in atTop, b G n ≤ B0 := by
    have hev := Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hLB)
    filter_upwards [hev] with n hn
    exact ((ENNReal.ofReal_lt_ofReal_iff hB0pos).1 hn).le
  -- the upper bound with the A / n form required by `squeeze`
  have upper : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      Delta P G n ≤ b G n + ε + A / (n : ℝ) := by
    intro ε hε
    obtain ⟨η0, hη0, R1, hR1, hq⟩ := quant (ε / 2) (by linarith)
    have hμ2 : 0 < 3 * mean G ^ 2 := by positivity
    set η : ℝ := min (η0 / 2) (3 * mean G ^ 2 * ε / (32 * (K + 1))) with hηdef
    have hηpos : 0 < η := lt_min (by linarith) (by positivity)
    have hηlt : η < η0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    set M : ℝ := 16 * K / (3 * mean G ^ 2) with hMdef
    have hM0 : 0 ≤ M := div_nonneg (by linarith) hμ2.le
    have hMη : M * η ≤ ε / 2 := by
      have hη2 : η ≤ 3 * mean G ^ 2 * ε / (32 * (K + 1)) := min_le_right _ _
      have h1 : M * η ≤ M * (3 * mean G ^ 2 * ε / (32 * (K + 1))) :=
        mul_le_mul_of_nonneg_left hη2 hM0
      have h2 : M * (3 * mean G ^ 2 * ε / (32 * (K + 1))) = K * ε / (2 * (K + 1)) := by
        rw [hMdef]
        field_simp
        ring
      have h3 : K * ε / (2 * (K + 1)) ≤ ε / 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have hp : 0 < G.real (Icc 0 η) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (H1 η hηpos).ne' (measure_ne_top G _)
    set p := G.real (Icc 0 η) with hpdef
    have h2Kp : 0 ≤ 2 * K / p := div_nonneg (by linarith) hp.le
    set C : ℝ := Real.sqrt (2 * K / p + 4 * K + 1) with hCdef
    have hC2 : C ^ 2 = 2 * K / p + 4 * K + 1 := Real.sq_sqrt (by linarith)
    have hCpos : 0 < C := Real.sqrt_pos.2 (by linarith)
    have hcond : max (2 * K / p) (4 * K) ≤ C ^ 2 := by
      rw [hC2]
      apply max_le <;> linarith
    obtain ⟨n0, hn0⟩ := hq η hηpos hηlt C hCpos hcond
    have hc : 3 / 4 ≤ 1 - K / C ^ 2 := by
      have hC2pos : 0 < C ^ 2 := pow_pos hCpos 2
      have : K / C ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ hC2pos, hC2]
        linarith
      linarith
    have hc0 : 0 < 1 - K / C ^ 2 := by linarith
    refine ⟨M * (B0 + R1), ?_⟩
    filter_upwards [eventually_ge_atTop (max n0 1), hb] with n hn hbn
    obtain ⟨hlow, hup⟩ := hn0 n (le_of_max_le_left hn)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    set c : ℝ := 1 - K / C ^ 2 with hcdef
    -- g := 4K/(mu^2 c) is at most M
    have hg : 4 * K / (mean G ^ 2 * c) ≤ M := by
      rw [hMdef, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hK0 (sq_nonneg (mean G)), mul_nonneg (mul_nonneg hK0 (sq_nonneg (mean G))) (by linarith : (0:ℝ) ≤ c - 3/4)]
    have hbnn : 0 ≤ b G n := b_nonneg n
    set X : ℝ := b G n + ((n : ℝ) - 1) * η + R1 with hX
    have hX0 : 0 ≤ X := by
      have : 0 ≤ ((n : ℝ) - 1) * η := mul_nonneg (by linarith) hηpos.le
      linarith
    have hterm : 4 * K / ((n : ℝ) * (mean G) ^ 2 * c) * X
        = (4 * K / (mean G ^ 2 * c)) * X / (n : ℝ) := by
      field_simp
    have hstep1 : (4 * K / (mean G ^ 2 * c)) * X ≤ M * X :=
      mul_le_mul_of_nonneg_right hg hX0
    have hstep2 : M * X / (n : ℝ) ≤ M * (B0 + R1) / (n : ℝ) + M * η := by
      have e1 : M * X / (n : ℝ) = M * (b G n + R1) / (n : ℝ) + M * (((n : ℝ) - 1) * η) / (n : ℝ) := by
        rw [hX]
        field_simp
        ring
      have e2 : M * (((n : ℝ) - 1) * η) / (n : ℝ) ≤ M * η := by
        rw [div_le_iff₀ hnpos]
        nlinarith
      have e3 : M * (b G n + R1) / (n : ℝ) ≤ M * (B0 + R1) / (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hM0) hnpos.le
      linarith
    have hterm2 : 4 * K / ((n : ℝ) * (mean G) ^ 2 * c) * X ≤ M * (B0 + R1) / (n : ℝ) + ε / 2 := by
      rw [hterm]
      have h5 : (4 * K / (mean G ^ 2 * c)) * X / (n : ℝ) ≤ M * X / (n : ℝ) :=
        div_le_div_of_nonneg_right hstep1 hnpos.le
      linarith
    have hfinal : Delta P G n ≤ b G n + ε + M * (B0 + R1) / (n : ℝ) := by
      linarith [hup]
    exact hfinal
  exact squeeze (fun n => Delta P G n) (fun n => b G n) lower upper

end MixS

#print axioms MixS.dep_mix_S_of_quant
#print axioms MixS.squeeze
