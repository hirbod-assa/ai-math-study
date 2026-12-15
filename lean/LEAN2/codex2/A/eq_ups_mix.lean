/-
eq:ups:mix (Remark "two-point mixtures of jackpots", claimed, unrefereed).

Claim: For constant wealth, two jackpot partitions can be nested agent by agent, so every mixture of two
jackpot vectors lies in UPS; mixtures of three need not, for some w (for instance the weighting function
of Example ups:R3, a non-cavex one with a non-λ-optimal Pareto optimum). For smooth strictly cavex w,
mixtures of any number of jackpot vectors lie in K(x) (Theorem ups:hull).

Lean (EqBase objects; distortion agents with an arbitrary weighting function w):
* `two_point` : SPECIALISED to probability spaces carrying a uniform random variable U with values in
  [0,1) (every atomless space carries one; the claim assumes P atomless). For x ≥ 0, p, q ∈ Δ_n and
  θ ∈ [0,1] there are measurable partitions (A_i), (B_i) with P(A_i) = p_i, P(B_i) = q_i, A_i and B_i
  nested for every i (the construction of the proof, with intervals of U), and the allocation
  Y_i = x(θ 1_{A_i} + (1-θ) 1_{B_i}) of x has ρ_w(Y_i) = x(θ w(p_i) + (1-θ) w(q_i)); so every mixture of
  two jackpot utility vectors lies in UPS(x).
* "mixtures of three need not" (w of ups:R3): proved in eq_ups_R3.lean, `EqUpsR3.seven_fifteenths`
  (7/15·1 is the average of three jackpot vectors and is not even in K(1)).
* the last sentence is Theorem ups:hull (another claim), not re-proved here.
-/
import EqBase

open MeasureTheory Set EqBase

namespace EqUpsMix

/-! Partial sums and the intervals they cut. -/

noncomputable def cum {n : ℕ} (g : Fin n → ℝ) (k : ℕ) : ℝ := ∑ j : Fin n, if (j:ℕ) < k then g j else 0

variable {n : ℕ}

lemma cum_zero (g : Fin n → ℝ) : cum g 0 = 0 := by simp [cum]

lemma cum_n (g : Fin n → ℝ) : cum g n = ∑ j, g j := by simp [cum]

lemma cum_succ (g : Fin n → ℝ) (i : Fin n) : cum g (i + 1) = cum g i + g i := by
  unfold cum
  have : ∀ j : Fin n, (if (j:ℕ) < i + 1 then g j else 0) =
      (if (j:ℕ) < i then g j else 0) + (if j = i then g j else 0) := by
    intro j
    by_cases h1 : (j:ℕ) < i
    · have : j ≠ i := fun e => by rw [e] at h1; exact lt_irrefl _ h1
      simp [h1, this, Nat.lt_succ_of_lt h1]
    · by_cases h2 : j = i
      · subst h2; simp
      · have : ¬ (j:ℕ) < i + 1 := by
          intro h; apply h2; apply Fin.ext; omega
        simp [h1, h2, this]
  rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma cum_mono {g : Fin n → ℝ} (hg : ∀ j, 0 ≤ g j) : Monotone (cum g) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro j _
  by_cases h1 : (j:ℕ) < a
  · simp [h1, lt_of_lt_of_le h1 hab]
  · by_cases h2 : (j:ℕ) < b
    · simp [h1, h2, hg j]
    · simp [h1, h2]

lemma cum_nonneg {g : Fin n → ℝ} (hg : ∀ j, 0 ≤ g j) (k : ℕ) : 0 ≤ cum g k := by
  rw [← cum_zero g]; exact cum_mono hg (Nat.zero_le k)

lemma cum_le_total {g : Fin n → ℝ} (hg : ∀ j, 0 ≤ g j) (i : Fin n) : cum g (i + 1) ≤ cum g n :=
  cum_mono hg (by omega)

/-- the intervals `[cum g i, cum g (i+1))` partition `[0, cum g n)` -/
lemma exists_unique_interval {g : Fin n → ℝ} (hg : ∀ j, 0 ≤ g j) {u : ℝ} (h0 : 0 ≤ u)
    (h1 : u < cum g n) : ∃! i : Fin n, cum g i ≤ u ∧ u < cum g (i + 1) := by
  classical
  have hex : ∃ k, u < cum g k := ⟨n, h1⟩
  set k := Nat.find hex with hk
  have hku : u < cum g k := Nat.find_spec hex
  have hk0 : k ≠ 0 := by intro e; rw [e, cum_zero] at hku; linarith
  have hkn : k ≤ n := Nat.find_min' hex h1
  have hprev : ¬ u < cum g (k - 1) := Nat.find_min hex (by omega)
  refine ⟨⟨k - 1, by omega⟩, ⟨by simpa using (not_lt.1 hprev), ?_⟩, ?_⟩
  · show u < cum g (k - 1 + 1); rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0)]; exact hku
  · rintro j ⟨hj1, hj2⟩
    apply Fin.ext
    simp only
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · -- j + 1 ≤ k - 1
      have := cum_mono hg (show (j:ℕ) + 1 ≤ k - 1 by omega)
      exact hprev (lt_of_lt_of_le hj2 this)
    · -- k ≤ j
      have := cum_mono hg (show k ≤ (j:ℕ) by omega)
      linarith

/-! The construction. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma min_add_pos (a b : ℝ) : min a b + max (a - b) 0 = a := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

noncomputable def mfun (p q : Fin n → ℝ) : Fin n → ℝ := fun i => min (p i) (q i)
noncomputable def dpos (p q : Fin n → ℝ) : Fin n → ℝ := fun i => max (p i - q i) 0

/-- `A_i = U⁻¹(C_i ∪ R_i)` with `C_i` from the minima and `R_i` from the excesses `(p_i - q_i)⁺` -/
noncomputable def setA (p q : Fin n → ℝ) (i : Fin n) : Set ℝ :=
  Ico (cum (mfun p q) i) (cum (mfun p q) (i + 1)) ∪
  Ico (cum (mfun p q) n + cum (dpos p q) i) (cum (mfun p q) n + cum (dpos p q) (i + 1))

lemma mfun_nonneg {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (i : Fin n) :
    0 ≤ mfun p q i := le_min (hp i) (hq i)

lemma dpos_nonneg (p q : Fin n → ℝ) (i : Fin n) : 0 ≤ dpos p q i := le_max_right _ _

lemma total_one {p q : Fin n → ℝ} (hp1 : ∑ i, p i = 1) :
    cum (mfun p q) n + cum (dpos p q) n = 1 := by
  rw [cum_n, cum_n, ← Finset.sum_add_distrib]
  simp only [mfun, dpos, min_add_pos]; exact hp1

/-- every `u ∈ [0,1)` lies in exactly one `setA p q i` -/
lemma setA_unique {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hp1 : ∑ i, p i = 1)
    {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) : ∃! i : Fin n, u ∈ setA p q i := by
  have hm := mfun_nonneg hp hq
  have hd := dpos_nonneg p q
  have ht := total_one (q := q) hp1
  set M := cum (mfun p q) n
  have hCM : ∀ j : Fin n, cum (mfun p q) (j + 1) ≤ M := cum_le_total hm
  have hR0 : ∀ j : Fin n, M ≤ M + cum (dpos p q) j := fun j => by linarith [cum_nonneg hd j]
  by_cases hlt : u < M
  · obtain ⟨i, hi, huniq⟩ := exists_unique_interval hm hu.1 hlt
    refine ⟨i, Or.inl hi, fun j hj => huniq j ?_⟩
    rcases hj with hj | hj
    · exact hj
    · exfalso; linarith [hj.1, hR0 j]
  · push_neg at hlt
    have h1 : u - M < cum (dpos p q) n := by linarith [hu.2]
    obtain ⟨i, hi, huniq⟩ := exists_unique_interval hd (by linarith) h1
    refine ⟨i, Or.inr ⟨by linarith [hi.1], by linarith [hi.2]⟩, fun j hj => huniq j ?_⟩
    rcases hj with hj | hj
    · exfalso; linarith [hj.2, hCM j]
    · exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

lemma volume_setA {p q : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hp1 : ∑ i, p i = 1)
    {U : Ω → ℝ} (hUm : Measurable U)
    (hlaw : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ.real (U ⁻¹' Ico a b) = b - a) (i : Fin n) :
    μ.real (U ⁻¹' setA p q i) = p i := by
  have hm := mfun_nonneg hp hq
  have hd := dpos_nonneg p q
  have ht := total_one (q := q) hp1
  set M := cum (mfun p q) n
  have hCM := cum_le_total hm i
  have hDM := cum_le_total hd i
  have hdisj : Disjoint (U ⁻¹' Ico (cum (mfun p q) i) (cum (mfun p q) (i + 1)))
      (U ⁻¹' Ico (M + cum (dpos p q) i) (M + cum (dpos p q) (i + 1))) := by
    rw [Set.disjoint_left]; intro ω h1 h2
    simp only [mem_preimage, mem_Ico] at h1 h2
    linarith [cum_nonneg hd i]
  rw [setA, preimage_union, measureReal_union hdisj (hUm measurableSet_Ico),
    hlaw _ _ (cum_nonneg hm i) (cum_mono hm (by omega)) (by linarith [cum_nonneg hd n]),
    hlaw _ _ (by linarith [cum_nonneg hm n, cum_nonneg hd i])
      (by linarith [cum_mono hd (show (i:ℕ) ≤ i + 1 by omega)]) (by linarith)]
  rw [cum_succ, cum_succ]
  simp only [mfun, dpos]
  linarith [min_add_pos (p i) (q i)]

lemma setA_nested (p q : Fin n → ℝ) (i : Fin n) (h : p i ≤ q i) :
    setA p q i ⊆ setA q p i := by
  intro u hu
  rcases hu with hu | hu
  · left
    have hm : mfun q p = mfun p q := by funext j; simp [mfun, min_comm]
    rw [hm]; exact hu
  · exfalso
    rw [cum_succ] at hu
    have : dpos p q i = 0 := max_eq_right (by linarith)
    rw [this, add_zero] at hu
    exact absurd hu (by simp)

/-- the two-point statement -/
theorem two_point {U : Ω → ℝ} (hUm : Measurable U) (hU01 : ∀ ω, U ω ∈ Ico (0:ℝ) 1)
    (hlaw : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ.real (U ⁻¹' Ico a b) = b - a)
    {w : ℝ → ℝ} (hw : IsWeight w) {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hp1 : ∑ i, p i = 1)
    (hq1 : ∑ i, q i = 1) :
    ∃ A B : Fin n → Set Ω, (∀ i, MeasurableSet (A i)) ∧ (∀ i, MeasurableSet (B i)) ∧
      (∀ ω, ∃! i, ω ∈ A i) ∧ (∀ ω, ∃! i, ω ∈ B i) ∧
      (∀ i, μ.real (A i) = p i) ∧ (∀ i, μ.real (B i) = q i) ∧
      (∀ i, A i ⊆ B i ∨ B i ⊆ A i) ∧
      IsAlloc (fun _ => x) (fun i ω => x * (θ * (A i).indicator 1 ω + (1 - θ) * (B i).indicator 1 ω)) ∧
      ∀ i, rho μ w (fun ω => x * (θ * (A i).indicator 1 ω + (1 - θ) * (B i).indicator 1 ω)) =
        x * (θ * w (p i) + (1 - θ) * w (q i)) := by
  classical
  set A : Fin n → Set Ω := fun i => U ⁻¹' setA p q i
  set B : Fin n → Set Ω := fun i => U ⁻¹' setA q p i
  have mA : ∀ i, MeasurableSet (A i) := fun i =>
    hUm (measurableSet_Ico.union measurableSet_Ico)
  have mB : ∀ i, MeasurableSet (B i) := fun i =>
    hUm (measurableSet_Ico.union measurableSet_Ico)
  have uA : ∀ ω, ∃! i, ω ∈ A i := fun ω => setA_unique hp hq hp1 (hU01 ω)
  have uB : ∀ ω, ∃! i, ω ∈ B i := fun ω => setA_unique hq hp hq1 (hU01 ω)
  have pA : ∀ i, μ.real (A i) = p i := volume_setA hp hq hp1 hUm hlaw
  have pB : ∀ i, μ.real (B i) = q i := volume_setA hq hp hq1 hUm hlaw
  have nest : ∀ i, A i ⊆ B i ∨ B i ⊆ A i := by
    intro i
    rcases le_total (p i) (q i) with h | h
    · exact Or.inl (preimage_mono (setA_nested p q i h))
    · exact Or.inr (preimage_mono (setA_nested q p i h))
  -- sum of indicators of a partition is 1
  have sum1 : ∀ (E : Fin n → Set Ω), (∀ ω, ∃! i, ω ∈ E i) → ∀ ω, ∑ i, (E i).indicator (1 : Ω → ℝ) ω = 1 := by
    intro E hE ω
    obtain ⟨i, hi, hu⟩ := hE ω
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj; have : ω ∉ E j := fun h => hj (hu j h); simp [this]
    · simp
  refine ⟨A, B, mA, mB, uA, uB, pA, pB, nest, ⟨fun i => ?_, fun i ω => ?_, fun ω => ?_⟩, fun i => ?_⟩
  · exact measurable_const.mul ((measurable_const.mul (measurable_const.indicator (mA i))).add
      (measurable_const.mul (measurable_const.indicator (mB i))))
  · apply mul_nonneg hx
    apply add_nonneg
    · exact mul_nonneg hθ0 (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    · exact mul_nonneg (by linarith) (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  · simp only
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum1 A uA ω,
      sum1 B uB ω]
    ring
  · rcases nest i with h | h
    · -- A ⊆ B: levels x(1-θ) on B, x on A
      rw [rho_two_level (E1 := B i) (E2 := A i) (d1 := x * (1 - θ)) (d2 := x * θ) hw
        (mul_nonneg hx (by linarith)) (mul_nonneg hx hθ0)
        (fun ω hω => by simp [hω, h hω]; ring) (fun ω hB hA => by simp [hA, hB])
        (fun ω hB => by simp [hB, show ω ∉ A i from fun hA => hB (h hA)]) h, pA, pB]
      ring
    · rw [rho_two_level (E1 := A i) (E2 := B i) (d1 := x * θ) (d2 := x * (1 - θ)) hw
        (mul_nonneg hx hθ0) (mul_nonneg hx (by linarith))
        (fun ω hω => by simp [hω, h hω]; ring) (fun ω hA hB => by simp [hA, hB])
        (fun ω hA => by simp [hA, show ω ∉ B i from fun hB => hA (h hB)]) h, pA, pB]
      ring

/-- consequence: every two-point mixture of jackpot utility vectors lies in `UPS(x)` -/
theorem mixture_mem_UPS {U : Ω → ℝ} (hUm : Measurable U) (hU01 : ∀ ω, U ω ∈ Ico (0:ℝ) 1)
    (hlaw : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ.real (U ⁻¹' Ico a b) = b - a)
    {w : ℝ → ℝ} (hw : IsWeight w) {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hp1 : ∑ i, p i = 1)
    (hq1 : ∑ i, q i = 1) :
    (fun i => x * (θ * w (p i) + (1 - θ) * w (q i))) ∈ UPS μ w (fun _ => x) := by
  obtain ⟨A, B, -, -, -, -, -, -, -, hal, hu⟩ :=
    two_point hUm hU01 hlaw hw hx hθ0 hθ1 p q hp hq hp1 hq1
  exact ⟨_, hal, fun i => (hu i).symm⟩

end EqUpsMix

#print axioms EqUpsMix.two_point
#print axioms EqUpsMix.mixture_mem_UPS
