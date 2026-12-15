import RmMainReg

/-!
# rm:prud:deg — the regularised pair at degree `n` (rm.tex Lemma rmP:prud:reg), uniform grid

Same construction as `RmMain.regularise` (opus/rm_main, `n = 3`), with the two hypotheses of `Le3`
replaced by the hypotheses of rm.tex (Rhyp):
* `hmom` : `m_j(a) ≥ 0`, `j = 1,…,n-1` (moment differences about the grid origin `a`, in units of `w`);
* `hsl`  : `Π_F(t) ≤ Π_G(t)` at the grid levels `t = a + c w` (`Π(t) = E (x-t)_+^{n-1}`).
Conclusion: the regularised weights satisfy the integer-form hypotheses of `path_bound_n`
(moments `e = 1,…,n-1` and stop-loss of order `n-1` at the grid levels), with the same `ε`.
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudQ Finset RmMain

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmDeg

theorem pow_top_mono (e : ℕ) (he : 1 ≤ e) {Kp K : ℝ} (h0 : 0 ≤ Kp) (h : Kp ≤ K) :
    K * Kp ^ e ≤ Kp * K ^ e := by
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  have h1 : Kp ^ m ≤ K ^ m := pow_le_pow_left₀ h0 h m
  rw [pow_succ, pow_succ]
  have := mul_le_mul_of_nonneg_right h1 (mul_nonneg h0 (h0.trans h))
  nlinarith [this]

theorem hinge_top (m : ℕ) (hm : 1 ≤ m) {Kp d c : ℝ} (hKp : 0 ≤ Kp) (hd : 0 ≤ d) (hc : 0 ≤ c) :
    (Kp + d) * (max (Kp - c) 0) ^ m ≤ Kp * (max (Kp + d - c) 0) ^ m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rcases le_total (Kp - c) 0 with h | h
  · rw [max_eq_right h, zero_pow (Nat.succ_ne_zero _), mul_zero]
    exact mul_nonneg hKp (pow_nonneg (le_max_right _ _) _)
  · rw [max_eq_left h, max_eq_left (by linarith)]
    set s := Kp - c with hs
    have h1 : s ^ m' ≤ (s + d) ^ m' := pow_le_pow_left₀ h (by linarith) m'
    have e : Kp + d - c = s + d := by rw [hs]; ring
    rw [e, pow_succ, pow_succ]
    have h2 : (Kp + d) * s ≤ Kp * (s + d) := by nlinarith
    have h3 : 0 ≤ (s + d) ^ m' := pow_nonneg (by linarith) _
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith : 0 ≤ Kp + d) h), mul_le_mul_of_nonneg_right h2 h3]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {a w : ℝ}

set_option maxHeartbeats 1000000 in
theorem regularise_n {n : ℕ} (hn : 2 ≤ n) {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P)
    (hw : 0 < w) (hl : LawInv P ρ)
    (hm : MonoRM ρ) (hc : CashRM ρ) {X Y : Ω → ℝ} {Kp d i0 : ℕ} (hd : 1 ≤ d)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hXv : ∀ ω, ∃ i ≤ Kp, X ω = gz a w i) (hYv : ∀ ω, ∃ i ≤ Kp, Y ω = gz a w i)
    (hmom : ∀ e : ℕ, 1 ≤ e → e ≤ n - 1 →
      ∫ ω, ((X ω - a) / w) ^ e ∂P ≤ ∫ ω, ((Y ω - a) / w) ^ e ∂P)
    (hsl : ∀ c : ℕ, ∫ ω, (max ((X ω - a) / w - c) 0) ^ (n - 1) ∂P ≤
      ∫ ω, (max ((Y ω - a) / w - c) 0) ^ (n - 1) ∂P)
    (hi0 : i0 ≤ Kp) (hp0 : 0 < P.real (X ⁻¹' {gz a w i0}))
    (hθ : 0 < P.real (Y ⁻¹' {gz a w Kp})) :
    ∃ fh gh : ℕ → ℝ, (∀ i ≤ Kp + d, 0 ≤ fh i) ∧ (∀ i ≤ Kp + d, 0 ≤ gh i) ∧
      ∑ i ∈ range (Kp + d + 1), fh i = 1 ∧ ∑ i ∈ range (Kp + d + 1), gh i = 1 ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ n - 1 →
        0 ≤ ∑ i ∈ range (Kp + d + 1), (gh i - fh i) * (i : ℝ) ^ e) ∧
      (∀ k < Kp + d, 0 ≤ ∑ i ∈ range (Kp + d + 1), (gh i - fh i) * (max ((i:ℝ) - k) 0) ^ (n - 1)) ∧
      min (P.real (X ⁻¹' {gz a w i0})) (P.real (Y ⁻¹' {gz a w Kp}) * d / (2 * (Kp + d))) ≤
        fh (Kp + d) ∧
      min (P.real (X ⁻¹' {gz a w i0})) (P.real (Y ⁻¹' {gz a w Kp}) * d / (2 * (Kp + d))) ≤
        gh (Kp + d) ∧
      (∀ i ≤ Kp + d, min (P.real (X ⁻¹' {gz a w i0})) (P.real (Y ⁻¹' {gz a w Kp}) * d /
        (2 * (Kp + d))) / ((Kp + d : ℕ) + 1) ≤ gh i) ∧
      (∀ V, Realizes P a w (Kp + d) V fh → ρ X ≤ ρ V) ∧
      (∀ V, Realizes P a w (Kp + d) V gh → ρ V ≤ ρ Y + d * w) := by
  classical
  set K := Kp + d with hKdef
  set δ : ℝ := d * w with hδdef
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hδ : 0 < δ := by positivity
  have hKp : Kp < K := by omega
  set f : ℕ → ℝ := fun i => P.real (X ⁻¹' {gz a w i})
  set g : ℕ → ℝ := fun i => P.real (Y ⁻¹' {gz a w i})
  set Yd : Ω → ℝ := fun ω => Y ω + δ
  set g' : ℕ → ℝ := fun i => P.real (Yd ⁻¹' {gz a w i})
  have gz_add : ∀ i, gz a w i + δ = gz a w (i + d) := fun i => by
    simp only [gz, δ]; push_cast; ring
  have hXf : Realizes P a w K X f :=
    ⟨hXm, fun ω => by obtain ⟨i, hi, h⟩ := hXv ω; exact ⟨i, by omega, h⟩, fun _ _ => rfl⟩
  have hYg : Realizes P a w K Y g :=
    ⟨hYm, fun ω => by obtain ⟨i, hi, h⟩ := hYv ω; exact ⟨i, by omega, h⟩, fun _ _ => rfl⟩
  have hYd : Realizes P a w K Yd g' :=
    ⟨hYm.add_const _, fun ω => by
      obtain ⟨i, hi, h⟩ := hYv ω
      exact ⟨i + d, by omega, by simp only [Yd]; rw [h, gz_add]⟩, fun _ _ => rfl⟩
  set p0 := f i0
  set θ := g Kp
  have hfK : f K = 0 := by
    have he : X ⁻¹' {gz a w K} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨i, hi, hX⟩ := hXv ω
      rw [hX] at h
      have := gz_inj hw h
      omega
    simp only [f]; rw [he]; simp
  have hg'K : g' K = θ := by
    have he : Yd ⁻¹' {gz a w K} = Y ⁻¹' {gz a w Kp} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Yd]
      rw [show K = Kp + d from rfl, ← gz_add]
      constructor <;> intro h <;> linarith
    simp only [g', θ, g]; rw [he]
  have hf0 : ∀ i ≤ K, 0 ≤ f i := fun i hi => real_nonneg hXf hi
  have hg0 : ∀ i ≤ K, 0 ≤ g i := fun i hi => real_nonneg hYg hi
  have hg'0 : ∀ i ≤ K, 0 ≤ g' i := fun i hi => real_nonneg hYd hi
  have hfs := real_sum hw hXf
  have hgs := real_sum hw hYg
  have hg's := real_sum hw hYd
  have hθ1 : θ ≤ 1 := by
    rw [← hgs]
    exact single_le_sum (f := g) (fun i hi => hg0 i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
      (mem_range.2 (by omega))
  -- ε
  set ε := min p0 (θ * d / (2 * (Kp + d)))
  have hKd : (0:ℝ) < Kp + d := by positivity
  have hε0 : 0 < ε := lt_min hp0 (by positivity)
  have hεp : ε ≤ p0 := min_le_left _ _
  have hεθ : ε ≤ θ * d / (2 * (Kp + d)) := min_le_right _ _
  have h2εK : 2 * ε * (Kp + d) ≤ θ * d := by
    rw [le_div_iff₀ (by positivity)] at hεθ; linarith
  have h2εθ : 2 * ε ≤ θ := by
    have : θ * d ≤ θ * (Kp + d) := mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg Kp : (0:ℝ) ≤ Kp)]) hθ.le
    nlinarith
  have hKr : ((K : ℕ) : ℝ) = Kp + d := by simp only [K]; push_cast; ring
  have hK1 : (0:ℝ) < (K:ℝ) + 1 := by positivity
  -- the regularised weights
  set fh : ℕ → ℝ := fun i => f i + ε * (dl i K - dl i i0)
  set gh : ℕ → ℝ := fun i => g' i + ε * (1 / ((K:ℝ) + 1) - dl i K)
  have hi0K : i0 < K + 1 := by omega
  have hKK : K < K + 1 := Nat.lt_succ_self K
  have Lfh : ∀ φ : ℕ → ℝ, ∑ i ∈ range (K+1), fh i * φ i =
      ∑ i ∈ range (K+1), f i * φ i + ε * (φ K - φ i0) := by
    intro φ
    have e : ∀ i ∈ range (K+1), fh i * φ i = f i * φ i + ε * (φ i * dl i K) - ε * (φ i * dl i i0) :=
      fun i _ => by simp only [fh]; ring
    rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_mul_dl φ hKK, sum_mul_dl φ hi0K]; ring
  have Lgh : ∀ φ : ℕ → ℝ, ∑ i ∈ range (K+1), gh i * φ i =
      ∑ i ∈ range (K+1), g' i * φ i + ε / ((K:ℝ) + 1) * ∑ i ∈ range (K+1), φ i - ε * φ K := by
    intro φ
    have e : ∀ i ∈ range (K+1), gh i * φ i =
        g' i * φ i + ε / ((K:ℝ) + 1) * φ i - ε * (φ i * dl i K) :=
      fun i _ => by simp only [gh]; ring
    rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_mul_dl φ hKK]
  have hdlKi0 : dl K i0 = 0 := by simp only [dl]; rw [if_neg (by omega)]
  have hdlKK : dl K K = 1 := by simp [dl]
  -- non-negativity and the masses at the top
  have hfh0 : ∀ i ≤ K, 0 ≤ fh i := by
    intro i hi
    simp only [fh]
    by_cases h : i = i0
    · rw [h]
      have h1 : dl i0 K = 0 := by rw [dl_symm]; exact hdlKi0
      have h2 : dl i0 i0 = 1 := by simp [dl]
      rw [h1, h2]; linarith
    · have : dl i i0 = 0 := by simp only [dl]; rw [if_neg h]
      rw [this]; nlinarith [hf0 i hi, dl_nonneg i K]
  have hghmin : ∀ i ≤ K, ε / ((K:ℝ) + 1) ≤ gh i := by
    intro i hi
    simp only [gh]
    by_cases h : i = K
    · subst h; rw [hdlKK, hg'K]
      have : ε * (1 / ((K:ℝ) + 1) - 1) = ε / ((K:ℝ) + 1) - ε := by ring
      linarith
    · have : dl i K = 0 := by simp only [dl]; rw [if_neg h]
      rw [this]; have := hg'0 i hi
      have e : ε * (1 / ((K:ℝ) + 1) - 0) = ε / ((K:ℝ) + 1) := by ring
      linarith
  have hgh0 : ∀ i ≤ K, 0 ≤ gh i := fun i hi => le_trans (by positivity) (hghmin i hi)
  have hfhs : ∑ i ∈ range (K+1), fh i = 1 := by
    have := Lfh (fun _ => 1); simp only [mul_one] at this; rw [this, hfs]; ring
  have hghs : ∑ i ∈ range (K+1), gh i = 1 := by
    have := Lgh (fun _ => 1)
    simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at this
    rw [this, hg's]; push_cast; field_simp; ring
  have hfhK : ε ≤ fh K := by simp only [fh]; rw [hfK, hdlKK, hdlKi0]; linarith
  have hghK : ε ≤ gh K := by
    simp only [gh]; rw [hg'K, hdlKK]
    have : 0 ≤ ε * (1 / ((K:ℝ) + 1)) := by positivity
    nlinarith
  -- integrals as grid sums
  have IX : ∀ G : ℝ → ℝ, ∫ ω, G (X ω) ∂P = ∑ i ∈ range (K+1), f i * G (gz a w i) :=
    fun G => real_int hw hXf G
  have IY : ∀ G : ℝ → ℝ, ∫ ω, G (Y ω) ∂P = ∑ i ∈ range (K+1), g i * G (gz a w i) :=
    fun G => real_int hw hYg G
  have IYd : ∀ G : ℝ → ℝ, ∑ i ∈ range (K+1), g' i * G (gz a w i) =
      ∑ i ∈ range (K+1), g i * G (gz a w i + δ) := by
    intro G
    rw [← real_int hw hYd G, ← IY (fun y => G (y + δ))]
  -- one comparison lemma for monotone test functions
  have hga : ∀ i : ℕ, a ≤ gz a w i := fun i => by
    simp only [gz]; have : (0:ℝ) ≤ (i:ℝ) * w := by positivity
    linarith
  have hgi : ∀ i : ℕ, (gz a w i - a) / w = (i : ℝ) := fun i => by
    simp only [gz]; field_simp; ring
  have hkey : ∀ Φ : ℝ → ℝ, (∀ x y, a ≤ x → x ≤ y → Φ x ≤ Φ y) → (∀ x, a ≤ x → 0 ≤ Φ x) →
      ((K : ℝ) * Φ (gz a w Kp) ≤ (Kp : ℝ) * Φ (gz a w K)) →
      ∑ i ∈ range (K+1), f i * Φ (gz a w i) ≤ ∑ i ∈ range (K+1), g i * Φ (gz a w i) →
      0 ≤ ∑ i ∈ range (K+1), (gh i - fh i) * Φ (gz a w i) := by
    intro Φ hmo hnn htop hdom
    have e1 := Lfh (fun i => Φ (gz a w i))
    have e2 := Lgh (fun i => Φ (gz a w i))
    have e3 := IYd Φ
    have hs0 : ∀ i, 0 ≤ Φ (gz a w i) := fun i => hnn _ (hga i)
    have hshift : θ * (Φ (gz a w K) - Φ (gz a w Kp)) ≤
        ∑ i ∈ range (K+1), g i * (Φ (gz a w i + δ) - Φ (gz a w i)) := by
      have := single_le_sum (s := range (K+1))
        (f := fun i => g i * (Φ (gz a w i + δ) - Φ (gz a w i)))
        (fun i hi => mul_nonneg (hg0 i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
          (by linarith [hmo (gz a w i) (gz a w i + δ) (hga i) (by linarith)]))
        (mem_range.2 (by omega : Kp < K + 1))
      rwa [gz_add Kp] at this
    have e5 : ∑ i ∈ range (K+1), g i * (Φ (gz a w i + δ) - Φ (gz a w i)) =
        ∑ i ∈ range (K+1), g i * Φ (gz a w i + δ) - ∑ i ∈ range (K+1), g i * Φ (gz a w i) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    have hA0 := hs0 K
    have hB0 := hs0 Kp
    have hKpos : (0:ℝ) < K := by rw [hKr]; positivity
    have s1 : 2 * ε * (K : ℝ) * Φ (gz a w K) ≤ θ * d * Φ (gz a w K) :=
      mul_le_mul_of_nonneg_right (by rw [hKr]; exact h2εK) hA0
    have s2 : (d : ℝ) * Φ (gz a w K) ≤ (K : ℝ) * (Φ (gz a w K) - Φ (gz a w Kp)) := by
      rw [hKr] at htop ⊢; nlinarith
    have s3 : θ * ((d : ℝ) * Φ (gz a w K)) ≤ θ * ((K : ℝ) * (Φ (gz a w K) - Φ (gz a w Kp))) :=
      mul_le_mul_of_nonneg_left s2 hθ.le
    have s4 : 2 * ε * Φ (gz a w K) ≤ θ * (Φ (gz a w K) - Φ (gz a w Kp)) := by
      have h3 : (K : ℝ) * (2 * ε * Φ (gz a w K)) ≤ (K : ℝ) * (θ * (Φ (gz a w K) - Φ (gz a w Kp))) := by
        nlinarith [s1, s3]
      exact le_of_mul_le_mul_left h3 hKpos
    have e4 : 0 ≤ ε / ((K : ℝ) + 1) * ∑ i ∈ range (K+1), Φ (gz a w i) :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => hs0 i)
    have e9 : ∑ i ∈ range (K+1), (gh i - fh i) * Φ (gz a w i) =
        ∑ i ∈ range (K+1), gh i * Φ (gz a w i) - ∑ i ∈ range (K+1), fh i * Φ (gz a w i) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    have := mul_nonneg hε0.le (hs0 i0)
    rw [e9, e1, e2, e3]
    linarith
  -- moments
  have hM : ∀ e : ℕ, 1 ≤ e → e ≤ n - 1 →
      0 ≤ ∑ i ∈ range (K+1), (gh i - fh i) * (i : ℝ) ^ e := by
    intro e he1 he2
    have key := hkey (fun x => ((x - a) / w) ^ e)
      (fun x y hx hxy => pow_le_pow_left₀ (div_nonneg (by linarith) hw.le)
        (div_le_div_of_nonneg_right (by linarith) hw.le) e)
      (fun x hx => pow_nonneg (div_nonneg (by linarith) hw.le) _)
      (by
        show (K : ℝ) * ((gz a w Kp - a) / w) ^ e ≤ (Kp : ℝ) * ((gz a w K - a) / w) ^ e
        rw [hgi Kp, hgi K, hKr]
        exact pow_top_mono e he1 (Nat.cast_nonneg Kp) (by linarith))
      (by
        calc ∑ i ∈ range (K+1), f i * ((gz a w i - a) / w) ^ e
            = ∫ ω, ((X ω - a) / w) ^ e ∂P := (IX (fun x => ((x - a) / w) ^ e)).symm
          _ ≤ ∫ ω, ((Y ω - a) / w) ^ e ∂P := hmom e he1 he2
          _ = ∑ i ∈ range (K+1), g i * ((gz a w i - a) / w) ^ e := IY (fun x => ((x - a) / w) ^ e))
    simp only [hgi] at key
    exact key
  have hT : ∀ k < K, 0 ≤ ∑ i ∈ range (K+1), (gh i - fh i) * (max ((i:ℝ) - k) 0) ^ (n - 1) := by
    intro k hk
    have key := hkey (fun x => (max ((x - a) / w - k) 0) ^ (n - 1))
      (fun x y hx hxy => pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (by have := div_le_div_of_nonneg_right (by linarith : x - a ≤ y - a) hw.le; linarith) le_rfl) _)
      (fun x hx => pow_nonneg (le_max_right _ _) _)
      (by
        show (K : ℝ) * (max ((gz a w Kp - a) / w - k) 0) ^ (n - 1) ≤
          (Kp : ℝ) * (max ((gz a w K - a) / w - k) 0) ^ (n - 1)
        rw [hgi Kp, hgi K, hKr]
        have := hinge_top (n - 1) (by omega) (Kp := (Kp : ℝ)) (d := (d : ℝ)) (c := (k : ℝ))
          (Nat.cast_nonneg Kp) (Nat.cast_nonneg d) (Nat.cast_nonneg k)
        exact this)
      (by
        calc ∑ i ∈ range (K+1), f i * (max ((gz a w i - a) / w - k) 0) ^ (n - 1)
            = ∫ ω, (max ((X ω - a) / w - k) 0) ^ (n - 1) ∂P :=
              (IX (fun x => (max ((x - a) / w - k) 0) ^ (n - 1))).symm
          _ ≤ ∫ ω, (max ((Y ω - a) / w - k) 0) ^ (n - 1) ∂P := hsl k
          _ = ∑ i ∈ range (K+1), g i * (max ((gz a w i - a) / w - k) 0) ^ (n - 1) :=
              IY (fun x => (max ((x - a) / w - k) 0) ^ (n - 1)))
    simp only [hgi] at key
    exact key
  -- the two monotone comparisons
  have hA : ∀ V, Realizes P a w K V fh → ρ X ≤ ρ V := by
    intro V hV
    let μ : Fin (K+1) ⊕ Unit → ℝ := Sum.elim (fun i => f i - ε * dl i i0) (fun _ => ε)
    let b : Fin (K+1) ⊕ Unit → ℕ := Sum.elim (fun i => (i : ℕ)) (fun _ => i0)
    let c : Fin (K+1) ⊕ Unit → ℕ := Sum.elim (fun i => (i : ℕ)) (fun _ => K)
    have hμ0 : ∀ i, 0 ≤ μ i := by
      intro i
      rcases i with i | u
      · show 0 ≤ f i - ε * dl i i0
        by_cases h : (i : ℕ) = i0
        · rw [h]; simp only [dl, if_true]; linarith
        · simp only [dl]; rw [if_neg h]; linarith [hf0 i (Nat.lt_succ_iff.mp i.2)]
      · exact hε0.le
    have hμs : ∑ i, μ i = 1 := by
      rw [Fintype.sum_sum_type]
      simp only [μ, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
      rw [fin_sum (K+1) (fun i => f i - ε * dl i i0), sum_sub_distrib, hfs, ← mul_sum]
      have : ∑ i ∈ range (K+1), dl i i0 = 1 := by
        have := sum_mul_dl (fun _ => (1:ℝ)) hi0K; simpa using this
      rw [this]; ring
    have hmb : ∀ k ≤ K, marg μ b k = f k := by
      intro k hk
      simp only [marg]; rw [Fintype.sum_sum_type]
      simp only [μ, b, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
      rw [fin_sum (K+1) (fun i => (f i - ε * dl i i0) * dl i k), sum_mul_dl _ (Nat.lt_succ_of_le hk),
        dl_symm i0 k]; ring
    have hmc : ∀ k ≤ K, marg μ c k = fh k := by
      intro k hk
      simp only [marg]; rw [Fintype.sum_sum_type]
      simp only [μ, c, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
      rw [fin_sum (K+1) (fun i => (f i - ε * dl i i0) * dl i k), sum_mul_dl _ (Nat.lt_succ_of_le hk),
        dl_symm K k]; simp only [fh]; ring
    have : Nonempty (Fin (K+1) ⊕ Unit) := ⟨Sum.inr ()⟩
    exact mono_coupling ha hw hm hl μ hμ0 hμs b c
      (fun i => by rcases i with i | u; exacts [Nat.lt_succ_iff.mp i.2, show i0 ≤ K by omega])
      (fun i => by rcases i with i | u; exacts [Nat.lt_succ_iff.mp i.2, le_rfl])
      (fun i => by rcases i with i | u; exacts [le_rfl, show i0 ≤ K by omega])
      (real_congr hXf fun k hk => (hmb k hk).symm) (real_congr hV fun k hk => (hmc k hk).symm)
  have hB : ∀ V, Realizes P a w K V gh → ρ V ≤ ρ Y + d * w := by
    intro V hV
    let μ : Fin (K+1) ⊕ Fin (K+1) → ℝ :=
      Sum.elim (fun i => g' i - ε * dl i K) (fun _ => ε / ((K:ℝ) + 1))
    let b : Fin (K+1) ⊕ Fin (K+1) → ℕ := Sum.elim (fun i => (i : ℕ)) (fun j => (j : ℕ))
    let c : Fin (K+1) ⊕ Fin (K+1) → ℕ := Sum.elim (fun i => (i : ℕ)) (fun _ => K)
    have hμ0 : ∀ i, 0 ≤ μ i := by
      intro i
      rcases i with i | j
      · show 0 ≤ g' i - ε * dl i K
        by_cases h : (i : ℕ) = K
        · rw [h, hdlKK, hg'K]; linarith
        · simp only [dl]; rw [if_neg h]; linarith [hg'0 i (Nat.lt_succ_iff.mp i.2)]
      · show 0 ≤ ε / ((K:ℝ) + 1); positivity
    have hconst : ∑ _j : Fin (K+1), ε / ((K:ℝ) + 1) = ε := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
    have hμs : ∑ i, μ i = 1 := by
      rw [Fintype.sum_sum_type]
      simp only [μ, Sum.elim_inl, Sum.elim_inr]
      rw [fin_sum (K+1) (fun i => g' i - ε * dl i K), sum_sub_distrib, hg's, ← mul_sum, hconst]
      have : ∑ i ∈ range (K+1), dl i K = 1 := by
        have := sum_mul_dl (fun _ => (1:ℝ)) hKK; simpa using this
      rw [this]; ring
    have hmb : ∀ k ≤ K, marg μ b k = gh k := by
      intro k hk
      simp only [marg]; rw [Fintype.sum_sum_type]
      simp only [μ, b, Sum.elim_inl, Sum.elim_inr]
      rw [fin_sum (K+1) (fun i => (g' i - ε * dl i K) * dl i k), sum_mul_dl _ (Nat.lt_succ_of_le hk),
        fin_sum (K+1) (fun j => ε / ((K:ℝ) + 1) * dl j k), sum_mul_dl _ (Nat.lt_succ_of_le hk)]
      simp only [gh]; ring
    have hmc : ∀ k ≤ K, marg μ c k = g' k := by
      intro k hk
      simp only [marg]; rw [Fintype.sum_sum_type]
      simp only [μ, c, Sum.elim_inl, Sum.elim_inr]
      rw [fin_sum (K+1) (fun i => (g' i - ε * dl i K) * dl i k), sum_mul_dl _ (Nat.lt_succ_of_le hk),
        ← sum_mul, hconst, dl_symm K k]; ring
    have : Nonempty (Fin (K+1) ⊕ Fin (K+1)) := ⟨Sum.inr 0⟩
    have h1 := mono_coupling ha hw hm hl μ hμ0 hμs b c
      (fun i => by rcases i with i | j; exacts [Nat.lt_succ_iff.mp i.2, Nat.lt_succ_iff.mp j.2])
      (fun i => by rcases i with i | j; exacts [Nat.lt_succ_iff.mp i.2, le_rfl])
      (fun i => by rcases i with i | j; exacts [le_rfl, Nat.lt_succ_iff.mp j.2])
      (real_congr hV fun k hk => (hmb k hk).symm) (real_congr hYd fun k hk => (hmc k hk).symm)
    have h2 : ρ Yd = ρ Y + δ := hc Y (real_bdd hYg) δ
    rw [h2] at h1; exact h1
  refine ⟨fh, gh, hfh0, hgh0, hfhs, hghs, hM, hT, hfhK, hghK, ?_, hA, hB⟩
  intro i hi
  exact hghmin i hi

end RmDeg
end

#print axioms RmDeg.regularise_n
