import RmMainPath

/-!
# The regularised pair (rm.tex Lemma rmP:prud:three:reg), on a uniform grid

`X, Y` take values in `gz a w 0..Kp` (`M = gz Kp` the top atom of `Y`, mass `θ > 0`; `x0 = gz i0` an
atom of `X`, mass `p0 > 0`), `X ≤_3 Y` (stop-loss form).  With `δ = d w`, `K = Kp + d`,
`ε = min p0 (θ d / (2(Kp + d)))` (this is `min{F(f1), θδ/(2(D+δ))}` of rm.tex, any atom of `F` may
play the role of `f1`), and `ν` uniform on the grid `gz a w 0..K`:
`F̂ = F - ε δ_{x0} + ε δ_{M+δ}`, `Ĝ = G^{+δ} - ε δ_{M+δ} + ε ν`.  `regularise` proves
`F ≤_st F̂` (hence `ρ(X) ≤ ρ(F̂)`), `Ĝ ≤_st G^{+δ}` (hence `ρ(Ĝ) ≤ ρ(Y) + δ`), `F̂ ⪯ Ĝ` (integer
form on the grid), `F̂(M+δ), Ĝ(M+δ) ≥ ε` and `Ĝ ≥ ε/(K+1)` at every grid point.
-/

open MeasureTheory Set Filter RmPrudP2 RmPrudQ Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace RmMain

theorem reg_core {θ ε δ D M t a : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (h2 : 2 * ε ≤ θ)
    (h3 : 2 * ε * (D + δ) ≤ θ * δ) (hMa : M - a = D) (ht : a ≤ t) :
    0 ≤ θ * ((max (M + δ - t) 0) ^ 2 - (max (M - t) 0) ^ 2) - 2 * ε * (max (M + δ - t) 0) ^ 2 := by
  have hθ : 0 ≤ θ := by linarith
  rcases le_total (M + δ) t with h | h
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp
  · rcases le_total M t with h' | h'
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      nlinarith [sq_nonneg (M + δ - t)]
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      set v := M - t
      have hv0 : 0 ≤ v := by simp only [v]; linarith
      have hvD : v ≤ D := by simp only [v]; linarith
      have e : M + δ - t = v + δ := by simp only [v]; ring
      rw [e]
      have a1 : 2 * ε * (v + δ) * (v + δ) ≤ 2 * ε * (v + δ) * (D + δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have a2 : 2 * ε * (D + δ) * (v + δ) ≤ θ * δ * (v + δ) :=
        mul_le_mul_of_nonneg_right h3 (by linarith)
      have a3 : θ * δ * (v + δ) ≤ θ * δ * (2 * v + δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hθ hδ.le)
      nlinarith

theorem sum_mul_dl (F : ℕ → ℝ) {n k : ℕ} (hk : k < n) : ∑ j ∈ range n, F j * dl j k = F k := by
  rw [sum_ind_eq, if_pos hk]

theorem dl_symm (i k : ℕ) : dl i k = dl k i := by
  simp only [dl]; split_ifs <;> first | rfl | omega

theorem dl_nonneg (i k : ℕ) : 0 ≤ dl i k := by simp only [dl]; split_ifs <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {a w : ℝ}

set_option maxHeartbeats 1000000 in
theorem regularise {ρ : (Ω → ℝ) → ℝ} (ha : EqAtomless.Atomless P) (hw : 0 < w) (hl : LawInv P ρ)
    (hm : MonoRM ρ) (hc : CashRM ρ) {X Y : Ω → ℝ} {Kp d i0 : ℕ} (hd : 1 ≤ d)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hXv : ∀ ω, ∃ i ≤ Kp, X ω = gz a w i) (hYv : ∀ ω, ∃ i ≤ Kp, Y ω = gz a w i)
    (hle : Le3 P X Y) (hi0 : i0 ≤ Kp) (hp0 : 0 < P.real (X ⁻¹' {gz a w i0}))
    (hθ : 0 < P.real (Y ⁻¹' {gz a w Kp})) :
    ∃ fh gh : ℕ → ℝ, (∀ i ≤ Kp + d, 0 ≤ fh i) ∧ (∀ i ≤ Kp + d, 0 ≤ gh i) ∧
      ∑ i ∈ range (Kp + d + 1), fh i = 1 ∧ ∑ i ∈ range (Kp + d + 1), gh i = 1 ∧
      0 ≤ ∑ i ∈ range (Kp + d + 1), (gh i - fh i) * i ∧
      (∀ k < Kp + d, 0 ≤ ∑ i ∈ range (Kp + d + 1), (gh i - fh i) * (max ((i:ℝ) - k) 0) ^ 2) ∧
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
  -- the integer form of F̂ ⪯ Ĝ
  have hS1 : 0 ≤ ∑ i ∈ range (K+1), (gh i - fh i) * i := by
    have hmean : ∑ i ∈ range (K+1), f i * gz a w i ≤ ∑ i ∈ range (K+1), g i * gz a w i := by
      have h1 := IX (fun x => x)
      have h2 := IY (fun x => x)
      have h3 := hle.1
      linarith
    have e1 := Lfh (fun i => gz a w i)
    have e2 := Lgh (fun i => gz a w i)
    have e3 := IYd (fun x => x)
    have e4 : ∑ i ∈ range (K+1), g i * (gz a w i + δ) =
        ∑ i ∈ range (K+1), g i * gz a w i + δ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hgs, one_mul]
    have e5 : ((K:ℝ) + 1) * a ≤ ∑ i ∈ range (K+1), gz a w i := by
      have := sum_le_sum (s := range (K+1)) (f := fun _ => a) (g := fun i => gz a w i)
        (fun i _ => by have := gz_le (a := a) hw (Nat.zero_le i); simpa [gz] using this)
      simpa using this
    have e6 : a ≤ gz a w i0 := by
      simp only [gz]; have : (0:ℝ) ≤ (i0:ℝ) * w := by positivity
      linarith
    have e7 : gz a w K = a + K * w := rfl
    have e8 : ε / ((K:ℝ) + 1) * ∑ i ∈ range (K+1), gz a w i ≥ ε * a := by
      have : ε / ((K:ℝ) + 1) * (((K:ℝ) + 1) * a) = ε * a := by field_simp
      rw [← this]; exact mul_le_mul_of_nonneg_left e5 (by positivity)
    have hdiff : 0 ≤ ∑ i ∈ range (K+1), (gh i - fh i) * gz a w i := by
      have e9 : ∑ i ∈ range (K+1), (gh i - fh i) * gz a w i =
          ∑ i ∈ range (K+1), gh i * gz a w i - ∑ i ∈ range (K+1), fh i * gz a w i := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [e9, e1, e2, e3, e4]
      have h2εKw : 2 * ε * K * w ≤ δ := by
        rw [hKr]; simp only [δ]
        have := mul_le_mul_of_nonneg_right h2εK hw.le
        have t1 := mul_le_mul_of_nonneg_right hθ1 (by positivity : (0:ℝ) ≤ d * w)
        linarith
      have e7' : ε * gz a w K = ε * a + ε * K * w := by rw [e7]; ring
      linarith [mul_le_mul_of_nonneg_left e6 hε0.le]
    have e10 : ∑ i ∈ range (K+1), (gh i - fh i) * gz a w i =
        w * ∑ i ∈ range (K+1), (gh i - fh i) * i := by
      have : ∑ i ∈ range (K+1), (gh i - fh i) * gz a w i =
          a * ∑ i ∈ range (K+1), (gh i - fh i) + w * ∑ i ∈ range (K+1), (gh i - fh i) * i := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by simp only [gz]; ring
      rw [this, sum_sub_distrib, hghs, hfhs]; ring
    rw [e10] at hdiff
    by_contra hneg; push Not at hneg
    have := mul_neg_of_pos_of_neg hw hneg
    linarith
  have hS2 : ∀ k < K, 0 ≤ ∑ i ∈ range (K+1), (gh i - fh i) * (max ((i:ℝ) - k) 0) ^ 2 := by
    intro k hk
    set t := gz a w k
    have hat : a ≤ t := by
      simp only [t, gz]; have : (0:ℝ) ≤ (k:ℝ) * w := by positivity
      linarith
    set s : ℝ → ℝ := fun x => (max (x - t) 0) ^ 2
    have hsm : ∀ x y, x ≤ y → s x ≤ s y := fun x y hxy =>
      pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
    have hsl : ∑ i ∈ range (K+1), f i * s (gz a w i) ≤ ∑ i ∈ range (K+1), g i * s (gz a w i) := by
      have h1 := IX (fun x => (max (x - t) 0) ^ 2)
      have h2 := IY (fun x => (max (x - t) 0) ^ 2)
      have h3 := hle.2 t
      rw [h1, h2] at h3
      exact h3
    have hshift : θ * (s (gz a w K) - s (gz a w Kp)) ≤
        ∑ i ∈ range (K+1), g i * (s (gz a w i + δ) - s (gz a w i)) := by
      have := single_le_sum (s := range (K+1)) (f := fun i => g i * (s (gz a w i + δ) - s (gz a w i)))
        (fun i hi => mul_nonneg (hg0 i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
          (by linarith [hsm (gz a w i) (gz a w i + δ) (by linarith)])) (mem_range.2 (by omega : Kp < K + 1))
      rwa [gz_add Kp] at this
    have e1 := Lfh (fun i => s (gz a w i))
    have e2 := Lgh (fun i => s (gz a w i))
    have e3 := IYd s
    have hs0 : ∀ x, 0 ≤ s x := fun x => sq_nonneg _
    have e4 : 0 ≤ ε / ((K:ℝ) + 1) * ∑ i ∈ range (K+1), s (gz a w i) :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => hs0 _)
    have e5 : ∑ i ∈ range (K+1), g i * (s (gz a w i + δ) - s (gz a w i)) =
        ∑ i ∈ range (K+1), g i * s (gz a w i + δ) - ∑ i ∈ range (K+1), g i * s (gz a w i) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    have hcore := reg_core (θ := θ) (ε := ε) (δ := δ) (D := Kp * w) (M := gz a w Kp) (t := t) (a := a)
      hδ hε0.le h2εθ (by
        have : 2 * ε * (Kp + d) * w ≤ θ * d * w := mul_le_mul_of_nonneg_right h2εK hw.le
        simp only [δ]; nlinarith) (by simp only [gz]; ring) hat
    have e6 : gz a w Kp + δ = gz a w K := gz_add Kp
    rw [e6] at hcore
    have hcore' : 0 ≤ θ * (s (gz a w K) - s (gz a w Kp)) - 2 * ε * s (gz a w K) := hcore
    have hdiff : 0 ≤ ∑ i ∈ range (K+1), (gh i - fh i) * s (gz a w i) := by
      have e9 : ∑ i ∈ range (K+1), (gh i - fh i) * s (gz a w i) =
          ∑ i ∈ range (K+1), gh i * s (gz a w i) - ∑ i ∈ range (K+1), fh i * s (gz a w i) := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [e9, e1, e2, e3]
      have := mul_nonneg hε0.le (hs0 (gz a w i0))
      linarith
    have e10 : ∀ i : ℕ, s (gz a w i) = w ^ 2 * (max ((i:ℝ) - k) 0) ^ 2 := by
      intro i
      simp only [s, t, gz]
      have : a + i * w - (a + k * w) = w * ((i:ℝ) - k) := by ring
      rw [this]
      rcases le_total 0 ((i:ℝ) - k) with h | h
      · rw [max_eq_left (mul_nonneg hw.le h), max_eq_left h]; ring
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hw.le h), max_eq_right h]; ring
    have e11 : ∑ i ∈ range (K+1), (gh i - fh i) * s (gz a w i) =
        w ^ 2 * ∑ i ∈ range (K+1), (gh i - fh i) * (max ((i:ℝ) - k) 0) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [e10]; ring
    rw [e11] at hdiff
    by_contra hneg; push Not at hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0:ℝ) < w ^ 2) hneg
    linarith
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
  refine ⟨fh, gh, hfh0, hgh0, hfhs, hghs, hS1, hS2, hfhK, hghK, ?_, hA, hB⟩
  intro i hi
  exact hghmin i hi

end RmMain
end

#print axioms RmMain.regularise
