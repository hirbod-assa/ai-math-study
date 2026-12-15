/-
CREDIT result: Part C, Lemma 3.28 (pC:lem:A, "Lemma A")
Statement in words: if J is an open interval, g : J -> R is nondecreasing, q, q0 in (0,1) and
  g((1-q)a + q b) = (1-q0) g(a) + q0 g(b) for all a <= b in J, then g is affine on J, and q = q0
  if g is non-constant.
Lean statement: LPC.LemmaA.lemmaA
  (supporting lemmas: step1, step2, patch, affOn_of_margin).
Definitions and fidelity:
  * "J open interval" (partC.tex l.300) is encoded as `IsOpen J` and `J.OrdConnected` (an open
    order-connected subset of R, i.e. any open interval, bounded or not, or the empty set, for
    which the statement is trivial).
  * g : J -> R is encoded as g : R -> R with all hypotheses and conclusions restricted to J
    (values off J are irrelevant); "nondecreasing" = `MonotoneOn g J`.
  * The functional equation is the hypothesis `hfe`, verbatim (for all a <= b in J).
  * "g affine on J" = exists kappa rho, g x = kappa + rho x for all x in J.
    "g non-constant" = exists x, y in J with g x <> g y.
  * The hypothesis q0 in (0,1) is kept (paper hypothesis) but is not used by the proof; the Lean
    theorem is therefore slightly stronger than stated.
Proof route: follows the note PROOF/H10team/W1/H10-note.tex l.1253-1268 (Lemma A, Steps 1-4):
  step1 = Step 1 (three instances of the equation give the midpoint identity, with the explicit
  s = x - q^2 delta, t = s + delta, delta = (y-x)/(2q(1-q)));
  step2 = Step 2 (dyadic induction plus monotone squeeze, |error| <= (g d - g c)/2^j);
  patch + affOn_of_margin = Step 3 (cover [alpha,beta] by N overlapping intervals of length
  2(beta-alpha)/N <= delta0 q(1-q)); lemmaA then extends to all of J through two fixed points
  x0 < x1 (the note's "exhausting J"), and proves Step 4 (rho (b-a)(q-q0) = 0).
Not covered: nothing; the full statement of Lemma 3.28 is proved (FULL).
-/
import Mathlib

namespace LPC.LemmaA

open Set

/-- Functional equation of Lemma A on `J`. -/
def FE (J : Set ℝ) (g : ℝ → ℝ) (q q0 : ℝ) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, a ≤ b → g ((1 - q) * a + q * b) = (1 - q0) * g a + q0 * g b

/-- `g` agrees with an affine function on `[a,b]`. -/
def AffOn (g : ℝ → ℝ) (a b : ℝ) : Prop := ∃ κ ρ : ℝ, ∀ x ∈ Icc a b, g x = κ + ρ * x

/-- Step 1 of the note: local midpoint affinity. -/
theorem step1 {J : Set ℝ} (hJc : J.OrdConnected) {g : ℝ → ℝ} {q q0 : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) (hfe : FE J g q q0) {x y : ℝ} (hxy : x < y)
    (hs : x - q ^ 2 * ((y - x) / (2 * q * (1 - q))) ∈ J)
    (ht : x - q ^ 2 * ((y - x) / (2 * q * (1 - q))) + (y - x) / (2 * q * (1 - q)) ∈ J) :
    g ((x + y) / 2) = (g x + g y) / 2 := by
  obtain ⟨hq0, hq1⟩ := hq
  set δ := (y - x) / (2 * q * (1 - q)) with hδ
  set s := x - q ^ 2 * δ with hsdef
  set t := s + δ with htdef
  have h1q : 0 < 1 - q := by linarith
  have hden : 0 < 2 * q * (1 - q) := by positivity
  have hδpos : 0 < δ := div_pos (by linarith) hden
  have hyx : y - x = 2 * q * (1 - q) * δ := by
    rw [hδ]; field_simp
  set mm := (1 - q) * s + q * t with hmm
  have hst : s ≤ t := by rw [htdef]; linarith
  have hsm : s ≤ mm := by rw [hmm, htdef]; nlinarith
  have hmt : mm ≤ t := by rw [hmm, htdef]; nlinarith
  have hmJ : mm ∈ J := hJc.out hs ht ⟨hsm, hmt⟩
  have e1 := hfe s hs t ht hst
  have e2 := hfe s hs mm hmJ hsm
  have e3 := hfe mm hmJ t ht hmt
  have hx' : (1 - q) * s + q * mm = x := by
    rw [hmm, htdef, hsdef]; ring
  have hy' : (1 - q) * mm + q * t = y := by
    rw [hmm, htdef, hsdef]; nlinarith [hyx]
  have hmid : mm = (x + y) / 2 := by
    rw [hmm, htdef, hsdef]; nlinarith [hyx]
  rw [hx'] at e2
  rw [hy'] at e3
  rw [← hmid]
  rw [← hmm] at e1
  linarith

/-- Step 2 of the note: midpoint affinity on `[c,d]` plus monotonicity gives affinity. -/
theorem step2 {g : ℝ → ℝ} {c d : ℝ} (hcd : c < d) (hmono : MonotoneOn g (Icc c d))
    (hmid : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, x < y → g ((x + y) / 2) = (g x + g y) / 2) :
    AffOn g c d := by
  have hdc : 0 < d - c := by linarith
  -- dyadic points
  have dy : ∀ j : ℕ, ∀ k : ℕ, k ≤ 2 ^ j →
      g (c + (k / 2 ^ j : ℝ) * (d - c)) = g c + (k / 2 ^ j : ℝ) * (g d - g c) := by
    intro j
    induction j with
    | zero =>
      intro k hk
      interval_cases k <;> simp
    | succ j ih =>
      intro k hk
      obtain ⟨k', rfl | rfl⟩ := Nat.even_or_odd' k
      · have hk' : k' ≤ 2 ^ j := by rw [pow_succ] at hk; omega
        have := ih k' hk'
        have e : ((2 * k' : ℕ) : ℝ) / 2 ^ (j + 1) = (k' : ℝ) / 2 ^ j := by
          push_cast; rw [pow_succ]; field_simp
        rw [e]; exact this
      · have hk' : k' + 1 ≤ 2 ^ j := by rw [pow_succ] at hk; omega
        have h1 := ih k' (by omega)
        have h2 := ih (k' + 1) hk'
        have hp : (0 : ℝ) < 2 ^ j := by positivity
        have hxI : c + (k' / 2 ^ j : ℝ) * (d - c) ∈ Icc c d := by
          constructor
          · have : (0 : ℝ) ≤ k' / 2 ^ j := by positivity
            nlinarith
          · have : (k' : ℝ) / 2 ^ j ≤ 1 := by
              rw [div_le_one hp]; exact_mod_cast (by omega : k' ≤ 2 ^ j)
            nlinarith
        have hyI : c + (((k' + 1 : ℕ) : ℝ) / 2 ^ j) * (d - c) ∈ Icc c d := by
          constructor
          · have : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) / 2 ^ j := by positivity
            nlinarith
          · have : ((k' + 1 : ℕ) : ℝ) / 2 ^ j ≤ 1 := by
              rw [div_le_one hp]; exact_mod_cast hk'
            nlinarith
        have hlt : c + (k' / 2 ^ j : ℝ) * (d - c) < c + (((k' + 1 : ℕ) : ℝ) / 2 ^ j) * (d - c) := by
          have : (k' : ℝ) / 2 ^ j < ((k' + 1 : ℕ) : ℝ) / 2 ^ j := by
            apply div_lt_div_of_pos_right _ hp; push_cast; linarith
          nlinarith
        have hm := hmid _ hxI _ hyI hlt
        have e : c + (((2 * k' + 1 : ℕ) : ℝ) / 2 ^ (j + 1)) * (d - c) =
            (c + (k' / 2 ^ j : ℝ) * (d - c) + (c + (((k' + 1 : ℕ) : ℝ) / 2 ^ j) * (d - c))) / 2 := by
          push_cast; rw [pow_succ]; field_simp; ring
        rw [e, hm, h1, h2]; push_cast; rw [pow_succ]; field_simp; ring
  -- squeeze
  have key : ∀ r ∈ Icc (0 : ℝ) 1, g (c + r * (d - c)) = g c + r * (g d - g c) := by
    intro r ⟨hr0, hr1⟩
    have hΔ : 0 ≤ g d - g c := by
      have := hmono ⟨le_refl c, hcd.le⟩ ⟨hcd.le, le_refl d⟩ hcd.le; linarith
    rcases eq_or_lt_of_le hr1 with rfl | hr1'
    · simp
    have hrI : c + r * (d - c) ∈ Icc c d := ⟨by nlinarith, by nlinarith⟩
    have bound : ∀ j : ℕ, |g (c + r * (d - c)) - (g c + r * (g d - g c))| ≤ (g d - g c) / 2 ^ j := by
      intro j
      have hp : (0 : ℝ) < 2 ^ j := by positivity
      set k := ⌊r * 2 ^ j⌋₊ with hk
      have hk1 : (k : ℝ) ≤ r * 2 ^ j := Nat.floor_le (by positivity)
      have hk2 : r * 2 ^ j < k + 1 := Nat.lt_floor_add_one _
      have hkle : k + 1 ≤ 2 ^ j := by
        have : (k : ℝ) < 2 ^ j := by nlinarith
        have : k < 2 ^ j := by exact_mod_cast this
        omega
      have lo := dy j k (by omega)
      have hi := dy j (k + 1) hkle
      have hkr : (k : ℝ) / 2 ^ j ≤ r := by rw [div_le_iff₀ hp]; linarith
      have hrk : r ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ j := by
        rw [le_div_iff₀ hp]; push_cast; linarith
      have hloI : c + ((k : ℝ) / 2 ^ j) * (d - c) ∈ Icc c d := by
        constructor
        · have : (0 : ℝ) ≤ k / 2 ^ j := by positivity
          nlinarith
        · nlinarith
      have hhiI : c + (((k + 1 : ℕ) : ℝ) / 2 ^ j) * (d - c) ∈ Icc c d := by
        constructor
        · have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ j := by positivity
          nlinarith
        · have : ((k + 1 : ℕ) : ℝ) / 2 ^ j ≤ 1 := by
            rw [div_le_one hp]; exact_mod_cast hkle
          nlinarith
      have m1 := hmono hloI hrI (by nlinarith)
      have m2 := hmono hrI hhiI (by nlinarith)
      rw [lo] at m1; rw [hi] at m2
      have w1 : ((k + 1 : ℕ) : ℝ) / 2 ^ j - r ≤ 1 / 2 ^ j := by
        rw [div_sub' (ne_of_gt hp), div_le_div_iff_of_pos_right hp]; push_cast; linarith
      have w2 : r - (k : ℝ) / 2 ^ j ≤ 1 / 2 ^ j := by
        rw [sub_div' (ne_of_gt hp), div_le_div_iff_of_pos_right hp]; linarith
      rw [abs_le]
      constructor
      · have : (r - (k : ℝ) / 2 ^ j) * (g d - g c) ≤ 1 / 2 ^ j * (g d - g c) :=
          mul_le_mul_of_nonneg_right w2 hΔ
        have e : (g d - g c) / 2 ^ j = 1 / 2 ^ j * (g d - g c) := by ring
        rw [e]; nlinarith
      · have : (((k + 1 : ℕ) : ℝ) / 2 ^ j - r) * (g d - g c) ≤ 1 / 2 ^ j * (g d - g c) :=
          mul_le_mul_of_nonneg_right w1 hΔ
        have e : (g d - g c) / 2 ^ j = 1 / 2 ^ j * (g d - g c) := by ring
        rw [e]; nlinarith
    by_contra hne
    have hpos : 0 < |g (c + r * (d - c)) - (g c + r * (g d - g c))| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((g d - g c) / |g (c + r * (d - c)) - (g c + r * (g d - g c))|)
      (by norm_num : (1 : ℝ) < 2)
    have hb := bound j
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    rw [div_lt_iff₀ hpos] at hj
    rw [le_div_iff₀ hp] at hb
    nlinarith
  refine ⟨g c - (g d - g c) / (d - c) * c, (g d - g c) / (d - c), fun x hx => ?_⟩
  have hr : (x - c) / (d - c) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith [hx.1]) hdc.le
    · rw [div_le_one hdc]; linarith [hx.2]
  have := key _ hr
  have e : c + (x - c) / (d - c) * (d - c) = x := by field_simp; ring
  rw [e] at this
  rw [this]; field_simp; ring

/-- Patching two overlapping affine pieces. -/
theorem patch {g : ℝ → ℝ} {a b c d : ℝ} (hac : a ≤ c) (hcb : c < b) (hbd : b ≤ d)
    (h1 : AffOn g a b) (h2 : AffOn g c d) : AffOn g a d := by
  obtain ⟨κ1, ρ1, e1⟩ := h1
  obtain ⟨κ2, ρ2, e2⟩ := h2
  have c1 := e1 c ⟨hac, hcb.le⟩
  have c2 := e2 c ⟨le_refl c, hcb.le.trans hbd⟩
  have b1 := e1 b ⟨hac.trans hcb.le, le_refl b⟩
  have b2 := e2 b ⟨hcb.le, hbd⟩
  have hρ : ρ1 = ρ2 := by
    have : (ρ1 - ρ2) * (b - c) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h (by linarith)
  have hκ : κ1 = κ2 := by rw [hρ] at c1; linarith
  refine ⟨κ1, ρ1, fun x hx => ?_⟩
  rcases le_or_gt x b with h | h
  · exact e1 x ⟨hx.1, h⟩
  · rw [hκ, hρ]; exact e2 x ⟨by linarith, hx.2⟩

/-- Steps 1-3: affinity on a compact subinterval with a margin inside `J`. -/
theorem affOn_of_margin {J : Set ℝ} (hJc : J.OrdConnected) {g : ℝ → ℝ} {q q0 : ℝ}
    (hg : MonotoneOn g J) (hq : q ∈ Ioo (0 : ℝ) 1) (hfe : FE J g q q0)
    {α β δ0 : ℝ} (hαβ : α < β) (hδ0 : 0 < δ0) (hm1 : α - δ0 ∈ J) (hm2 : β + δ0 ∈ J) :
    AffOn g α β := by
  obtain ⟨hq0, hq1⟩ := hq
  have hsub : Icc (α - δ0) (β + δ0) ⊆ J := hJc.out hm1 hm2
  set L := δ0 * (q * (1 - q)) with hL
  have hqq : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hLpos : 0 < L := mul_pos hδ0 hqq
  -- short subintervals are affine
  have short : ∀ c d, α ≤ c → c < d → d ≤ β → d - c ≤ L → AffOn g c d := by
    intro c d hαc hcd hdβ hlen
    apply step2 hcd (hg.mono (fun z hz => hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    intro x hx y hy hxy
    have hden : 0 < 2 * q * (1 - q) := by nlinarith
    set δ := (y - x) / (2 * q * (1 - q)) with hδ
    have hδpos : 0 < δ := div_pos (by linarith) hden
    have hδle : δ ≤ δ0 / 2 := by
      rw [hδ, div_le_iff₀ hden]
      nlinarith [hx.1, hy.2]
    have hq2 : q ^ 2 ≤ 1 := by nlinarith
    apply step1 hJc ⟨hq0, hq1⟩ hfe hxy
    · apply hsub; constructor
      · nlinarith [hx.1]
      · nlinarith [hx.2]
    · apply hsub; constructor
      · nlinarith [hx.1]
      · nlinarith [hx.2]
  -- cover
  set N : ℕ := ⌈2 * (β - α) / L⌉₊ + 2 with hN
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set h := (β - α) / N with hh
  have hhpos : 0 < h := div_pos (by linarith) hNpos
  have h2h : 2 * h ≤ L := by
    have hc : 2 * (β - α) / L ≤ N := by
      have := Nat.le_ceil (2 * (β - α) / L)
      have : (⌈2 * (β - α) / L⌉₊ : ℝ) ≤ N := by rw [hN]; push_cast; linarith
      linarith
    rw [div_le_iff₀ hLpos] at hc
    rw [hh, ← mul_div_assoc, div_le_iff₀ hNpos]; nlinarith
  have hNh : (N : ℝ) * h = β - α := by rw [hh]; field_simp
  have ind : ∀ k : ℕ, 2 ≤ k → k ≤ N → AffOn g α (α + k * h) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h2N
      apply short
      · exact le_refl _
      · push_cast; linarith
      · have : (2 : ℝ) ≤ N := by exact_mod_cast h2N
        push_cast; nlinarith
      · push_cast; linarith
    | succ k hk ih =>
      intro hkN
      have hk1 : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hkN
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have A := ih (by omega)
      have B : AffOn g (α + ((k : ℝ) - 1) * h) (α + ((k : ℝ) + 1) * h) := by
        apply short
        · nlinarith
        · nlinarith
        · nlinarith
        · nlinarith
      have := patch (a := α) (b := α + k * h) (c := α + ((k : ℝ) - 1) * h)
        (d := α + ((k : ℝ) + 1) * h) (by nlinarith) (by nlinarith) (by nlinarith) A B
      push_cast; exact this
  have := ind N hN2 le_rfl
  rw [hNh] at this
  simpa using this

/-- **Lemma A (CREDIT Part C, Lemma 3.28).** -/
theorem lemmaA {J : Set ℝ} (hJo : IsOpen J) (hJc : J.OrdConnected) {g : ℝ → ℝ} {q q0 : ℝ}
    (hg : MonotoneOn g J) (hq : q ∈ Ioo (0 : ℝ) 1) (_hq0 : q0 ∈ Ioo (0 : ℝ) 1)
    (hfe : ∀ a ∈ J, ∀ b ∈ J, a ≤ b → g ((1 - q) * a + q * b) = (1 - q0) * g a + q0 * g b) :
    (∃ κ ρ : ℝ, ∀ x ∈ J, g x = κ + ρ * x) ∧
      ((∃ x ∈ J, ∃ y ∈ J, g x ≠ g y) → q = q0) := by
  have hfe' : FE J g q q0 := hfe
  -- margin lemma for a point of an open set
  have margin : ∀ z ∈ J, ∃ ε > 0, Icc (z - ε) (z + ε) ⊆ J := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJo z hz
    refine ⟨ε / 2, by linarith, fun w hw => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hw.1, hw.2]
  have haff : ∃ κ ρ : ℝ, ∀ x ∈ J, g x = κ + ρ * x := by
    rcases J.eq_empty_or_nonempty with hJe | ⟨x0, hx0⟩
    · exact ⟨0, 0, by simp [hJe]⟩
    obtain ⟨ε, hε, hεJ⟩ := margin x0 hx0
    set x1 := x0 + ε with hx1
    have hx1J : x1 ∈ J := hεJ ⟨by linarith, le_refl _⟩
    have hx01 : x0 < x1 := by linarith
    refine ⟨g x0 - (g x1 - g x0) / (x1 - x0) * x0, (g x1 - g x0) / (x1 - x0), fun x hx => ?_⟩
    set α := min x x0 with hαd
    set β := max x x1 with hβd
    have hαJ : α ∈ J := by
      rcases min_choice x x0 with h | h <;> rw [hαd, h] <;> assumption
    have hβJ : β ∈ J := by
      rcases max_choice x x1 with h | h <;> rw [hβd, h] <;> assumption
    have hαβ : α < β := lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hx01 (le_max_right _ _))
    obtain ⟨εa, hεa, hεaJ⟩ := margin α hαJ
    obtain ⟨εb, hεb, hεbJ⟩ := margin β hβJ
    have hmin := lt_min hεa hεb
    have hA := affOn_of_margin hJc hg hq hfe' hαβ hmin
      (hεaJ ⟨by linarith [min_le_left εa εb], by linarith [min_le_left εa εb]⟩)
      (hεbJ ⟨by linarith [min_le_right εa εb], by linarith [min_le_right εa εb]⟩)
    obtain ⟨κ, ρ, e⟩ := hA
    have e0 := e x0 ⟨min_le_right _ _, le_trans hx01.le (le_max_right _ _)⟩
    have e1 := e x1 ⟨le_trans (min_le_right _ _) hx01.le, le_max_right _ _⟩
    have ex := e x ⟨min_le_left _ _, le_max_left _ _⟩
    have hρ : (g x1 - g x0) / (x1 - x0) = ρ := by
      rw [e0, e1, div_eq_iff (by linarith)]; ring
    rw [hρ, ex, e0]; ring
  refine ⟨haff, ?_⟩
  rintro ⟨x, hx, y, hy, hxy⟩
  obtain ⟨κ, ρ, e⟩ := haff
  have hρ : ρ ≠ 0 := by
    intro h0; apply hxy; rw [e x hx, e y hy, h0]; ring
  have hne : x ≠ y := fun h => hxy (h ▸ rfl)
  set a := min x y with had
  set b := max x y with hbd
  have haJ : a ∈ J := by rcases min_choice x y with h | h <;> rw [had, h] <;> assumption
  have hbJ : b ∈ J := by rcases max_choice x y with h | h <;> rw [hbd, h] <;> assumption
  have hab : a < b := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [a, b, min_eq_left h.le, max_eq_right h.le, h]
    · simp [a, b, min_eq_right h.le, max_eq_left h.le, h]
  have hmJ : (1 - q) * a + q * b ∈ J := by
    apply hJc.out haJ hbJ; obtain ⟨h0, h1⟩ := hq; constructor <;> nlinarith
  have := hfe a haJ b hbJ hab.le
  rw [e _ hmJ, e a haJ, e b hbJ] at this
  have h2 : ρ * (b - a) * (q - q0) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h hρ
    · exact absurd h (by linarith)
  · linarith

end LPC.LemmaA

#print axioms LPC.LemmaA.lemmaA
