/-
CREDIT result: Part D, Lemma 4.2 (pD:lem:transfer, "transfer")
Statement in words: Let w be a continuous weighting function (cavexity not assumed),
  lambda_1 >= ... >= lambda_n >= 0, 1 <= m <= n, and gamma(w) >= 1/(m+1).  Then
  H(lambda_1 w, ..., lambda_m w, lambda_{m+1} wbar, ..., lambda_n wbar) = h(lambda)
  (= H(lambda_1 w, ..., lambda_n w)), where H(f_1..f_n) = sup_{p in Delta_n} sum_i f_i(p_i).
Lean statement: `LPDEA.D42.transfer`.
Definitions and fidelity:
  * agents are `Fin n`; agent i (0-based) is among "the first m" iff `i.val < m`.
  * weighting function (partD.tex l.21): w nondecreasing on [0,1], w(0)=0, w(1)=1; plus continuity on
    [0,1].  Only monotonicity, w <= 1 (from w(1)=1) and continuity are used; w(0)=0 is a hypothesis
    for fidelity but unused.
  * `wbar` = pointwise inf of concave majorants on [0,1] (copied from D437_LemmaS.lean, where
    `wbar_isLeast` shows it is the smallest concave majorant, partD.tex l.22).
  * gamma(w) = max{p in [0,1] : w = wbar on [0,p]} (partD.tex l.22).  The hypothesis
    "gamma(w) >= 1/(m+1)" is stated literally: `IsGreatest {p ∈ [0,1] | w = wbar on [0,p]} γ` and
    `1/(m+1) <= γ`.
  * lambda: `Antitone λ` (lambda_1 >= ... >= lambda_n) and `0 <= λ i` (lambda_n >= 0).
  * Delta_n = {p : Fin n -> R | p >= 0, sum p = 1};  H(f) = sSup of {sum_i f_i(p_i) : p in Delta_n}
    (`Hval`).  The two sides are compared as real suprema (both sets are bounded above; shown).
Proof route: H12-note.tex l.1062-1071 (proof of Lemma transfer): moves of tau = min(gamma - p_k,
  p_i - gamma) from an envelope agent i > m above gamma to a top agent k <= m below gamma, which do not
  decrease the objective (w = wbar on [0,gamma], concavity of wbar with equal-length chords,
  lambda_k >= lambda_i), until either all i > m are <= gamma or all k <= m are >= gamma (then
  sum_{i>m} p_i <= 1 - m gamma <= gamma).  Formalised as a strong induction on the number of
  "bad" agents, run with the level c = 1/(m+1) in place of gamma (w = wbar on [0,c] since c <= gamma;
  1 - m c = c), which is the same argument.  Instead of a maximiser of F (note: "let p maximise F
  on the compact Delta_n") we transform an arbitrary p, so no attainment is needed.
  Difference in a detail: the note uses "wbar nondecreasing" in the chain; we use instead that w is
  nondecreasing (so the gain of agent k is >= 0), which is a hypothesis of the lemma.
Not covered: nothing.
-/
import Mathlib

namespace LPDEA.D42

open Set Finset

/-! ### Concave envelope (copied from D437_LemmaS.lean) -/
def IsConcMaj (w g : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Icc (0:ℝ) 1) g ∧ ∀ x ∈ Icc (0:ℝ) 1, w x ≤ g x

noncomputable def wbar (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf ((fun g : ℝ → ℝ => g x) '' {g | IsConcMaj w g})

lemma maj_nonempty (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1)) :
    ∃ g, IsConcMaj w g := by
  obtain ⟨x0, -, hx0⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hw
  exact ⟨fun _ => w x0, concaveOn_const _ (convex_Icc 0 1), fun x hx => hx0 hx⟩

lemma wbar_ge (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    w x ≤ wbar w x := by
  obtain ⟨g, hg⟩ := maj_nonempty w hw
  refine le_csInf ?_ ?_
  · exact ⟨g x, g, hg, rfl⟩
  rintro _ ⟨g', hg', rfl⟩
  exact hg'.2 x hx

lemma wbar_le (w g : ℝ → ℝ) (hg : IsConcMaj w g) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    wbar w x ≤ g x := by
  refine csInf_le ?_ ?_
  rotate_left
  · exact ⟨g, hg, rfl⟩
  refine ⟨w x, ?_⟩
  rintro _ ⟨g', hg', rfl⟩
  exact hg'.2 x hx

lemma wbar_concave (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1)) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (wbar w) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨g, hg⟩ := maj_nonempty w hw
  refine le_csInf ?_ ?_
  · exact ⟨g (a • x + b • y), g, hg, rfl⟩
  rintro _ ⟨g', hg', rfl⟩
  have h1 := wbar_le w g' hg' hx
  have h2 := wbar_le w g' hg' hy
  have h3 := hg'.1.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h3 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- Equal-length chords of a concave function: `φ(x+τ) - φ(x) ≥ φ(y+τ) - φ(y)` for `x ≤ y`. -/
lemma chord_mono (φ : ℝ → ℝ) (hφ : ConcaveOn ℝ (Icc (0:ℝ) 1) φ) (x y τ : ℝ) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hτ : 0 ≤ τ) (hy : y + τ ≤ 1) :
    φ (y + τ) - φ y ≤ φ (x + τ) - φ x := by
  set L := y + τ - x with hL
  rcases eq_or_lt_of_le (show 0 ≤ L by linarith) with hL0 | hLpos
  · have hτ0 : τ = 0 := by linarith
    have hxy' : x = y := by linarith
    subst hτ0; subst hxy'; simp
  · set t := τ / L with ht
    have ht0 : 0 ≤ t := div_nonneg hτ hLpos.le
    have ht1 : 0 ≤ 1 - t := by
      rw [ht, one_sub_div hLpos.ne']; exact div_nonneg (by linarith) hLpos.le
    have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx, by linarith⟩
    have hyI : y + τ ∈ Icc (0:ℝ) 1 := ⟨by linarith, hy⟩
    have e1 : (1 - t) * x + t * (y + τ) = x + τ := by rw [ht]; field_simp; ring
    have e2 : t * x + (1 - t) * (y + τ) = y := by rw [ht]; field_simp; ring
    have c1 := hφ.2 hxI hyI ht1 ht0 (by ring)
    have c2 := hφ.2 hxI hyI ht0 ht1 (by ring)
    simp only [smul_eq_mul] at c1 c2
    rw [e1] at c1; rw [e2] at c2
    linarith

/-- The simplex. -/
def Simplex (n : ℕ) : Set (Fin n → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- `H(f_1,…,f_n) = sup_{p ∈ Δ_n} Σ f_i(p_i)`. -/
noncomputable def Hval {n : ℕ} (f : Fin n → ℝ → ℝ) : ℝ :=
  sSup ((fun p => ∑ i, f i (p i)) '' Simplex n)

/-- **Lemma 4.2 (transfer).** -/
theorem transfer (n m : ℕ) (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1))
    (hmono : MonotoneOn w (Icc 0 1)) (hw0 : w 0 = 0) (hw1 : w 1 = 1)
    (lam : Fin n → ℝ) (hlam : Antitone lam) (hlam0 : ∀ i, 0 ≤ lam i)
    (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (γ : ℝ) (hγ : IsGreatest {p | p ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc 0 p, w x = wbar w x} γ)
    (hγm : 1 / ((m:ℝ) + 1) ≤ γ) :
    Hval (fun i : Fin n => fun x => if i.val < m then lam i * w x else lam i * wbar w x)
      = Hval (fun i : Fin n => fun x => lam i * w x) := by
  classical
  set c : ℝ := 1 / ((m:ℝ) + 1) with hc
  have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hcpos : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; linarith
  have hcm : 1 - (m:ℝ) * c = c := by rw [hc]; field_simp; ring
  -- w = wbar on [0,c]
  have hwc : ∀ x ∈ Icc (0:ℝ) c, w x = wbar w x := fun x hx =>
    hγ.1.2 x ⟨hx.1, le_trans hx.2 hγm⟩
  set φ : Fin n → ℝ → ℝ := fun i x => if i.val < m then lam i * w x else lam i * wbar w x
    with hφ
  set F : (Fin n → ℝ) → ℝ := fun p => ∑ i, φ i (p i) with hF
  set G : (Fin n → ℝ) → ℝ := fun p => ∑ i, lam i * w (p i) with hG
  have hpI : ∀ p ∈ Simplex n, ∀ j, p j ∈ Icc (0:ℝ) 1 := by
    intro p hp j
    refine ⟨hp.1 j, ?_⟩
    rw [← hp.2]
    exact Finset.single_le_sum (f := p) (fun i _ => hp.1 i) (Finset.mem_univ j)
  -- bad set
  let bad : (Fin n → ℝ) → Finset (Fin n) := fun p =>
    univ.filter (fun j => (¬ j.val < m ∧ c < p j) ∨ (j.val < m ∧ p j < c))
  -- main claim
  have main : ∀ N : ℕ, ∀ p ∈ Simplex n, (bad p).card = N → ∃ q ∈ Simplex n, F p ≤ G q := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro p hp hN
    by_cases hA : ∀ i : Fin n, ¬ i.val < m → p i ≤ c
    · refine ⟨p, hp, le_of_eq ?_⟩
      simp only [hF, hG, hφ]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i.val < m
      · simp [hi]
      · simp only [hi, ite_false]
        rw [hwc (p i) ⟨hp.1 i, hA i hi⟩]
    · push Not at hA
      obtain ⟨i, hi, hpi⟩ := hA
      replace hi : ¬ i.val < m := not_lt.mpr hi
      by_cases hB : ∀ k : Fin n, k.val < m → c ≤ p k
      · exfalso
        have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun j : Fin n => j.val < m) p
        have hcard : (univ.filter (fun j : Fin n => j.val < m)).card = m := by
          rw [Fin.card_filter_val_lt]; exact min_eq_right hmn
        have hlow : (m:ℝ) * c ≤ ∑ j ∈ univ.filter (fun j : Fin n => j.val < m), p j := by
          have := Finset.card_nsmul_le_sum (univ.filter (fun j : Fin n => j.val < m)) p c
            (fun k hk => hB k (Finset.mem_filter.mp hk).2)
          rw [hcard, nsmul_eq_mul] at this; exact this
        have hup : p i ≤ ∑ j ∈ univ.filter (fun j : Fin n => ¬ j.val < m), p j :=
          Finset.single_le_sum (f := p) (fun j _ => hp.1 j) (Finset.mem_filter.mpr ⟨mem_univ _, hi⟩)
        rw [hp.2] at hsplit
        linarith
      · push Not at hB
        obtain ⟨k, hk, hpk⟩ := hB
        have hik : i ≠ k := fun e => hi (e ▸ hk)
        set τ := min (c - p k) (p i - c) with hτ
        have hτpos : 0 < τ := lt_min (by linarith) (by linarith)
        set p' : Fin n → ℝ := fun j => p j + (if j = k then τ else 0) - (if j = i then τ else 0)
          with hp'
        have hp'k : p' k = p k + τ := by simp [hp', hik.symm]
        have hp'i : p' i = p i - τ := by simp [hp', hik]
        have hp'j : ∀ j, j ≠ i → j ≠ k → p' j = p j := by
          intro j h1 h2; simp [hp', h1, h2]
        have hτ1 : τ ≤ c - p k := min_le_left _ _
        have hτ2 : τ ≤ p i - c := min_le_right _ _
        have hp'S : p' ∈ Simplex n := by
          refine ⟨fun j => ?_, ?_⟩
          · by_cases h1 : j = i
            · rw [h1, hp'i]; linarith
            · by_cases h2 : j = k
              · rw [h2, hp'k]; linarith [hp.1 k]
              · rw [hp'j j h1 h2]; exact hp.1 j
          · simp only [hp', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true, hp.2]; ring
        -- objective does not decrease
        have hFle : F p ≤ F p' := by
          have hdiff : F p' - F p = (φ k (p' k) - φ k (p k)) + (φ i (p' i) - φ i (p i)) := by
            simp only [hF, ← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_add k i hik.symm]
            · intro j _ hj; rw [hp'j j hj.2 hj.1]; ring
            · simp
            · simp
          have hφk : φ k (p' k) - φ k (p k) = lam k * (w (p k + τ) - w (p k)) := by
            simp only [hφ, hk, ite_true, hp'k]; ring
          have hφi : φ i (p' i) - φ i (p i) = -(lam i * (wbar w (p i) - wbar w (p i - τ))) := by
            simp only [hφ, hi, ite_false, hp'i]; ring
          have hpkI := hpI p hp k
          have hpiI := hpI p hp i
          -- gain of k equals the wbar gain (both points ≤ c)
          have hgk : w (p k + τ) - w (p k) = wbar w (p k + τ) - wbar w (p k) := by
            rw [hwc (p k) ⟨hpkI.1, by linarith⟩, hwc (p k + τ) ⟨by linarith [hpkI.1], by linarith⟩]
          have hch := chord_mono (wbar w) (wbar_concave w hw) (p k) (p i - τ) τ hpkI.1
            (by linarith) hτpos.le (by linarith [hpiI.2])
          rw [sub_add_cancel] at hch
          have hgk0 : 0 ≤ w (p k + τ) - w (p k) := by
            have := hmono ⟨hpkI.1, by linarith [hpkI.2]⟩ ⟨by linarith [hpkI.1], by linarith⟩
              (show p k ≤ p k + τ by linarith)
            linarith
          have hlki : lam i ≤ lam k := by
            apply hlam
            show k ≤ i
            rw [Fin.le_def]; omega
          have e1 : lam i * (w (p k + τ) - w (p k)) ≤ lam k * (w (p k + τ) - w (p k)) :=
            mul_le_mul_of_nonneg_right hlki hgk0
          have e2 : lam i * (wbar w (p i) - wbar w (p i - τ)) ≤ lam i * (w (p k + τ) - w (p k)) :=
            mul_le_mul_of_nonneg_left (by rw [hgk]; exact hch) (hlam0 i)
          linarith
        -- bad set strictly decreases
        have hsub : bad p' ⊂ bad p := by
          rw [Finset.ssubset_iff_of_subset]
          · by_cases hcase : τ = c - p k
            · refine ⟨k, ?_, ?_⟩
              · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]; right; exact ⟨hk, hpk⟩
              · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and]
                refine ⟨fun h => absurd hk h, fun _ => ?_⟩
                rw [hp'k, hcase]; linarith
            · have hcase2 : τ = p i - c := by
                rcases min_choice (c - p k) (p i - c) with h | h
                · exact absurd h hcase
                · exact h
              refine ⟨i, ?_, ?_⟩
              · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]; left; exact ⟨hi, hpi⟩
              · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and]
                refine ⟨fun _ => ?_, fun h => absurd h hi⟩
                rw [hp'i, hcase2]; linarith
          · intro j hj
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_cases h1 : j = i
            · subst h1; rw [hp'i] at hj
              rcases hj with h | h
              · left; exact ⟨h.1, by linarith [h.2]⟩
              · exact absurd h.1 hi
            · by_cases h2 : j = k
              · subst h2; rw [hp'k] at hj
                rcases hj with h | h
                · exact absurd hk h.1
                · right; exact ⟨h.1, by linarith [h.2]⟩
              · rwa [hp'j j h1 h2] at hj
        have hlt : (bad p').card < N := hN ▸ Finset.card_lt_card hsub
        obtain ⟨q, hq, hFq⟩ := ih _ hlt p' hp'S rfl
        exact ⟨q, hq, le_trans hFle hFq⟩
  -- bounds
  have hGbdd : BddAbove ((fun p => ∑ i, lam i * w (p i)) '' Simplex n) := by
    refine ⟨∑ i, lam i, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    apply Finset.sum_le_sum; intro i _
    have hle1 : w (p i) ≤ 1 := by
      rw [← hw1]; exact hmono (hpI p hp i) ⟨zero_le_one, le_rfl⟩ (hpI p hp i).2
    nlinarith [hlam0 i]
  have hFle : ∀ p ∈ Simplex n, F p ≤ Hval (fun i : Fin n => fun x => lam i * w x) := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := main _ p hp rfl
    exact le_trans hpq (le_csSup hGbdd ⟨q, hq, rfl⟩)
  have hne : (Simplex n).Nonempty := by
    have hn : 0 < n := lt_of_lt_of_le (by omega) hmn
    refine ⟨fun j => if j = ⟨0, hn⟩ then 1 else 0, fun j => by show (0:ℝ) ≤ (if j = ⟨0, hn⟩ then 1 else 0); split_ifs <;> norm_num, ?_⟩
    simp
  have hFbdd : BddAbove ((fun p => ∑ i, φ i (p i)) '' Simplex n) := by
    refine ⟨Hval (fun i : Fin n => fun x => lam i * w x), ?_⟩
    rintro _ ⟨p, hp, rfl⟩; exact hFle p hp
  apply le_antisymm
  · apply csSup_le (hne.image _)
    rintro _ ⟨p, hp, rfl⟩; exact hFle p hp
  · apply csSup_le (hne.image _)
    rintro _ ⟨p, hp, rfl⟩
    refine le_trans ?_ (le_csSup hFbdd ⟨p, hp, rfl⟩)
    apply Finset.sum_le_sum; intro i _
    by_cases h : (i:ℕ) < m
    · simp [hφ, h]
    · simp only [hφ, h, ite_false]
      exact mul_le_mul_of_nonneg_left (wbar_ge w hw (hpI p hp i)) (hlam0 i)

end LPDEA.D42

#print axioms LPDEA.D42.transfer
