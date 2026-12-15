import FanBridge

/-!
# Superadditivity on the cells from the extreme rays (the bridge of the proof)

`nonneg_of_rays` : let `G : Pt n → ℝ` be additive on every cell (`G (a+b) = G a + G b` for `a, b`
in a common cell) and positively homogeneous.  If `G ≥ 0` at every generator of an extreme ray of
a cell (`KerLine`), then `G ≥ 0` on all of `K`.

This is the step "on a cell F is linear, hence it suffices to show F ≥ 0 at every generator of
an extreme ray" of the proof of `amb:thm:suff`; it is proved here directly (no Minkowski theorem):
a point that is not a ray generator is written as a positive combination of two points of the same
cell with strictly more vanishing forms.
-/

set_option linter.all false

open Classical

namespace FanO

variable {n : ℕ}

noncomputable instance : Fintype (Form n) := Fintype.ofFinite _

/-- number of forms not vanishing at `p` -/
noncomputable def nnz (p : Pt n) : ℕ := (Finset.univ.filter (fun f : Form n => f.val p ≠ 0)).card

/-- the `ℓ¹`-type functional of a sign choice -/
noncomputable def ell (σ : Form n → Bool) (q : Pt n) : ℝ :=
  ∑ i : Fin n, (sgn (σ (.x i)) * q.1 i + sgn (σ (.y i)) * q.2 i)

lemma ell_add (σ : Form n → Bool) (a b : Pt n) : ell σ (a + b) = ell σ a + ell σ b := by
  unfold ell; rw [← Finset.sum_add_distrib]; congr 1; ext i; simp; ring

lemma ell_smul (σ : Form n → Bool) (t : ℝ) (a : Pt n) : ell σ (t • a) = t * ell σ a := by
  unfold ell; rw [Finset.mul_sum]; congr 1; ext i; simp; ring

lemma ell_nonneg_terms {σ : Form n → Bool} {q : Pt n} (hq : ∀ f, 0 ≤ sgn (σ f) * f.val q) (i : Fin n) :
    0 ≤ sgn (σ (.x i)) * q.1 i ∧ 0 ≤ sgn (σ (.y i)) * q.2 i :=
  ⟨hq (.x i), hq (.y i)⟩

lemma ell_eq_zero {σ : Form n → Bool} {q : Pt n} (hq : ∀ f, 0 ≤ sgn (σ f) * f.val q)
    (h0 : ell σ q = 0) : q = 0 := by
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ sgn (σ (.x i)) * q.1 i + sgn (σ (.y i)) * q.2 i :=
    fun i _ => add_nonneg (hq (.x i)) (hq (.y i))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h0
  ext i
  · have a := hq (.x i); have b := hq (.y i)
    have := hz i (Finset.mem_univ _)
    simp only [Form.val] at a b
    have e : sgn (σ (.x i)) * q.1 i = 0 := by linarith
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (sgn_ne _)
    · simpa using h
  · have a := hq (.x i); have b := hq (.y i)
    have := hz i (Finset.mem_univ _)
    simp only [Form.val] at a b
    have e : sgn (σ (.y i)) * q.2 i = 0 := by linarith
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (sgn_ne _)
    · simpa using h

lemma sigmaOf_K {p : Pt n} (hK : inK p) (i : ℕ) (h : i + 1 < n) :
    sigmaOf p (.dx i h) = true ∧ sigmaOf p (.dy i h) = true := by
  rw [inK_iff] at hK
  simp [sigmaOf, (hK i h).1, (hK i h).2]

/-- sign-compatible points are in `K` -/
lemma inK_of_signs {p q : Pt n} (hK : inK p) (hq : ∀ f, 0 ≤ sgn (sigmaOf p f) * f.val q) : inK q := by
  rw [inK_iff]
  intro i h
  have a := hq (.dx i h); have b := hq (.dy i h)
  rw [(sigmaOf_K hK i h).1] at a; rw [(sigmaOf_K hK i h).2] at b
  simp [sgn] at a b
  exact ⟨a, b⟩

/-- moving from `p` along `d` until the first form vanishes -/
lemma exit_point {p d : Pt n} (hK : inK p) (hd : ∀ f : Form n, f.val p = 0 → f.val d = 0)
    (hell : ell (sigmaOf p) d = 0) (hd0 : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ p + t • d ∈ cell (sigmaOf p) ∧ nnz (p + t • d) < nnz p := by
  set σ := sigmaOf p with hσ
  have hp := mem_cell_sigmaOf hK
  -- blocking forms
  set B := Finset.univ.filter (fun f : Form n => f.val p ≠ 0 ∧ sgn (σ f) * f.val d < 0) with hB
  have hBne : B.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hdc : ∀ f, 0 ≤ sgn (σ f) * f.val d := by
      intro f
      by_cases h0 : f.val p = 0
      · rw [hd f h0]; simp
      · by_contra hlt
        push Not at hlt
        have : f ∈ B := by simp [hB, h0, hlt]
        rw [hne] at this; simp at this
    exact hd0 (ell_eq_zero hdc hell)
  let ratio : Form n → ℝ := fun f => (sgn (σ f) * f.val p) / (-(sgn (σ f) * f.val d))
  obtain ⟨f0, hf0, hmin⟩ := B.exists_min_image ratio hBne
  have hf0' := (Finset.mem_filter.1 hf0).2
  have pos_p : ∀ f, f.val p ≠ 0 → 0 < sgn (σ f) * f.val p := by
    intro f hf
    have := hp.2 f
    rcases this.lt_or_eq with h | h
    · exact h
    · exfalso; rcases mul_eq_zero.1 h.symm with h' | h'
      · exact sgn_ne _ h'
      · exact hf h'
  refine ⟨ratio f0, div_pos (pos_p f0 hf0'.1) (by linarith [hf0'.2]), ?_, ?_⟩
  · have hq : ∀ f, 0 ≤ sgn (σ f) * f.val (p + ratio f0 • d) := by
      intro f
      rw [val_add, val_smul]
      by_cases h0 : f.val p = 0
      · rw [h0, hd f h0]; simp
      · by_cases hneg : sgn (σ f) * f.val d < 0
        · have hfB : f ∈ B := by simp [hB, h0, hneg]
          have hle := hmin f hfB
          have hpf := pos_p f h0
          have : ratio f0 * (-(sgn (σ f) * f.val d)) ≤ sgn (σ f) * f.val p := by
            have := (le_div_iff₀ (by linarith : (0:ℝ) < -(sgn (σ f) * f.val d))).1 hle
            linarith
          nlinarith
        · push Not at hneg
          have hpf := pos_p f h0
          have hr : 0 ≤ ratio f0 := (div_pos (pos_p f0 hf0'.1) (by linarith [hf0'.2])).le
          nlinarith
    exact ⟨inK_of_signs hK hq, hq⟩
  · unfold nnz
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨f0, ?_, ?_⟩
      · simp [hf0'.1]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [val_add, val_smul]
        have hden : -(sgn (σ f0) * f0.val d) ≠ 0 := by linarith [hf0'.2]
        have hr : ratio f0 * (sgn (σ f0) * f0.val d) = -(sgn (σ f0) * f0.val p) := by
          simp only [ratio]
          rw [div_mul_eq_mul_div, div_eq_iff hden]; ring
        have e : sgn (σ f0) * (f0.val p + ratio f0 * f0.val d) = 0 := by
          have h2 : sgn (σ f0) * (f0.val p + ratio f0 * f0.val d) =
              sgn (σ f0) * f0.val p + ratio f0 * (sgn (σ f0) * f0.val d) := by ring
          rw [h2, hr]; ring
        rcases mul_eq_zero.1 e with h | h
        · exact absurd h (sgn_ne _)
        · exact h
    · intro f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hf h0
      apply hf
      rw [val_add, val_smul, h0, hd f h0]; ring

/-- **cell decomposition**: nonnegativity at the ray generators gives nonnegativity on `K` -/
theorem nonneg_of_rays (G : Pt n → ℝ)
    (hadd : ∀ (σ : Form n → Bool) (a b : Pt n), a ∈ cell σ → b ∈ cell σ → G (a + b) = G a + G b)
    (hhom : ∀ (t : ℝ) (a : Pt n), 0 ≤ t → G (t • a) = t * G a)
    (hray : ∀ p : Pt n, KerLine p → 0 ≤ G p) :
    ∀ p : Pt n, inK p → 0 ≤ G p := by
  suffices H : ∀ m, ∀ p : Pt n, nnz p = m → inK p → 0 ≤ G p from fun p hp => H _ p rfl hp
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p hm hK
  by_cases hp0 : p = 0
  · have := hhom 0 0 le_rfl
    rw [zero_smul, zero_mul] at this
    rw [hp0, this]
  by_cases hkl : KerLine p
  · exact hray p hkl
  -- a second direction
  have : ∃ d0 : Pt n, (∀ f : Form n, f.val p = 0 → f.val d0 = 0) ∧ ¬ ∃ t : ℝ, d0 = t • p := by
    by_contra hc
    push Not at hc
    exact hkl ⟨hK, hp0, fun d hd => hc d hd⟩
  obtain ⟨d0, hd0, hnot⟩ := this
  set σ := sigmaOf p with hσ
  have hp := mem_cell_sigmaOf hK
  have hellp : 0 < ell σ p := by
    rcases (Finset.sum_nonneg (fun i _ => add_nonneg (hp.2 (.x i)) (hp.2 (.y i))) :
      (0:ℝ) ≤ ell σ p).lt_or_eq with h | h
    · exact h
    · exact absurd (ell_eq_zero hp.2 h.symm) hp0
  set d := d0 - (ell σ d0 / ell σ p) • p with hd
  have hdv : ∀ f : Form n, f.val p = 0 → f.val d = 0 := by
    intro f hf
    rw [hd, sub_eq_add_neg, val_add, val_neg, val_smul, hd0 f hf, hf]; ring
  have hdl : ell σ d = 0 := by
    rw [hd, sub_eq_add_neg, ell_add, ← neg_smul, ell_smul]; field_simp; ring
  have hd0' : d ≠ 0 := by
    intro h
    apply hnot
    refine ⟨ell σ d0 / ell σ p, ?_⟩
    rw [hd, sub_eq_zero] at h
    exact h
  obtain ⟨t1, ht1, hq1, hn1⟩ := exit_point hK hdv hdl hd0'
  have hdv' : ∀ f : Form n, f.val p = 0 → f.val (-d) = 0 := by
    intro f hf; rw [val_neg, hdv f hf]; simp
  have hdl' : ell σ (-d) = 0 := by
    rw [show -d = (-1 : ℝ) • d by simp, ell_smul, hdl]; ring
  obtain ⟨t2, ht2, hq2, hn2⟩ := exit_point hK hdv' hdl' (neg_ne_zero.2 hd0')
  have g1 := ih _ (hm ▸ hn1) _ rfl hq1.1
  have g2 := ih _ (hm ▸ hn2) _ rfl hq2.1
  have key : (t1 + t2) • p = t2 • (p + t1 • d) + t1 • (p + t2 • -d) := by
    ext i <;> simp <;> ring
  have e := congrArg G key
  rw [hhom _ _ (by linarith), hadd σ _ _ (cell_smul hq1 ht2.le) (cell_smul hq2 ht1.le),
    hhom _ _ ht2.le, hhom _ _ ht1.le] at e
  have : 0 ≤ (t1 + t2) * G p := by rw [e]; positivity
  have hpos : 0 < t1 + t2 := by linarith
  exact le_of_mul_le_mul_left (by linarith [this] : (t1 + t2) * 0 ≤ (t1 + t2) * G p) hpos

end FanO
