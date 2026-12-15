/-
eq:ups:RA2 (Proposition "bound for two agents sharing a random total"), APPROACH/claims/eq.tex
l.318; proof APPROACH/proofs/eq.tex, "Proof of Proposition eq:ups:RA2".

(RA2): `sup_{0≤Y≤Z} [ρ_f(Y) + ρ_g(Z-Y)] ≤ ∫_0^1 (f □ g)(P(Z > s)) ds`,
`(f □ g)(s) = sup {f(a) + g(b) : a + b ≤ s}` (a, b ≥ 0: they are probabilities).
(a) RA2 holds for every generalised weighting `f` and every continuous concave `g` with `g(0) = 0`.
(b) RA2 fails for `f = g = w_T`: `P(Z=1) = 1/3`, `P(Z=1/2) = 2/3`; left side `≥ 9/10`, right side `1/2`.

Lean: `boxConv f g s = sSup (boxSet f g s)`; `IsGenW f` = bounded Borel on [0,1] with `f 0 = 0`;
`g` concave on `[0,1]` with `g 0 = 0` (continuity of `g` is not needed: stronger than the claim).
(a) holds on every probability space; (b) uses an atomless space (three events of probability 1/3)
and the allocation of the proof: both agents get 1/2 on `{Z = 1}`, `{Z = 1/2}` is split into two
events of probability 1/3, on each of which one agent gets 1/2.

Proof of (a): agent `Y` at the bottom `[0, Y)` (exact), `Z - Y` on `[Y, Z)` (coverage
`P(Y ≤ s < Z)`, majorisation `StackBlock.block_major`); the two coverages add to `P(Z > s)`.
-/
import StackCore
import EqUpsWT

open MeasureTheory Set Filter EqBase StackMajor StackBlock StackCore

namespace EqUpsRA2Full

/-- the scores `f(a) + g(b)`, `a, b ≥ 0`, `a + b ≤ s` -/
def boxSet (f g : ℝ → ℝ) (s : ℝ) : Set ℝ :=
  {v | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ s ∧ v = f a + g b}

/-- `(f □ g)(s) = sup {f(a) + g(b) : a + b ≤ s}` -/
noncomputable def boxConv (f g : ℝ → ℝ) (s : ℝ) : ℝ := sSup (boxSet f g s)

section box
variable {f g : ℝ → ℝ} {Cf Cg : ℝ}
  (hCf : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ Cf) (hCg : ∀ x ∈ Icc (0:ℝ) 1, |g x| ≤ Cg)
include hCf hCg

lemma boxSet_bdd {s : ℝ} (hs : s ≤ 1) : BddAbove (boxSet f g s) := by
  refine ⟨Cf + Cg, ?_⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have h1 := (le_abs_self _).trans (hCf a ⟨ha, by linarith⟩)
  have h2 := (le_abs_self _).trans (hCg b ⟨hb, by linarith⟩)
  linarith

lemma le_boxConv {s a b : ℝ} (hs : s ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ s) :
    f a + g b ≤ boxConv f g s :=
  le_csSup (boxSet_bdd hCf hCg hs) ⟨a, b, ha, hb, hab, rfl⟩

lemma boxConv_mono (hf0 : f 0 = 0) (hg0 : g 0 = 0) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s')
    (hs' : s' ≤ 1) : boxConv f g s ≤ boxConv f g s' :=
  csSup_le_csSup (boxSet_bdd hCf hCg hs') ⟨0, 0, 0, le_rfl, le_rfl, by simpa using hs, by simp [hf0, hg0]⟩
    (by rintro _ ⟨a, b, ha, hb, hab, rfl⟩; exact ⟨a, b, ha, hb, hab.trans hss, rfl⟩)

lemma boxConv_abs (hf0 : f 0 = 0) (hg0 : g 0 = 0) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    |boxConv f g s| ≤ Cf + Cg := by
  have hlow : 0 ≤ boxConv f g s := by
    have := le_boxConv hCf hCg hs.2 le_rfl le_rfl (by linarith [hs.1] : (0:ℝ) + 0 ≤ s)
    simpa [hf0, hg0] using this
  rw [abs_of_nonneg hlow]
  exact csSup_le ⟨0, 0, 0, le_rfl, le_rfl, by linarith [hs.1], by simp [hf0, hg0]⟩
    (by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have h1 := (le_abs_self _).trans (hCf a ⟨ha, by linarith [hs.2]⟩)
      have h2 := (le_abs_self _).trans (hCg b ⟨hb, by linarith [hs.2]⟩)
      linarith)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma box_surv_antitone (hf0 : f 0 = 0) (hg0 : g 0 = 0) (Z : Ω → ℝ) :
    Antitone fun s => boxConv f g (surv μ Z s) :=
  fun _ _ h => boxConv_mono hCf hCg hf0 hg0 (surv_nonneg _) (surv_antitone Z h) (surv_le_one _)

lemma box_surv_integrable (hf0 : f 0 = 0) (hg0 : g 0 = 0) (Z : Ω → ℝ) :
    Integrable (fun s => boxConv f g (surv μ Z s)) lev :=
  Integrable.of_bound (box_surv_antitone hCf hCg hf0 hg0 Z).measurable.aestronglyMeasurable (Cf + Cg)
    (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs]; exact boxConv_abs hCf hCg hf0 hg0 (surv_mem s))

end box

section prob
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- (a) RA2 for one allocation -/
theorem RA2_alloc {f g : ℝ → ℝ} (hf : IsGenW f) (hg : ConcaveOn ℝ (Icc 0 1) g) (hg0 : g 0 = 0)
    {Z Y : Ω → ℝ} (hZ : Measurable Z) (hY : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hYZ : ∀ ω, Y ω ≤ Z ω) (hZ1 : ∀ ω, Z ω ≤ 1) :
    rho μ f Y + rho μ g (fun ω => Z ω - Y ω) ≤ ∫ s in (0:ℝ)..1, boxConv f g (surv μ Z s) := by
  obtain ⟨Cf, hCf⟩ := hf.bdd
  obtain ⟨Cg, hCg⟩ : ∃ C, ∀ x ∈ Icc (0:ℝ) 1, |g x| ≤ C := ⟨_, concave_bound hg⟩
  have hblk : BlockHyp Y Z (fun ω => Z ω - Y ω) :=
    ⟨hY, hZ, hZ.sub hY, hY0, hYZ, hZ1, fun ω => by linarith [hYZ ω], fun ω => le_rfl⟩
  obtain ⟨i1, -, i3⟩ := block_major (μ := μ) hblk hg
  have hY1 : ∀ ω, Y ω ≤ 1 := fun ω => (hYZ ω).trans (hZ1 ω)
  have hW1 : ∀ ω, Z ω - Y ω ≤ 1 := fun ω => by linarith [hY0 ω, hZ1 ω]
  rw [rho_eq_lev hf.zero hY1, rho_eq_lev hg0 hW1, intervalIntegral.integral_of_le zero_le_one]
  have hcov : ∀ s, bc μ Y Z (fun ω => Z ω - Y ω) s = μ.real {ω | Y ω ≤ s ∧ s < Z ω} := by
    intro s
    have := bc_sum (μ := μ) (Finset.univ : Finset Unit) (A := Y) (B := Z)
      (W := fun _ ω => Z ω - Y ω) (fun _ _ => hblk) hY hZ (fun ω => by simp) s
    simpa using this
  have hsum : ∀ s, surv μ Y s + bc μ Y Z (fun ω => Z ω - Y ω) s = surv μ Z s := by
    intro s
    rw [hcov]
    have h3 := partition3 (μ := μ) hY hZ hYZ s
    have hc : μ.real {ω | Z ω ≤ s} = 1 - μ.real {ω | s < Z ω} := by
      have : {ω | Z ω ≤ s} = {ω | s < Z ω}ᶜ := by ext; simp [not_lt]
      rw [this, probReal_compl_eq_one_sub (measurableSet_lt measurable_const hZ)]
    unfold surv; linarith
  have hfi : Integrable (fun s => f (surv μ Y s)) lev :=
    genW_integrable hf (surv_antitone Y).measurable (fun s => surv_mem s)
  calc ∫ s, f (surv μ Y s) ∂lev + ∫ s, g (surv μ (fun ω => Z ω - Y ω) s) ∂lev
      ≤ ∫ s, f (surv μ Y s) ∂lev + ∫ s, g (bc μ Y Z (fun ω => Z ω - Y ω) s) ∂lev := by linarith
    _ = ∫ s, (f (surv μ Y s) + g (bc μ Y Z (fun ω => Z ω - Y ω) s)) ∂lev :=
        (integral_add hfi i1).symm
    _ ≤ ∫ s, boxConv f g (surv μ Z s) ∂lev := by
        refine integral_mono (hfi.add i1) (box_surv_integrable hCf hCg hf.zero hg0 Z) fun s => ?_
        rw [← hsum s]
        exact le_boxConv hCf hCg (by rw [hsum s]; exact surv_le_one s) (surv_nonneg s)
          (bc_mem hblk s).1 le_rfl

/-! (b) the counterexample `f = g = w_T` -/

open EqUpsWT

lemma wT_box_one : boxConv wT wT 1 = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨1, 0, zero_le_one, le_rfl, by norm_num, by
    rw [wT_weight.one, wT_weight.zero]; ring⟩, ?_⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  by_cases h : a ≤ 1/2
  · rw [wT_zero h]; linarith [wT_le_one (s := b) (by linarith)]
  · rw [wT_zero (show b ≤ 1/2 by linarith)]; linarith [wT_le_one (s := a) (by linarith)]

lemma wT_box_third : boxConv wT wT (1/3) = 0 := by
  refine IsGreatest.csSup_eq ⟨⟨0, 0, le_rfl, le_rfl, by norm_num, by rw [wT_weight.zero]; ring⟩, ?_⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  rw [wT_zero (show a ≤ 1/2 by linarith), wT_zero (show b ≤ 1/2 by linarith)]; norm_num

theorem RA2_fails (ha : EqAtomless.Atomless μ) :
    ∃ Z Y : Ω → ℝ, Measurable Z ∧ Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧ (∀ ω, Y ω ≤ Z ω) ∧
      (∀ ω, Z ω ≤ 1) ∧ μ.real {ω | Z ω = 1} = 1/3 ∧ μ.real {ω | Z ω = 1/2} = 2/3 ∧
      rho μ wT Y + rho μ wT (fun ω => Z ω - Y ω) = 9/10 ∧
      ∫ s in (0:ℝ)..1, boxConv wT wT (surv μ Z s) = 1/2 := by
  obtain ⟨C, hCm, hCd, hCu, hCp⟩ := EqAtomless.partition μ ha MeasurableSet.univ
    (n := 2) (fun _ => 1/3) (fun _ => by norm_num) (by simp)
  have cover : ∀ ω, ω ∈ C 0 ∨ ω ∈ C 1 ∨ ω ∈ C 2 := by
    intro ω
    have : ω ∈ ⋃ i, C i := by rw [hCu]; trivial
    obtain ⟨k, hk⟩ := mem_iUnion.1 this
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
  have d01 := hCd (show (0:Fin 3) ≠ 1 by decide)
  have d02 := hCd (show (0:Fin 3) ≠ 2 by decide)
  have d12 := hCd (show (1:Fin 3) ≠ 2 by decide)
  classical
  set Z : Ω → ℝ := fun ω => if ω ∈ C 0 then 1 else 1/2 with hZdef
  set Y : Ω → ℝ := fun ω => if ω ∈ C 2 then 0 else 1/2 with hYdef
  have mZ : Measurable Z := Measurable.ite (hCm 0) measurable_const measurable_const
  have mY : Measurable Y := Measurable.ite (hCm 2) measurable_const measurable_const
  have p0 : μ.real (C 0) = 1/3 := hCp 0
  have pc0 : μ.real (C 0)ᶜ = 2/3 := by rw [probReal_compl_eq_one_sub (hCm 0), p0]; norm_num
  have pc1 : μ.real (C 1)ᶜ = 2/3 := by rw [probReal_compl_eq_one_sub (hCm 1), hCp 1]; norm_num
  have pc2 : μ.real (C 2)ᶜ = 2/3 := by rw [probReal_compl_eq_one_sub (hCm 2), hCp 2]; norm_num
  have w23 : wT (2/3) = 9/10 := by norm_num [wT]
  have rY : rho μ wT Y = 9/20 := by
    rw [rho_indicator (E := (C 2)ᶜ) wT_weight (d := 1/2) (by norm_num)
      (fun ω h => by simp [hYdef, show ω ∉ C 2 from h])
      (fun ω h => by simp only [hYdef]; rw [if_pos (not_not.1 h)]), pc2, w23]; norm_num
  have rW : rho μ wT (fun ω => Z ω - Y ω) = 9/20 := by
    rw [rho_indicator (E := (C 1)ᶜ) wT_weight (d := 1/2) (by norm_num) (fun ω h => ?_)
      (fun ω h => ?_), pc1, w23]
    · norm_num
    · have h1 : ω ∉ C 1 := h
      rcases cover ω with h0 | h1' | h2
      · have : ω ∉ C 2 := Set.disjoint_left.1 d02 h0
        simp [hZdef, hYdef, h0, this]; norm_num
      · exact absurd h1' h1
      · have : ω ∉ C 0 := Set.disjoint_right.1 d02 h2
        simp [hZdef, hYdef, h2, this]
    · have h1 : ω ∈ C 1 := not_not.1 h
      have n0 : ω ∉ C 0 := Set.disjoint_right.1 d01 h1
      have n2 : ω ∉ C 2 := Set.disjoint_left.1 d12 h1
      simp [hZdef, hYdef, n0, n2]
  have hsurv1 : ∀ s ∈ Ioo (0:ℝ) (1/2), boxConv wT wT (surv μ Z s) = 1 := by
    intro s hs
    have : surv μ Z s = 1 := by
      unfold surv
      have : {ω | s < Z ω} = univ := by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true, hZdef]
        split_ifs <;> linarith [hs.2]
      rw [this, probReal_univ]
    rw [this, wT_box_one]
  have hsurv2 : ∀ s ∈ Ioo (1/2:ℝ) 1, boxConv wT wT (surv μ Z s) = 0 := by
    intro s hs
    have : surv μ Z s = 1/3 := by
      unfold surv
      have : {ω | s < Z ω} = C 0 := by
        ext ω; simp only [mem_ofPred_eq, hZdef]
        split_ifs with h
        · simp only [h, iff_true]; linarith [hs.2]
        · simp only [h, iff_false, not_lt]; linarith [hs.1]
      rw [this, p0]
    rw [this, wT_box_third]
  have hbd : ∀ x ∈ Icc (0:ℝ) 1, |wT x| ≤ 1 := fun x hx => by
    have h0 := wT_weight.mono ⟨le_rfl, zero_le_one⟩ hx hx.1
    rw [wT_weight.zero] at h0
    rw [abs_of_nonneg h0]; exact wT_le_one hx.2
  have hanti := box_surv_antitone (μ := μ) hbd hbd wT_weight.zero wT_weight.zero Z
  refine ⟨Z, Y, mZ, mY, fun ω => ?_, fun ω => ?_, fun ω => ?_, ?_, ?_, by rw [rY, rW]; norm_num, ?_⟩
  · simp only [hYdef]; split_ifs <;> norm_num
  · simp only [hYdef, hZdef]; split_ifs <;> norm_num
  · simp only [hZdef]; split_ifs <;> norm_num
  · have : {ω | Z ω = 1} = C 0 := by
      ext ω; simp only [mem_ofPred_eq, hZdef]; split_ifs with h <;> simp [h]
    rw [this, p0]
  · have : {ω | Z ω = 1/2} = (C 0)ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, hZdef]; split_ifs with h <;> simp [h]
    rw [this, pc0]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1/2) (hanti.intervalIntegrable)
      (hanti.intervalIntegrable), integral_eq_const_on_Ioo (by norm_num) hsurv1,
      integral_eq_const_on_Ioo (by norm_num) hsurv2]
    norm_num

/-- **eq:ups:RA2, full statement.** -/
theorem eq_ups_RA2_full (ha : EqAtomless.Atomless μ) :
    -- (a) RA2 for every generalised weighting `f` and every concave `g` with `g 0 = 0`
    (∀ {f g : ℝ → ℝ}, IsGenW f → ConcaveOn ℝ (Icc 0 1) g → g 0 = 0 →
      ∀ {Z : Ω → ℝ}, Measurable Z → (∀ ω, 0 ≤ Z ω) → (∀ ω, Z ω ≤ 1) →
        (∀ Y : Ω → ℝ, Measurable Y → (∀ ω, 0 ≤ Y ω) → (∀ ω, Y ω ≤ Z ω) →
          rho μ f Y + rho μ g (fun ω => Z ω - Y ω) ≤ ∫ s in (0:ℝ)..1, boxConv f g (surv μ Z s)) ∧
        sSup {v | ∃ Y : Ω → ℝ, Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧ (∀ ω, Y ω ≤ Z ω) ∧
            v = rho μ f Y + rho μ g (fun ω => Z ω - Y ω)} ≤
          ∫ s in (0:ℝ)..1, boxConv f g (surv μ Z s)) ∧
    -- (b) RA2 fails for f = g = w_T
    (∃ Z Y : Ω → ℝ, Measurable Z ∧ Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧ (∀ ω, Y ω ≤ Z ω) ∧
      (∀ ω, Z ω ≤ 1) ∧ μ.real {ω | Z ω = 1} = 1/3 ∧ μ.real {ω | Z ω = 1/2} = 2/3 ∧
      rho μ wT Y + rho μ wT (fun ω => Z ω - Y ω) = 9/10 ∧
      ∫ s in (0:ℝ)..1, boxConv wT wT (surv μ Z s) = 1/2) := by
  refine ⟨fun {f g} hf hg hg0 {Z} hZ hZ0 hZ1 => ?_, RA2_fails ha⟩
  have hall : ∀ Y : Ω → ℝ, Measurable Y → (∀ ω, 0 ≤ Y ω) → (∀ ω, Y ω ≤ Z ω) →
      rho μ f Y + rho μ g (fun ω => Z ω - Y ω) ≤ ∫ s in (0:ℝ)..1, boxConv f g (surv μ Z s) :=
    fun Y hY hY0 hYZ => RA2_alloc hf hg hg0 hZ hY hY0 hYZ hZ1
  refine ⟨hall, csSup_le ⟨_, 0, measurable_const, fun _ => le_rfl, hZ0, rfl⟩ ?_⟩
  rintro _ ⟨Y, hY, hY0, hYZ, rfl⟩
  exact hall Y hY hY0 hYZ

end prob

end EqUpsRA2Full

#print axioms EqUpsRA2Full.eq_ups_RA2_full
