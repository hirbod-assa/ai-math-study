/-
eq:ups:dom (Corollary "dominant weight"), APPROACH/claims/eq.tex; proof APPROACH/proofs/eq.tex,
"Proof of Corollary eq:ups:dom".

Claim. Let `γ(w) < 1` (`w` continuous), `k = w̄'_+(γ)` the right derivative of `w̄` at `γ`
(possibly `+∞` if `γ = 0`), and `m_* = inf {(w(b)-w(a))/(b-a) : 0 ≤ a < b ≤ 1-γ}`. If some `c`
satisfies `λ_c m_* ≥ k λ_j` for all `j ≠ c`, then `V(λ) = h(λ)`, attained by a jackpot allocation.
Among weights with every `λ_j > 0` the condition can be met iff `m_* > 0` and `k < ∞` (with some
`λ_j = 0` it can hold trivially, e.g. for `λ = (1,0)`).

Lean modelling (same conventions as opus/stack eq_ups_centre_full, whose definitions are reused):
`P` atomless (`EqAtomless.Atomless`), `X ≡ 1`; `w` with `IsWeight w` and `ContinuousOn w [0,1]`;
`w̄` with `IsConcEnv w wb`; `γ = γ(w)` with `IsGreatest (gammaSet w wb) γ`; `λ ∈ R^n_+`;
`V(λ) = Vlam μ lam w` (sSup over allocations of 1 of `Σ λ_i ρ_w(Y_i)`),
`h(λ) = hlam lam w` (sSup over `Δ_n` of `Σ λ_i w(p_i)`).
`k ∈ [0,∞]` (`ℝ≥0∞`): `IsRDeriv wb γ k` says that the secant slopes `(w̄(s)-w̄(γ))/(s-γ)` tend to `k`
as `s ↓ γ` (these slopes are `≥ 0`, `slope_nonneg`, so `ENNReal.ofReal` loses nothing); the right
derivative exists (`rderiv_exists`) and is unique (limits in `ℝ≥0∞` are unique), and `k ≠ 0`
(`k_ne_zero`). The condition `λ_c m_* ≥ k λ_j` is read in `[0,∞]` with `∞ · 0 = 0`.
Proof: centre bound (EqUpsCentreFull.eq_ups_centre_full, opus/stack) with centre `c`, then
`h_c ≤ h` by the finite cap transfer of codex2/A (EqUpsDom.cap_transfer, unchanged), whose
supplied inputs (contact, secant bound for `m_*`, slope bound `k`, dominance) are proved here;
for `k = ∞` the condition forces `λ_j = 0` for `j ≠ c` and `h_c ≤ h` is immediate.
Attainment: `h` is attained (continuity, StackJack.H_attained_of_usc) and every `p ∈ Δ_n` is
realised by a jackpot (StackJack.jackpot_exists).
-/
import DomEnvBase
import eq_ups_dom

open MeasureTheory Set Filter Topology EqBase StackCore StackJack EqUpsCentreFull
open scoped ENNReal

namespace EqUpsDomFull

/-- the set of secant slopes of `w` on `[0, 1-γ]` -/
def secSet (w : ℝ → ℝ) (γ : ℝ) : Set ℝ :=
  {r | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 - γ ∧ r = (w b - w a) / (b - a)}

/-- `m_* = inf {(w(b)-w(a))/(b-a) : 0 ≤ a < b ≤ 1-γ}` -/
noncomputable def mstar (w : ℝ → ℝ) (γ : ℝ) : ℝ := sInf (secSet w γ)

/-- `k ∈ [0,∞]` is the right derivative of `w̄` at `γ`: the secant slopes from `γ` tend to `k`
as `s ↓ γ` -/
def IsRDeriv (wb : ℝ → ℝ) (γ : ℝ) (k : ℝ≥0∞) : Prop :=
  Tendsto (fun s => ENNReal.ofReal ((wb s - wb γ) / (s - γ))) (𝓝[>] γ) (𝓝 k)

/-- the dominance condition `λ_c m_* ≥ k λ_j` for all `j ≠ c`, in `[0,∞]` -/
def DomCond {n : ℕ} (lam : Fin n → ℝ) (m : ℝ) (k : ℝ≥0∞) (c : Fin n) : Prop :=
  ∀ j, j ≠ c → k * ENNReal.ofReal (lam j) ≤ ENNReal.ofReal (lam c) * ENNReal.ofReal m

variable {w wb : ℝ → ℝ} {γ : ℝ}

open DomEnvBase

lemma secSet_nonneg (hw : IsWeight w) (hγ0 : 0 ≤ γ) : ∀ r ∈ secSet w γ, 0 ≤ r := by
  rintro r ⟨a, b, ha, hab, hb, rfl⟩
  exact div_nonneg (sub_nonneg.2 (hw.mono ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩ hab.le))
    (by linarith)

lemma secSet_nonempty (hγ1 : γ < 1) : (secSet w γ).Nonempty :=
  ⟨_, 0, 1 - γ, le_rfl, by linarith, le_rfl, rfl⟩

lemma mstar_nonneg (hw : IsWeight w) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : 0 ≤ mstar w γ :=
  le_csInf (secSet_nonempty hγ1) (secSet_nonneg hw hγ0)

lemma mstar_sec (hw : IsWeight w) (hγ0 : 0 ≤ γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 - γ) : mstar w γ * (b - a) ≤ w b - w a := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hle : mstar w γ ≤ (w b - w a) / (b - a) :=
    csInf_le ⟨0, secSet_nonneg hw hγ0⟩ ⟨a, b, ha, hab', hb, rfl⟩
  have hpos : 0 < b - a := by linarith
  calc mstar w γ * (b - a) ≤ (w b - w a) / (b - a) * (b - a) :=
        mul_le_mul_of_nonneg_right hle hpos.le
    _ = w b - w a := div_mul_cancel₀ _ hpos.ne'

/-- every secant slope from `γ` is at most the right derivative -/
lemma slope_le_k (hwb : IsConcEnv w wb) (hγ0 : 0 ≤ γ) {k : ℝ≥0∞} (hk : IsRDeriv wb γ k)
    {s : ℝ} (hγs : γ < s) (hs1 : s ≤ 1) :
    ENNReal.ofReal ((wb s - wb γ) / (s - γ)) ≤ k := by
  refine ge_of_tendsto hk ?_
  filter_upwards [Ioo_mem_nhdsGT hγs] with t ht
  exact ENNReal.ofReal_le_ofReal (slope_anti hwb hγ0 ht.1 ht.2.le hs1)

/-- the right derivative exists -/
lemma rderiv_exists (hwb : IsConcEnv w wb) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ k, IsRDeriv wb γ k := by
  set f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal ((wb s - wb γ) / (s - γ)) with hf
  refine ⟨⨆ s ∈ Ioo γ 1, f s, ?_⟩
  rw [IsRDeriv, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 ha
    obtain ⟨hsm, hs⟩ := lt_iSup_iff.1 hs
    filter_upwards [Ioo_mem_nhdsGT hsm.1] with t ht
    exact lt_of_lt_of_le hs (ENNReal.ofReal_le_ofReal (slope_anti hwb hγ0 ht.1 ht.2.le hsm.2.le))
  · intro a ha
    filter_upwards [Ioo_mem_nhdsGT hγ1] with t ht
    exact lt_of_le_of_lt (le_iSup₂ (f := fun s (_ : s ∈ Ioo γ 1) => f s) t ht) ha

/-- `k ≠ 0` (this uses `γ < 1` and the maximality of `γ`) -/
lemma k_ne_zero (hw : IsWeight w) (hwb : IsConcEnv w wb) (hγ : IsGreatest (gammaSet w wb) γ)
    (hγ1 : γ < 1) {k : ℝ≥0∞} (hk : IsRDeriv wb γ k) : k ≠ 0 := by
  intro hk0
  have hγ0 : 0 ≤ γ := hγ.1.1.1
  have hγm : γ ∈ Icc (0:ℝ) 1 := ⟨hγ0, hγ1.le⟩
  have hle : ∀ s, γ < s → s ≤ 1 → wb s ≤ wb γ := by
    intro s hs hs1
    have h := slope_le_k hwb hγ0 hk hs hs1
    rw [hk0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    by_contra hc
    push_neg at hc
    have : 0 < (wb s - wb γ) / (s - γ) := div_pos (by linarith) (by linarith)
    linarith
  have hwγ : w γ = wb γ := hγ.1.2 γ ⟨hγ0, le_rfl⟩
  have h1 : 1 ≤ w γ := by
    have := hle 1 hγ1 le_rfl
    rw [wb_one hw hwb] at this
    linarith
  have hmem : (1:ℝ) ∈ gammaSet w wb := by
    refine ⟨⟨zero_le_one, le_rfl⟩, fun s hs => ?_⟩
    by_cases hsγ : s ≤ γ
    · exact hγ.1.2 s ⟨hs.1, hsγ⟩
    · push_neg at hsγ
      have hs01 : s ∈ Icc (0:ℝ) 1 := hs
      have a1 : w γ ≤ w s := hw.mono hγm hs01 hsγ.le
      have a2 : w s ≤ wb s := hwb.2.1 s hs01
      have a3 : wb s ≤ 1 := wb_le_one hw hwb hs01
      linarith
  have := hγ.2 hmem
  linarith

/-- the finite step: under the dominance condition, `h_c(λ) ≤ h(λ)` -/
theorem hc_le_hlam {n : ℕ} (lam : Fin n → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) (hw : IsWeight w)
    (hwb : IsConcEnv w wb) (hγ : IsGreatest (gammaSet w wb) γ) (hγ1 : γ < 1) {k : ℝ≥0∞}
    (hk : IsRDeriv wb γ k) {c : Fin n} (hcond : DomCond lam (mstar w γ) k c) :
    hc lam w wb c ≤ hlam lam w := by
  have hn : 0 < n := Fin.pos c
  have hγ0 : 0 ≤ γ := hγ.1.1.1
  have hhb : BddAbove (Hset fun i x => lam i * w x) := Hset_bdd fun i => bdd_smul (w_bdd hw) _
  refine csSup_le ((simplex_nonempty hn).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  have hobj : ∑ i, uC lam w wb c i (p i) =
      ∑ i, lam i * (if i = c then w (p i) else wb (p i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold uC; split_ifs <;> rfl
  show ∑ i, uC lam w wb c i (p i) ≤ hlam lam w
  rw [hobj]
  by_cases hktop : k = ⊤
  · -- `k = ∞`: all non-centre weights vanish
    have hz : ∀ j, j ≠ c → lam j = 0 := by
      intro j hj
      have h := hcond j hj
      by_contra hne
      have hpos : ENNReal.ofReal (lam j) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero]; push_neg
        exact lt_of_le_of_ne (hlam0 j) (Ne.symm hne)
      rw [hktop, ENNReal.top_mul hpos, top_le_iff] at h
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top h
    set e : Fin n → ℝ := fun i => if i = c then 1 else 0 with he
    have hes : e ∈ simplex n := ⟨fun i => by simp only [he]; split_ifs <;> norm_num, by simp [he]⟩
    have h1 : ∑ i, lam i * (if i = c then w (p i) else wb (p i)) = lam c * w (p c) := by
      rw [Finset.sum_eq_single c (fun j _ hj => by rw [hz j hj, zero_mul]) (by simp)]
      simp
    have h2 : ∑ i, lam i * w (e i) = lam c * w 1 := by
      rw [Finset.sum_eq_single c (fun j _ hj => by rw [hz j hj, zero_mul]) (by simp)]
      simp [he]
    rw [h1]
    refine le_trans ?_ (le_Hval hhb hes)
    rw [h2]
    exact mul_le_mul_of_nonneg_left (hw.mono (simplex_mem hp c) ⟨zero_le_one, le_rfl⟩
      (simplex_mem hp c).2) (hlam0 c)
  · -- `k < ∞`: the cap transfer of codex2/A
    set kr := k.toReal with hkr
    have hkk : ENNReal.ofReal kr = k := ENNReal.ofReal_toReal hktop
    have hcontact : ∀ s ∈ Icc 0 γ, wb s = w s := fun s hs => (hγ.1.2 s hs).symm
    have hsec : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 - γ → mstar w γ * (b - a) ≤ w b - w a :=
      fun a b ha hab hb => mstar_sec hw hγ0 ha hab hb
    have henv : ∀ s ∈ Icc γ 1, wb s - wb γ ≤ kr * (s - γ) := by
      intro s hs
      rcases hs.1.eq_or_lt with rfl | hγs
      · simp
      have h := slope_le_k hwb hγ0 hk hγs hs.2
      rw [ENNReal.ofReal_le_iff_le_toReal hktop] at h
      have hpos : 0 < s - γ := by linarith
      calc wb s - wb γ = (wb s - wb γ) / (s - γ) * (s - γ) := (div_mul_cancel₀ _ hpos.ne').symm
        _ ≤ kr * (s - γ) := mul_le_mul_of_nonneg_right h hpos.le
    have hweight : ∀ i, i ≠ c → lam i * kr ≤ lam c * mstar w γ := by
      intro i hi
      have h := hcond i hi
      rw [← hkk, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (hlam0 c),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hlam0 c) (mstar_nonneg hw hγ0 hγ1))] at h
      linarith
    obtain ⟨q, hq0, hq1, hle⟩ := EqUpsDom.cap_transfer c w wb lam p γ (mstar w γ) kr hγ0 hp.1 hp.2
      hlam0 hcontact hsec henv hweight
    exact hle.trans (le_Hval hhb ⟨hq0, hq1⟩)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **eq:ups:dom, full statement.** -/
theorem eq_ups_dom_full (ha : EqAtomless.Atomless μ) :
    -- main implication: dominance ⇒ V(λ) = h(λ), attained by a jackpot allocation
    (∀ {n : ℕ} (lam : Fin n → ℝ), (∀ i, 0 ≤ lam i) →
      ∀ {w wb : ℝ → ℝ}, IsWeight w → ContinuousOn w (Icc 0 1) → IsConcEnv w wb →
      ∀ {γ : ℝ}, IsGreatest (gammaSet w wb) γ → γ < 1 →
      ∀ {k : ℝ≥0∞}, IsRDeriv wb γ k →
      (∃ c, DomCond lam (mstar w γ) k c) →
      Vlam μ lam w = hlam lam w ∧
      ∃ Y : Fin n → Ω → ℝ, IsAlloc (fun _ => (1:ℝ)) Y ∧ IsJackpot μ (fun _ => (1:ℝ)) Y ∧
        ∑ i, lam i * rho μ w (Y i) = Vlam μ lam w) ∧
    -- the quantities are well defined: k exists (in (0,∞]), m_* ≥ 0, secant slopes ≥ 0
    (∀ {w wb : ℝ → ℝ}, IsWeight w → IsConcEnv w wb →
      ∀ {γ : ℝ}, IsGreatest (gammaSet w wb) γ → γ < 1 →
      (∃ k, IsRDeriv wb γ k) ∧ (∀ k, IsRDeriv wb γ k → k ≠ 0) ∧ 0 ≤ mstar w γ ∧
      (∀ s, γ < s → s ≤ 1 → 0 ≤ (wb s - wb γ) / (s - γ))) ∧
    -- among weights with every λ_j > 0: the condition can be met iff m_* > 0 and k < ∞ (n ≥ 2)
    (∀ {n : ℕ}, 2 ≤ n → ∀ {w wb : ℝ → ℝ}, IsWeight w → IsConcEnv w wb →
      ∀ {γ : ℝ}, IsGreatest (gammaSet w wb) γ → γ < 1 → ∀ {k : ℝ≥0∞}, IsRDeriv wb γ k →
      ((∃ lam : Fin n → ℝ, (∀ i, 0 < lam i) ∧ ∃ c, DomCond lam (mstar w γ) k c) ↔
        (0 < mstar w γ ∧ k < ⊤))) ∧
    -- with a zero weight it can hold trivially: λ = (1,0), c = first agent, any m_*, k
    (∀ (m : ℝ) (k : ℝ≥0∞), DomCond ![(1:ℝ), 0] m k 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n lam hlam0 w wb hw hwc hwb γ hγ hγ1 k hk ⟨c, hcond⟩
    have hn : 0 < n := Fin.pos c
    obtain ⟨_, ⟨hhV, hVinf, -⟩, -, -⟩ := (eq_ups_centre_full ha).1 hn lam hlam0 hw hwb hγ
    have hVc : Vlam μ lam w ≤ hc lam w wb c :=
      hVinf.trans (Finset.inf'_le _ (Finset.mem_univ c))
    have hVh : Vlam μ lam w = hlam lam w :=
      le_antisymm (hVc.trans (hc_le_hlam lam hlam0 hw hwb hγ hγ1 hk hcond)) hhV
    refine ⟨hVh, ?_⟩
    obtain ⟨p, hp, hpH⟩ := H_attained_of_usc (u := fun i x => lam i * w x) hn
      fun i => (continuousOn_const.mul hwc).upperSemicontinuousOn
    obtain ⟨Y, hY, hJ, hr⟩ := jackpot_exists ha hp
    refine ⟨Y, hY, hJ, ?_⟩
    rw [hVh, hlam, ← hpH]
    exact Finset.sum_congr rfl fun i _ => by rw [hr w hw.zero i]
  · intro w wb hw hwb γ hγ hγ1
    have hγ0 : 0 ≤ γ := hγ.1.1.1
    exact ⟨rderiv_exists hwb hγ0 hγ1, fun k hk => k_ne_zero hw hwb hγ hγ1 hk,
      mstar_nonneg hw hγ0 hγ1, fun s hs hs1 => slope_nonneg hw hwb hγ0 hs hs1⟩
  · intro n hn w wb hw hwb γ hγ hγ1 k hk
    have hγ0 : 0 ≤ γ := hγ.1.1.1
    have hk0 : k ≠ 0 := k_ne_zero hw hwb hγ hγ1 hk
    constructor
    · rintro ⟨lam, hpos, c, hcond⟩
      -- some j ≠ c exists since n ≥ 2
      obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ c := by
        by_cases h : c = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [h]; intro h'; simp [Fin.ext_iff] at h'⟩
        · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
      have h := hcond j hj
      have hlj : ENNReal.ofReal (lam j) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero]; push_neg; exact hpos j
      have hfin : ENNReal.ofReal (lam c) * ENNReal.ofReal (mstar w γ) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      refine ⟨?_, ?_⟩
      · by_contra hm
        push_neg at hm
        rw [ENNReal.ofReal_of_nonpos hm, mul_zero, nonpos_iff_eq_zero] at h
        exact mul_ne_zero hk0 hlj h
      · rw [lt_top_iff_ne_top]
        intro hkt
        rw [hkt, ENNReal.top_mul hlj, top_le_iff] at h
        exact hfin h
    · rintro ⟨hm, hkt⟩
      have hkr : 0 < k.toReal := ENNReal.toReal_pos hk0 hkt.ne
      refine ⟨fun i => if i = ⟨0, by omega⟩ then k.toReal else mstar w γ, fun i => ?_,
        ⟨0, by omega⟩, fun j hj => ?_⟩
      · dsimp only; split_ifs <;> assumption
      · simp only [hj, ite_false, ite_true]
        rw [ENNReal.ofReal_toReal hkt.ne, mul_comm]
  · intro m k j hj
    have : j = 1 := by fin_cases j <;> simp_all
    subst this
    simp

end EqUpsDomFull

#print axioms EqUpsDomFull.eq_ups_dom_full
