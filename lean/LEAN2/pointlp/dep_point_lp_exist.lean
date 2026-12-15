/-
dep:point:lp, EXISTENCE half (part (a)): Lemmas depP:point:propkernel and depP:point:lpa.
Claim: APPROACH/claims/dep.tex l.180-182; proof APPROACH/proofs/dep.tex, Part C (around l.3955-3985);
reading of "a pair" and of the "iff" at l.3178.

(a) Statement in words. Let p ≥ 1, f ∈ L^p with E f = 0, and q ≤ p - 1. There is a pair of real random
variables g =d g' on some probability space (any dependence) with g - g' =d f and g ∈ L^q (for q ≤ 0 no
integrability is required). The failure half (q > p - 1) is NOT redone here: it is `DepPointLp.lp_fail`
in PROOF/LEAN2/codex2/B/dep_point_lp.lean; the two halves are combined in dep_point_lp_iff.lean.

(b) Lean definitions against the document.
  * f is represented by its law μ (a probability measure on ℝ), as in `lp_fail`. "f ∈ L^p, E f = 0" is
    `Integrable (fun x => x) μ`, `∫ x ∂μ = 0`, `Integrable (fun x => |x|^p) μ` (the conventions of
    `lp_fail`); `lp_exist_memLp` takes instead `MemLp (fun x => x) (ENNReal.ofReal p) μ`.
  * "a pair g =d g' with g - g' =d f": a probability measure P on Ω and measurable g, g' : Ω → ℝ with
    `P.map g = P.map g'` and `P.map (fun ω => g ω - g' ω) = μ`. In `lp_exist`, Ω = (ℝ × ℝ) × ℝ (the
    coordinates are ((f, Z), W)); in `lp_exist_le`, ∃ Ω : Type, as in `lp_fail`.
  * "g ∈ L^q": `Integrable (fun ω => |g ω|^q) P` (as in `lp_fail`); `InLq q P g` is the document's
    convention "E|g|^q < ∞ if q > 0, nothing if q ≤ 0"; `lp_exist_memLp` gives `MemLp g (ofReal q) P`.
  * The kernel of Lemma depP:point:propkernel: `Mpos μ` = M = E f^+ = ∫⁻ ofReal x dμ. The joint law of
    (f, Z) is `rho μ` = (μ ⊗ μ).withDensity kk with kk(x, z) = z^+/M if x < 0, max(-z, 0)/M if x > 0,
    and 1 if x = 0. Given f = x < 0 this is Z ~ b μ_+(db)/M; given x > 0, Z ~ |a| μ_-(da)/M (the
    document's kernel). W ~ U(0,1) (`U` = Lebesgue on [0,1]) independent of (f, Z): P = `PP μ` =
    rho ⊗ U. Then g' = W Z (`gg'`) and g = f + W Z (`gg`), so g - g' = f.
  * g =d g' (`law`, `law_map`) is proved for Borel sets A, via the document's identity: for a < 0 < b,
    b λ{w ∈ [0,1] : a + w b ∈ A} + |a| λ{w : b + w a ∈ A} = λ(A ∩ [a, a+b]) + λ(A ∩ [a+b, b])
    = λ(A ∩ [a, b]) = λ(A ∩ [0, b]) + λ(A ∩ [a, 0]) (`seg_pos`, `seg_neg`, `split_Icc`, `key`); the
    (x > 0) part of the integral is moved to the (x < 0) part by the symmetry of μ ⊗ μ (`expand`).
  * Moments (`gg'_int`): E|W Z|^q ≤ E|Z|^q ≤ (1/M + 1) E[1 + |f|^p] < ∞ for 0 ≤ q ≤ p - 1 (we bound
    rather than compute the document's exact formula E|Z|^q/(q+1)); then E|g|^q < ∞ because g =d g'
    (`gg_int`); the document instead quotes the same formula for g.
  * f = 0 (M = 0): μ = δ_0 (`dirac_of`) and g = g' = 0 (Dirac space), as in Lemma depP:point:lpa.

(c) Differences.
  * One pair works for all 0 ≤ q ≤ p - 1 simultaneously (stronger than the statement, as in the proof).
  * The exact moment formula of Lemma depP:point:propkernel and the range claim "g, g' ∈ [ℓ, u]" and the
    "atomless fibres" remark are not formalised: only what part (a) needs (law identities and E|g|^q < ∞).
  * Measurability: `Measurable g`, `Measurable g'` are part of the conclusion (random variables).
  * The hypothesis `Integrable (fun x => x) μ` is implied by the L^p hypothesis (p ≥ 1); it is kept to
    match `lp_fail`. The hypothesis `1 ≤ p` is not used by the proof (q ≤ p - 1 alone suffices).
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegrableOn

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace DepPointLpExist

/-- uniform law of `W` on `[0,1]` -/
def U : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

lemma U_apply (S : Set ℝ) : U S = volume (S ∩ Icc 0 1) := by
  rw [U, Measure.restrict_apply' measurableSet_Icc]

instance : IsProbabilityMeasure U := by
  constructor; rw [U_apply, univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

lemma seg_pos (A : Set ℝ) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal d * U {w | c + w * d ∈ A} = volume (A ∩ Icc c (c + d)) := by
  have hset : {w | c + w * d ∈ A} ∩ Icc 0 1 =
      (fun w => d * w) ⁻¹' ((fun y => c + y) ⁻¹' (A ∩ Icc c (c + d))) := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_preimage]
    constructor
    · rintro ⟨hA, h0, h1⟩
      exact ⟨by rwa [mul_comm], by nlinarith, by nlinarith⟩
    · rintro ⟨hA, h0, h1⟩
      refine ⟨by rwa [mul_comm], ?_, ?_⟩
      · by_contra h; nlinarith [not_le.mp h]
      · by_contra h; nlinarith [not_le.mp h]
  rw [U_apply, hset, Real.volume_preimage_mul_left hd.ne', measure_preimage_add, ← mul_assoc,
    ← ENNReal.ofReal_mul hd.le, abs_of_pos (inv_pos.mpr hd), mul_inv_cancel₀ hd.ne',
    ENNReal.ofReal_one, one_mul]

lemma seg_neg (A : Set ℝ) (c : ℝ) {d : ℝ} (hd : d < 0) :
    ENNReal.ofReal (-d) * U {w | c + w * d ∈ A} = volume (A ∩ Icc (c + d) c) := by
  have hset : {w | c + w * d ∈ A} ∩ Icc 0 1 =
      (fun w => d * w) ⁻¹' ((fun y => c + y) ⁻¹' (A ∩ Icc (c + d) c)) := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_preimage]
    constructor
    · rintro ⟨hA, h0, h1⟩
      exact ⟨by rwa [mul_comm], by nlinarith, by nlinarith⟩
    · rintro ⟨hA, h0, h1⟩
      refine ⟨by rwa [mul_comm], ?_, ?_⟩
      · by_contra h; nlinarith [not_le.mp h]
      · by_contra h; nlinarith [not_le.mp h]
  rw [U_apply, hset, Real.volume_preimage_mul_left hd.ne, measure_preimage_add, ← mul_assoc,
    ← ENNReal.ofReal_mul (by linarith), abs_of_neg (inv_lt_zero.mpr hd), neg_mul_neg,
    mul_inv_cancel₀ hd.ne, ENNReal.ofReal_one, one_mul]

lemma split_Icc {A : Set ℝ} (hA : MeasurableSet A) {a m b : ℝ} (h1 : a ≤ m) (h2 : m ≤ b) :
    volume (A ∩ Icc a m) + volume (A ∩ Icc m b) = volume (A ∩ Icc a b) := by
  have hu : (A ∩ Icc a m) ∪ (A ∩ Icc m b) = A ∩ Icc a b := by
    rw [← inter_union_distrib_left, Icc_union_Icc_eq_Icc h1 h2]
  have hi : volume ((A ∩ Icc a m) ∩ (A ∩ Icc m b)) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (Real.volume_singleton (a := m))
    simp only [mem_inter_iff, mem_Icc] at hx
    simp only [mem_singleton_iff]; linarith [hx.1.2.2, hx.2.2.1]
  have := measure_union_add_inter₀ (μ := volume) (A ∩ Icc a m)
    (t := A ∩ Icc m b) ?_
  · rw [hu, hi, add_zero] at this; exact this.symm
  · exact (hA.inter measurableSet_Icc).nullMeasurableSet

/-- the pointwise identity behind `g =d g'`: for `a < 0 < b` -/
lemma key {A : Set ℝ} (hA : MeasurableSet A) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ENNReal.ofReal b * U {w | a + w * b ∈ A} + ENNReal.ofReal (-a) * U {w | b + w * a ∈ A} =
    ENNReal.ofReal b * U {w | w * b ∈ A} + ENNReal.ofReal (-a) * U {w | w * a ∈ A} := by
  have e1 : {w | w * b ∈ A} = {w | 0 + w * b ∈ A} := by simp
  have e2 : {w | w * a ∈ A} = {w | 0 + w * a ∈ A} := by simp
  rw [e1, e2, seg_pos A a hb, seg_neg A b ha, seg_pos A 0 hb, seg_neg A 0 ha, zero_add, zero_add,
    add_comm b a, split_Icc hA (by linarith) (by linarith), add_comm (volume (A ∩ Icc 0 b)),
    split_Icc hA ha.le hb.le]


/-! ### The construction -/

section construction
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- `M = E f^+` -/
def Mpos : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂μ

/-- density of the joint law of `(f, Z)` with respect to `μ ⊗ μ` -/
def kk (x : ℝ × ℝ) : ℝ≥0∞ :=
  if x.1 < 0 then ENNReal.ofReal x.2 / Mpos μ else if 0 < x.1 then ENNReal.ofReal (-x.2) / Mpos μ else 1

/-- joint law of `(f, Z)` -/
def rho : Measure (ℝ × ℝ) := (μ.prod μ).withDensity (kk μ)

/-- joint law of `((f, Z), W)` -/
def PP : Measure ((ℝ × ℝ) × ℝ) := (rho μ).prod U

/-- `g = f + W Z` -/
def gg (ω : (ℝ × ℝ) × ℝ) : ℝ := ω.1.1 + ω.2 * ω.1.2
/-- `g' = W Z` -/
def gg' (ω : (ℝ × ℝ) × ℝ) : ℝ := ω.2 * ω.1.2

lemma gg_meas : Measurable gg := by unfold gg; fun_prop
lemma gg'_meas : Measurable gg' := by unfold gg'; fun_prop

lemma kk_meas : Measurable (kk μ) := by
  unfold kk
  refine Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    ((ENNReal.measurable_ofReal.comp measurable_snd).div_const _)
    (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((ENNReal.measurable_ofReal.comp measurable_snd.neg).div_const _) measurable_const)

/-- the non-degeneracy hypotheses: `0 < M < ∞` and `E f^- = M` -/
def Good : Prop :=
  Mpos μ ≠ 0 ∧ Mpos μ ≠ ∞ ∧ ∫⁻ x, ENNReal.ofReal (-x) ∂μ = Mpos μ

variable {μ}

lemma kk_marg (h : Good μ) (a : ℝ) : ∫⁻ z, kk μ (a, z) ∂μ = 1 := by
  obtain ⟨h0, ht, hn⟩ := h
  rcases lt_trichotomy a 0 with ha | ha | ha
  · simp only [kk, if_pos ha, div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr h0), ← div_eq_mul_inv]
    exact ENNReal.div_self h0 ht
  · subst ha; simp [kk]
  · simp only [kk, if_neg (not_lt.mpr ha.le), if_pos ha, div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr h0), hn, ← div_eq_mul_inv]
    exact ENNReal.div_self h0 ht

lemma rho_fst (h : Good μ) : (rho μ).map Prod.fst = μ := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, rho, withDensity_apply _ (measurable_fst hs),
    ← Set.prod_univ, setLIntegral_prod _ (kk_meas μ).aemeasurable, Measure.restrict_univ]
  simp_rw [kk_marg h]
  rw [setLIntegral_const, one_mul]

lemma rho_prob (h : Good μ) : IsProbabilityMeasure (rho μ) := by
  constructor
  have : (rho μ).map Prod.fst univ = μ univ := by rw [rho_fst h]
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at this
  rw [this, measure_univ]

lemma PP_prob (h : Good μ) : IsProbabilityMeasure (PP μ) := by
  have := rho_prob h; unfold PP; infer_instance

lemma PP_apply {S : Set ((ℝ × ℝ) × ℝ)} (hS : MeasurableSet S) :
    PP μ S = ∫⁻ x, kk μ x * U (Prod.mk x ⁻¹' S) ∂(μ.prod μ) := by
  rw [PP, Measure.prod_apply hS, rho,
    lintegral_withDensity_eq_lintegral_mul _ (kk_meas μ) (measurable_measure_prodMk_left hS)]
  rfl

lemma expand (H : ℝ × ℝ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ x, kk μ x * H x ∂(μ.prod μ) =
    ∫⁻ x, ((if x.1 < 0 then ENNReal.ofReal x.2 * H x else 0) +
      (if 0 < x.2 then ENNReal.ofReal (-x.1) * H x.swap else 0)) / Mpos μ +
      (if x.1 = 0 then H x else 0) ∂(μ.prod μ) := by
  let F1 : ℝ × ℝ → ℝ≥0∞ := fun x => if x.1 < 0 then ENNReal.ofReal x.2 / Mpos μ * H x else 0
  let F2 : ℝ × ℝ → ℝ≥0∞ := fun x => if 0 < x.1 then ENNReal.ofReal (-x.2) / Mpos μ * H x else 0
  let F3 : ℝ × ℝ → ℝ≥0∞ := fun x => if x.1 = 0 then H x else 0
  have m1 : Measurable F1 := Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    (((ENNReal.measurable_ofReal.comp measurable_snd).div_const _).mul hH) measurable_const
  have m2 : Measurable F2 := Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (((ENNReal.measurable_ofReal.comp measurable_snd.neg).div_const _).mul hH) measurable_const
  have m3 : Measurable F3 := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    hH measurable_const
  have e : ∀ x, kk μ x * H x = F1 x + F2 x + F3 x := by
    intro x
    simp only [kk, F1, F2, F3]
    rcases lt_trichotomy x.1 0 with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have e' : ∀ x : ℝ × ℝ, ((if x.1 < 0 then ENNReal.ofReal x.2 * H x else 0) +
      (if 0 < x.2 then ENNReal.ofReal (-x.1) * H x.swap else 0)) / Mpos μ +
      (if x.1 = 0 then H x else 0) = F1 x + F2 x.swap + F3 x := by
    intro x
    simp only [F1, F2, F3, Prod.fst_swap, Prod.snd_swap]
    split_ifs <;> simp only [div_eq_mul_inv, zero_add, add_zero, zero_mul] <;> ring
  calc ∫⁻ x, kk μ x * H x ∂(μ.prod μ) = ∫⁻ x, F1 x + F2 x + F3 x ∂(μ.prod μ) :=
        lintegral_congr e
    _ = ∫⁻ x, F1 x ∂(μ.prod μ) + ∫⁻ x, F2 x ∂(μ.prod μ) + ∫⁻ x, F3 x ∂(μ.prod μ) := by
        rw [lintegral_add_right _ m3, lintegral_add_right _ m2]
    _ = ∫⁻ x, F1 x ∂(μ.prod μ) + ∫⁻ x, F2 x.swap ∂(μ.prod μ) + ∫⁻ x, F3 x ∂(μ.prod μ) := by
        rw [lintegral_prod_swap F2]
    _ = ∫⁻ x, F1 x + F2 x.swap + F3 x ∂(μ.prod μ) := by
        have m2s : Measurable (fun x : ℝ × ℝ => F2 x.swap) := m2.comp measurable_swap
        rw [lintegral_add_right _ m3, lintegral_add_right _ m2s]
    _ = _ := lintegral_congr (fun x => (e' x).symm)

lemma law {A : Set ℝ} (hA : MeasurableSet A) : PP μ (gg ⁻¹' A) = PP μ (gg' ⁻¹' A) := by
  have hS : MeasurableSet (gg ⁻¹' A) := gg_meas hA
  have hS' : MeasurableSet (gg' ⁻¹' A) := gg'_meas hA
  rw [PP_apply hS, PP_apply hS', expand _ (measurable_measure_prodMk_left hS),
    expand _ (measurable_measure_prodMk_left hS')]
  refine lintegral_congr (fun x => ?_)
  obtain ⟨a, b⟩ := x
  change ((if a < 0 then ENNReal.ofReal b * U {w | a + w * b ∈ A} else 0) +
      (if 0 < b then ENNReal.ofReal (-a) * U {w | b + w * a ∈ A} else 0)) / Mpos μ +
      (if a = 0 then U {w | a + w * b ∈ A} else 0) =
    ((if a < 0 then ENNReal.ofReal b * U {w | w * b ∈ A} else 0) +
      (if 0 < b then ENNReal.ofReal (-a) * U {w | w * a ∈ A} else 0)) / Mpos μ +
      (if a = 0 then U {w | w * b ∈ A} else 0)
  have h3 : (if a = 0 then U {w | a + w * b ∈ A} else 0) =
      (if a = 0 then U {w | w * b ∈ A} else 0) := by
    split_ifs with h
    · subst h; simp
    · rfl
  rw [h3]
  by_cases hab : a < 0 ∧ 0 < b
  · rw [if_pos hab.1, if_pos hab.2, if_pos hab.1, if_pos hab.2, key hA hab.1 hab.2]
  · have z1 : ∀ X : ℝ≥0∞, (if a < 0 then ENNReal.ofReal b * X else 0) = 0 := by
      intro X; split_ifs with h1
      · rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp fun hb => hab ⟨h1, hb⟩), zero_mul]
      · rfl
    have z2 : ∀ X : ℝ≥0∞, (if 0 < b then ENNReal.ofReal (-a) * X else 0) = 0 := by
      intro X; split_ifs with h1
      · rw [ENNReal.ofReal_eq_zero.mpr (by linarith [not_lt.mp fun ha => hab ⟨ha, h1⟩]), zero_mul]
      · rfl
    rw [z1, z2, z1, z2]

lemma law_map : (PP μ).map gg = (PP μ).map gg' := by
  ext A hA
  rw [Measure.map_apply gg_meas hA, Measure.map_apply gg'_meas hA, law hA]

lemma diff_map (h : Good μ) : (PP μ).map (fun ω => gg ω - gg' ω) = μ := by
  have e : (fun ω => gg ω - gg' ω) = Prod.fst ∘ Prod.fst := by
    funext ω; simp [gg, gg']
  haveI := rho_prob h
  rw [e, ← Measure.map_map measurable_fst measurable_fst, PP, Measure.map_fst_prod, measure_univ,
    one_smul, rho_fst h]


/-! ### Moments -/

lemma rpow_le_one_add {r p t : ℝ} (hr0 : 0 ≤ r) (hrp : r ≤ p) (ht : 0 ≤ t) : t ^ r ≤ 1 + t ^ p := by
  rcases le_total t 1 with h | h
  · have := Real.rpow_le_one ht h hr0; have := Real.rpow_nonneg ht p; linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hrp; linarith

omit [IsProbabilityMeasure μ] in
lemma kk_le (x : ℝ × ℝ) : kk μ x ≤ (Mpos μ)⁻¹ * ENNReal.ofReal |x.2| + 1 := by
  unfold kk; split_ifs
  · rw [div_eq_mul_inv, mul_comm]
    exact le_add_right (by gcongr; exact le_abs_self _)
  · rw [div_eq_mul_inv, mul_comm]
    exact le_add_right (by gcongr; exact neg_le_abs _)
  · exact le_add_self

/-- `E|g'|^q < ∞` for `0 ≤ q ≤ p - 1` -/
lemma gg'_int (h : Good μ) {p q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p - 1)
    (hpint : Integrable (fun x => |x| ^ p) μ) : Integrable (fun ω => |gg' ω| ^ q) (PP μ) := by
  have := rho_prob h
  obtain ⟨h0, -, -⟩ := h
  set Y : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (1 + |z| ^ p) with hYdef
  have hYm : Measurable Y := by rw [hYdef]; fun_prop
  have hY : ∫⁻ z, Y z ∂μ < ∞ := ((integrable_const (1:ℝ)).add hpint).lintegral_lt_top
  have hpt : ∀ z : ℝ, ENNReal.ofReal |z| * ENNReal.ofReal (|z| ^ q) ≤ Y z ∧
      ENNReal.ofReal (|z| ^ q) ≤ Y z := by
    intro z; constructor
    · rw [← ENNReal.ofReal_mul (abs_nonneg _)]; apply ENNReal.ofReal_le_ofReal
      have : |z| * |z| ^ q = |z| ^ (q + 1) := by
        rw [Real.rpow_add_one' (abs_nonneg _) (by linarith), mul_comm]
      rw [this]; exact rpow_le_one_add (by linarith) (by linarith) (abs_nonneg _)
    · apply ENNReal.ofReal_le_ofReal; exact rpow_le_one_add hq0 (by linarith) (abs_nonneg _)
  have hgm : Measurable fun ω => |gg' ω| ^ q := by unfold gg'; fun_prop
  refine ⟨hgm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => by positivity)]
  calc ∫⁻ ω, ENNReal.ofReal (|gg' ω| ^ q) ∂PP μ
      = ∫⁻ x, ∫⁻ w, ENNReal.ofReal (|gg' (x, w)| ^ q) ∂U ∂rho μ :=
        lintegral_prod _ (ENNReal.measurable_ofReal.comp hgm).aemeasurable
    _ ≤ ∫⁻ x, ENNReal.ofReal (|x.2| ^ q) ∂rho μ := by
        refine lintegral_mono (fun x => ?_)
        calc ∫⁻ w, ENNReal.ofReal (|gg' (x, w)| ^ q) ∂U
            ≤ ∫⁻ w in Icc (0:ℝ) 1, ENNReal.ofReal (|x.2| ^ q) := by
              refine setLIntegral_mono measurable_const (fun w hw => ?_)
              apply ENNReal.ofReal_le_ofReal
              refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0
              simp only [gg']; rw [abs_mul, abs_of_nonneg hw.1]
              exact mul_le_of_le_one_left (abs_nonneg _) hw.2
          _ = ENNReal.ofReal (|x.2| ^ q) := by
              rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    _ = ∫⁻ x, kk μ x * ENNReal.ofReal (|x.2| ^ q) ∂(μ.prod μ) := by
        rw [rho, lintegral_withDensity_eq_lintegral_mul _ (kk_meas μ) (by fun_prop)]; rfl
    _ ≤ ∫⁻ x, ((Mpos μ)⁻¹ + 1) * Y x.2 ∂(μ.prod μ) := by
        refine lintegral_mono (fun x => ?_)
        calc kk μ x * ENNReal.ofReal (|x.2| ^ q)
            ≤ ((Mpos μ)⁻¹ * ENNReal.ofReal |x.2| + 1) * ENNReal.ofReal (|x.2| ^ q) := by
              gcongr; exact kk_le x
          _ = (Mpos μ)⁻¹ * (ENNReal.ofReal |x.2| * ENNReal.ofReal (|x.2| ^ q)) +
              ENNReal.ofReal (|x.2| ^ q) := by ring
          _ ≤ (Mpos μ)⁻¹ * Y x.2 + Y x.2 := by
              gcongr
              · exact (hpt x.2).1
              · exact (hpt x.2).2
          _ = ((Mpos μ)⁻¹ + 1) * Y x.2 := by ring
    _ = ((Mpos μ)⁻¹ + 1) * ∫⁻ z, Y z ∂μ := by
        rw [lintegral_prod (fun x : ℝ × ℝ => ((Mpos μ)⁻¹ + 1) * Y x.2)
          ((hYm.comp measurable_snd).const_mul _).aemeasurable]
        dsimp only
        rw [lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hYm]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr h0), ENNReal.one_lt_top⟩) hY

/-- `E|g|^q < ∞` follows from `E|g'|^q < ∞` and `g =d g'` -/
lemma gg_int {q : ℝ} (hq : Integrable (fun ω => |gg' ω| ^ q) (PP μ)) :
    Integrable (fun ω => |gg ω| ^ q) (PP μ) := by
  have hm : Measurable fun y : ℝ => |y| ^ q := by fun_prop
  have h1 : Integrable (fun y : ℝ => |y| ^ q) ((PP μ).map gg') :=
    (integrable_map_measure hm.aestronglyMeasurable gg'_meas.aemeasurable).mpr hq
  rw [← law_map] at h1
  exact (integrable_map_measure hm.aestronglyMeasurable gg_meas.aemeasurable).mp h1

/-! ### The hypotheses of `Good` from `f ∈ L^1`, `E f = 0` -/

lemma Mpos_ne_top (hi : Integrable (fun x => x) μ) : Mpos μ ≠ ∞ := hi.lintegral_lt_top.ne

lemma neg_eq (hi : Integrable (fun x => x) μ) (hm : ∫ x, x ∂μ = 0) :
    ∫⁻ x, ENNReal.ofReal (-x) ∂μ = Mpos μ := by
  have e := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
  rw [hm] at e
  have h2 : ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞ := by
    have := hi.neg.lintegral_lt_top; exact this.ne
  rw [← ENNReal.toReal_eq_toReal_iff' h2 (Mpos_ne_top hi)]
  unfold Mpos; linarith

lemma dirac_of (hi : Integrable (fun x => x) μ) (hm : ∫ x, x ∂μ = 0) (h0 : Mpos μ = 0) :
    μ = Measure.dirac 0 := by
  have hn := neg_eq hi hm
  rw [h0] at hn
  have a1 := (lintegral_eq_zero_iff (f := fun x : ℝ => ENNReal.ofReal x) (by fun_prop)).mp h0
  have a2 := (lintegral_eq_zero_iff (f := fun x : ℝ => ENNReal.ofReal (-x)) (by fun_prop)).mp hn
  have hae : (fun x : ℝ => x) =ᵐ[μ] fun _ => (0:ℝ) := by
    filter_upwards [a1, a2] with x h1 h2
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h1 h2
    linarith
  calc μ = μ.map (fun x => x) := Measure.map_id'.symm
    _ = μ.map (fun _ => (0:ℝ)) := Measure.map_congr hae
    _ = Measure.dirac 0 := by rw [Measure.map_const, measure_univ, one_smul]

end construction

/-! ### Main theorems -/

/-- **Proposition dep:point:lp, part (a)** (Lemmas depP:point:propkernel and depP:point:lpa).
For a mean-zero `f ∈ L^p` (`p ≥ 1`) with law `μ`, there is ONE pair `g =d g'` on a probability space
with `g - g' =d f` such that `g, g' ∈ L^q` for every `0 ≤ q ≤ p - 1`. -/
theorem lp_exist {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x => x) μ) (hmean : ∫ x, x ∂μ = 0)
    (hpint : Integrable (fun x => |x| ^ p) μ) :
    ∃ (P : Measure ((ℝ × ℝ) × ℝ)) (g g' : (ℝ × ℝ) × ℝ → ℝ),
      IsProbabilityMeasure P ∧ Measurable g ∧ Measurable g' ∧
      P.map g = P.map g' ∧ P.map (fun ω => g ω - g' ω) = μ ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ p - 1 →
        Integrable (fun ω => |g ω| ^ q) P ∧ Integrable (fun ω => |g' ω| ^ q) P := by
  have _hp := hp
  by_cases h0 : Mpos μ = 0
  · refine ⟨Measure.dirac ((0, 0), 0), fun _ => 0, fun _ => 0, inferInstance, measurable_const,
      measurable_const, rfl, ?_, fun q _ _ => ⟨integrable_const _, integrable_const _⟩⟩
    simp only [sub_self]
    rw [dirac_of hint hmean h0, Measure.map_const, measure_univ, one_smul]
  · have hG : Good μ := ⟨h0, Mpos_ne_top hint, neg_eq hint hmean⟩
    refine ⟨PP μ, gg, gg', PP_prob hG, gg_meas, gg'_meas, law_map, diff_map hG,
      fun q hq0 hqp => ?_⟩
    have h' := gg'_int hG hq0 hqp hpint
    exact ⟨gg_int h', h'⟩

/-- the document's "`g ∈ L^q`": `E|g|^q < ∞`, and for `q ≤ 0` no integrability is required -/
def InLq {Ω : Type*} [MeasurableSpace Ω] (q : ℝ) (P : Measure Ω) (g : Ω → ℝ) : Prop :=
  0 < q → Integrable (fun ω => |g ω| ^ q) P

/-- **part (a), in the form of the document** (every real `q ≤ p - 1`, `Ω : Type`, as in `lp_fail`) -/
theorem lp_exist_le {p q : ℝ} (hp : 1 ≤ p) (hq : q ≤ p - 1) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun x => x) μ) (hmean : ∫ x, x ∂μ = 0)
    (hpint : Integrable (fun x => |x| ^ p) μ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (g g' : Ω → ℝ),
      IsProbabilityMeasure P ∧ Measurable g ∧ Measurable g' ∧
      P.map g = P.map g' ∧ P.map (fun ω => g ω - g' ω) = μ ∧ InLq q P g ∧ InLq q P g' := by
  obtain ⟨P, g, g', hP, hg, hg', hl, hd, hi⟩ := lp_exist hp μ hint hmean hpint
  exact ⟨_, inferInstance, P, g, g', hP, hg, hg', hl, hd, fun hq0 => (hi q hq0.le hq).1,
    fun hq0 => (hi q hq0.le hq).2⟩

/-- **part (a), `MemLp` form**: `f ∈ L^p` as `MemLp id (ofReal p) μ`, conclusion `g, g' ∈ L^q`
as `MemLp _ (ofReal q) P`, for `0 < q ≤ p - 1`. -/
theorem lp_exist_memLp {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hqp : q ≤ p - 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hL : MemLp (fun x : ℝ => x) (ENNReal.ofReal p) μ) (hmean : ∫ x, x ∂μ = 0) :
    ∃ (P : Measure ((ℝ × ℝ) × ℝ)) (g g' : (ℝ × ℝ) × ℝ → ℝ),
      IsProbabilityMeasure P ∧ Measurable g ∧ Measurable g' ∧
      P.map g = P.map g' ∧ P.map (fun ω => g ω - g' ω) = μ ∧
      MemLp g (ENNReal.ofReal q) P ∧ MemLp g' (ENNReal.ofReal q) P := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hint : Integrable (fun x : ℝ => x) μ := hL.integrable (ENNReal.one_le_ofReal.mpr hp)
  have hpint : Integrable (fun x : ℝ => |x| ^ p) μ := by
    have := (integrable_norm_rpow_iff hL.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top).mpr hL
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ p)] using this
  obtain ⟨P, g, g', hP, hg, hg', hl, hd, hi⟩ := lp_exist hp μ hint hmean hpint
  have conv : ∀ h : (ℝ × ℝ) × ℝ → ℝ, Measurable h → Integrable (fun ω => |h ω| ^ q) P →
      MemLp h (ENNReal.ofReal q) P := by
    intro h hh hI
    refine (integrable_norm_rpow_iff hh.aestronglyMeasurable hq0 ENNReal.ofReal_ne_top).mp ?_
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using hI
  exact ⟨P, g, g', hP, hg, hg', hl, hd, conv g hg (hi q hq.le hqp).1, conv g' hg' (hi q hq.le hqp).2⟩

end DepPointLpExist

#print axioms DepPointLpExist.lp_exist
#print axioms DepPointLpExist.lp_exist_le
#print axioms DepPointLpExist.lp_exist_memLp
