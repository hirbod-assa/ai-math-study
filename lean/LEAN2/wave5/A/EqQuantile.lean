/-
EqQuantile: an atomless probability space carries a uniform random variable, and it can be chosen
comonotone with any given real random variable (quantile coupling). Infrastructure for
eq:rdu:price (Lemma "quantile transform" of APPROACH/proofs/eq.tex, eqP:rdu:unif). Claude, wave 5,
11 Dec 2026.

Document: "Let P be atomless. For every random variable Z with distribution function F there is V
uniform on (0,1) with Z = F^{-1}(V) a.s." Here "atomless" is the document's definition
(EqAtomless.Atomless: every event of positive probability contains an event of strictly smaller
positive probability).

Proved here:
* `exists_coupling` : P probability, atomless, q measurable real. There is a measurable V with
  values in [0,1], law P.map V = Lebesgue measure on (0,1) (uniform), and, for every a in (0,1), a
  threshold c with q <= c on {V < a} and q >= c on {V > a} (everywhere, not only a.s.): V and q are
  comonotone. (c = F^{-1}(a), the left quantile of q.)
* `exists_uniform` : atomless P carries a uniform random variable (the converse of
  EqUniformLaw.atomless_of_uniform); so Assumption ER for constant total wealth is equivalent to
  "P atomless", as the document states.
* `quantile_transform` : the document's lemma itself, q = F_q^{-1}(V) almost surely, with
  F_q^{-1} = EqUniformLaw.quantile (P.map q).

Construction (differs from the written proof, which builds a conditionally uniform variable on every
atom of the law of q and glues): a nested family of events G(k,i), i/2^k a dyadic number, with
P(G(k,i)) = i/2^k and {q < F^{-1}(i/2^k)} ⊆ G(k,i) ⊆ {q <= F^{-1}(i/2^k)}, built level by level by
EqAtomless.divide; V(ω) = inf {i/2^k : ω ∈ G(k,i)}.
-/
import EqAtomless
import EqUniformLaw

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace EqQuantile

variable {Ω : Type*} [MeasurableSpace Ω]

/-- one interpolation step: a measurable set between `A ⊆ B` and between `Lo ⊆ Hi`, of prescribed
measure -/
lemma mid_exists (P : Measure Ω) [IsFiniteMeasure P] (ha : EqAtomless.Atomless P)
    {A B Lo Hi : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hLo : MeasurableSet Lo)
    (hHi : MeasurableSet Hi) (hAB : A ⊆ B) (hLH : Lo ⊆ Hi) (hAH : A ⊆ Hi) (hLB : Lo ⊆ B)
    (hAL : A ⊆ Lo ∨ Lo ⊆ A) (hHB : Hi ⊆ B ∨ B ⊆ Hi) {r : ℝ}
    (h1 : P.real A ≤ r) (h2 : P.real Lo ≤ r) (h3 : r ≤ P.real B) (h4 : r ≤ P.real Hi) :
    ∃ M, MeasurableSet M ∧ A ⊆ M ∧ M ⊆ B ∧ Lo ⊆ M ∧ M ⊆ Hi ∧ P.real M = r := by
  set L := A ∪ Lo with hLdef
  set U := B ∩ Hi with hUdef
  have hL : MeasurableSet L := hA.union hLo
  have hU : MeasurableSet U := hB.inter hHi
  have hLU : L ⊆ U := union_subset (subset_inter hAB hAH) (subset_inter hLB hLH)
  have hPL : P.real L ≤ r := by
    rcases hAL with h | h
    · rw [show L = Lo from union_eq_right.2 h]; exact h2
    · rw [show L = A from union_eq_left.2 h]; exact h1
  have hPU : r ≤ P.real U := by
    rcases hHB with h | h
    · rw [show U = Hi from inter_eq_right.2 h]; exact h4
    · rw [show U = B from inter_eq_left.2 h]; exact h3
  have hdiff : P.real (U \ L) = P.real U - P.real L := measureReal_sdiff hLU hL
  obtain ⟨T, hTs, hTm, hTr⟩ := EqAtomless.divide P ha (hU.diff hL) (r := r - P.real L)
    (by linarith) (by rw [hdiff]; linarith)
  have hdis : Disjoint L T := disjoint_left.2 fun ω hl ht => (hTs ht).2 hl
  have hLT : L ∪ T ⊆ U := union_subset hLU (hTs.trans sdiff_subset)
  refine ⟨L ∪ T, hL.union hTm, subset_union_left.trans subset_union_left,
    hLT.trans inter_subset_left, subset_union_right.trans subset_union_left,
    hLT.trans inter_subset_right, ?_⟩
  rw [measureReal_union hdis hTm, hTr]; ring

section construction

variable (P : Measure Ω) (q : Ω → ℝ) (f : ℝ → ℝ)

open Classical in
/-- the chosen interpolating set (∅ if none exists) -/
noncomputable def midSet (A B : Set Ω) (c r : ℝ) : Set Ω :=
  if h : ∃ M, MeasurableSet M ∧ A ⊆ M ∧ M ⊆ B ∧ {ω | q ω < c} ⊆ M ∧ M ⊆ {ω | q ω ≤ c} ∧
      P.real M = r then h.choose else ∅

/-- the dyadic family `G(k,i)`, `P(G(k,i)) = i/2^k` -/
noncomputable def fam : ℕ → ℕ → Set Ω
  | 0, i => if i = 0 then ∅ else univ
  | k+1, i => if 2^(k+1) ≤ i then univ else if i % 2 = 0 then fam k (i/2) else
      midSet P q (fam k (i/2)) (fam k (i/2+1)) (f ((i:ℝ)/2^(k+1))) ((i:ℝ)/2^(k+1))

/-- invariant of level `k` -/
structure Inv (k : ℕ) : Prop where
  meas : ∀ i, MeasurableSet (fam P q f k i)
  prob : ∀ i : ℕ, i ≤ 2^k → P.real (fam P q f k i) = (i:ℝ)/2^k
  mono : Monotone (fam P q f k)
  lo : ∀ i : ℕ, 0 < i → i < 2^k → {ω | q ω < f ((i:ℝ)/2^k)} ⊆ fam P q f k i
  hi : ∀ i : ℕ, 0 < i → i < 2^k → fam P q f k i ⊆ {ω | q ω ≤ f ((i:ℝ)/2^k)}
  zero : fam P q f k 0 = ∅
  top : ∀ i : ℕ, 2^k ≤ i → fam P q f k i = univ

lemma fam_succ_top {k i : ℕ} (h : 2^(k+1) ≤ i) : fam P q f (k+1) i = univ := by
  simp only [fam, if_pos h]

lemma fam_succ_even {k m : ℕ} : fam P q f (k+1) (2*m) = fam P q f k m := by
  by_cases h : 2^(k+1) ≤ 2*m
  · have h1 : fam P q f (k+1) (2*m) = univ := fam_succ_top P q f h
    rw [h1]
    -- level k: also top
    have hm : 2^k ≤ m := by rw [pow_succ] at h; omega
    induction k generalizing m with
    | zero => simp only [fam]; rw [if_neg (by omega)]
    | succ k _ => simp only [fam]; rw [if_pos hm]
  · simp only [fam, if_neg h]
    rw [if_pos (by omega), show 2*m/2 = m by omega]

lemma fam_succ_odd {k m : ℕ} (h : 2*m+1 < 2^(k+1)) : fam P q f (k+1) (2*m+1) =
    midSet P q (fam P q f k m) (fam P q f k (m+1)) (f (((2*m+1:ℕ):ℝ)/2^(k+1)))
      (((2*m+1:ℕ):ℝ)/2^(k+1)) := by
  simp only [fam, if_neg (not_le.2 h)]
  rw [if_neg (by omega), show (2*m+1)/2 = m by omega]

variable {P q f}

lemma inv_zero [IsProbabilityMeasure P] : Inv P q f 0 := by
  refine ⟨fun i => ?_, fun i hi => ?_, fun i j hij => ?_, fun i h0 h1 => ?_, fun i h0 h1 => ?_,
    ?_, fun i hi => ?_⟩
  · simp only [fam]; split_ifs <;> simp
  · simp only [fam]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp
    · have : i = 1 := by simp at hi; omega
      subst this; simp
  · simp only [fam]
    split_ifs <;> simp_all
  · have : i < 1 := by simpa using h1
    omega
  · have : i < 1 := by simpa using h1
    omega
  · simp [fam]
  · simp only [fam]; rw [if_neg (by simp at hi; omega)]

end construction

section step

variable {P : Measure Ω} [IsProbabilityMeasure P] {q : Ω → ℝ} {f : ℝ → ℝ}

/-- hypotheses on the thresholds `f` (satisfied by the left quantile of `q`) -/
structure Thr (P : Measure Ω) (q : Ω → ℝ) (f : ℝ → ℝ) : Prop where
  meas_q : Measurable q
  mono : ∀ r s : ℝ, 0 < r → r ≤ s → s < 1 → f r ≤ f s
  lo : ∀ r : ℝ, 0 < r → r < 1 → P.real {ω | q ω < f r} ≤ r
  hi : ∀ r : ℝ, 0 < r → r < 1 → r ≤ P.real {ω | q ω ≤ f r}
  left : ∀ a z : ℝ, 0 < a → a < 1 → (∀ r, 0 < r → r < a → f r ≤ z) → f a ≤ z

lemma dy_pos {k i : ℕ} (h : 0 < i) : 0 < (i:ℝ)/2^k := by
  have : (0:ℝ) < i := by exact_mod_cast h
  positivity

lemma dy_lt_one {k i : ℕ} (h : i < 2^k) : (i:ℝ)/2^k < 1 := by
  rw [div_lt_one (by positivity)]; exact_mod_cast h

lemma dy_even (k m : ℕ) : ((2*m:ℕ):ℝ)/2^(k+1) = (m:ℝ)/2^k := by
  push_cast; rw [pow_succ]; field_simp

lemma odd_bounds (k m : ℕ) : (m:ℝ)/2^k < ((2*m+1:ℕ):ℝ)/2^(k+1) ∧
    ((2*m+1:ℕ):ℝ)/2^(k+1) < ((m+1:ℕ):ℝ)/2^k := by
  push_cast
  rw [pow_succ]
  have h2 : (0:ℝ) < 2^k := by positivity
  constructor
  · rw [div_lt_div_iff₀ h2 (by positivity)]; nlinarith
  · rw [div_lt_div_iff₀ (by positivity) h2]; nlinarith

lemma odd_spec (ha : EqAtomless.Atomless P) (hT : Thr P q f) {k m : ℕ} (hI : Inv P q f k)
    (h : 2*m+1 < 2^(k+1)) :
    MeasurableSet (fam P q f (k+1) (2*m+1)) ∧ fam P q f k m ⊆ fam P q f (k+1) (2*m+1) ∧
    fam P q f (k+1) (2*m+1) ⊆ fam P q f k (m+1) ∧
    {ω | q ω < f (((2*m+1:ℕ):ℝ)/2^(k+1))} ⊆ fam P q f (k+1) (2*m+1) ∧
    fam P q f (k+1) (2*m+1) ⊆ {ω | q ω ≤ f (((2*m+1:ℕ):ℝ)/2^(k+1))} ∧
    P.real (fam P q f (k+1) (2*m+1)) = ((2*m+1:ℕ):ℝ)/2^(k+1) := by
  set r := ((2*m+1:ℕ):ℝ)/2^(k+1) with hr
  have hm : m < 2^k := by rw [pow_succ] at h; omega
  obtain ⟨hmr, hrm⟩ := odd_bounds k m
  rw [← hr] at hmr hrm
  have hr0 : 0 < r := dy_pos (by omega)
  have hr1 : r < 1 := dy_lt_one h
  have hLo : MeasurableSet {ω | q ω < f r} := measurableSet_lt hT.meas_q measurable_const
  have hHi : MeasurableSet {ω | q ω ≤ f r} := measurableSet_le hT.meas_q measurable_const
  have hAH : fam P q f k m ⊆ {ω | q ω ≤ f r} := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, hI.zero]; exact empty_subset _
    · exact (hI.hi m h0 hm).trans fun ω (hω : q ω ≤ _) =>
        show q ω ≤ f r from hω.trans (hT.mono _ _ (dy_pos h0) hmr.le hr1)
  have hLB : {ω | q ω < f r} ⊆ fam P q f k (m+1) := by
    by_cases he : m + 1 = 2^k
    · rw [hI.top (m+1) he.ge]; exact subset_univ _
    · have hlt : m+1 < 2^k := by omega
      exact Subset.trans (fun ω (hω : q ω < f r) => show q ω < f (((m+1:ℕ):ℝ)/2^k) from
        lt_of_lt_of_le hω (hT.mono _ _ hr0 hrm.le (dy_lt_one hlt)))
        (hI.lo (m+1) (by omega) hlt)
  have hAL : fam P q f k m ⊆ {ω | q ω < f r} ∨ {ω | q ω < f r} ⊆ fam P q f k m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · left; rw [h0, hI.zero]; exact empty_subset _
    · rcases (hT.mono _ _ (dy_pos h0) hmr.le hr1).lt_or_eq with hlt | heq
      · left
        exact (hI.hi m h0 hm).trans fun ω (hω : q ω ≤ _) => show q ω < f r from
          lt_of_le_of_lt hω hlt
      · right
        rw [← heq]; exact hI.lo m h0 hm
  have hHB : {ω | q ω ≤ f r} ⊆ fam P q f k (m+1) ∨ fam P q f k (m+1) ⊆ {ω | q ω ≤ f r} := by
    by_cases he : m + 1 = 2^k
    · left; rw [hI.top (m+1) he.ge]; exact subset_univ _
    · have hlt : m+1 < 2^k := by omega
      rcases (hT.mono _ _ hr0 hrm.le (dy_lt_one hlt)).lt_or_eq with hl | heq
      · left
        exact Subset.trans (fun ω (hω : q ω ≤ f r) => show q ω < f (((m+1:ℕ):ℝ)/2^k) from
          lt_of_le_of_lt hω hl) (hI.lo (m+1) (by omega) hlt)
      · right
        rw [heq]; exact hI.hi (m+1) (by omega) hlt
  have h1 : P.real (fam P q f k m) ≤ r := by rw [hI.prob m hm.le]; exact hmr.le
  have h3 : r ≤ P.real (fam P q f k (m+1)) := by rw [hI.prob (m+1) (by omega)]; exact hrm.le
  have hex := mid_exists P ha (hI.meas m) (hI.meas (m+1)) hLo hHi (hI.mono (Nat.le_succ m))
    (fun ω (hω : q ω < f r) => show q ω ≤ f r from hω.le) hAH hLB hAL hHB h1 (hT.lo r hr0 hr1) h3
    (hT.hi r hr0 hr1)
  rw [fam_succ_odd P q f h, midSet, dif_pos hex]
  exact hex.choose_spec

lemma inv_succ (ha : EqAtomless.Atomless P) (hT : Thr P q f) {k : ℕ} (hI : Inv P q f k) :
    Inv P q f (k+1) := by
  have even_lt : ∀ m, 2*m < 2^(k+1) → m < 2^k := fun m h => by rw [pow_succ] at h; omega
  refine ⟨fun i => ?_, fun i hi => ?_, ?_, fun i h0 h1 => ?_, fun i h0 h1 => ?_, ?_, fun i hi => ?_⟩
  · by_cases ht : 2^(k+1) ≤ i
    · rw [fam_succ_top P q f ht]; exact MeasurableSet.univ
    · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [fam_succ_even]; exact hI.meas m
      · exact (odd_spec ha hT hI (not_le.1 ht)).1
  · by_cases ht : 2^(k+1) ≤ i
    · have : i = 2^(k+1) := le_antisymm hi ht
      rw [fam_succ_top P q f ht, probReal_univ, this]; push_cast
      rw [div_self (by positivity)]
    · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [fam_succ_even, hI.prob m (even_lt m (not_le.1 ht)).le, dy_even]
      · exact (odd_spec ha hT hI (not_le.1 ht)).2.2.2.2.2
  · refine monotone_nat_of_le_succ fun i => ?_
    by_cases ht : 2^(k+1) ≤ i+1
    · rw [fam_succ_top P q f ht]; exact subset_univ _
    · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [fam_succ_even]; exact (odd_spec ha hT hI (not_le.1 ht)).2.1
      · rw [show 2*m+1+1 = 2*(m+1) by ring, fam_succ_even]
        exact (odd_spec ha hT hI (by omega)).2.2.1
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [fam_succ_even, dy_even]; exact hI.lo m (by omega) (even_lt m h1)
    · exact (odd_spec ha hT hI h1).2.2.2.1
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [fam_succ_even, dy_even]; exact hI.hi m (by omega) (even_lt m h1)
    · exact (odd_spec ha hT hI h1).2.2.2.2.1
  · rw [show (0:ℕ) = 2*0 by rfl, fam_succ_even]; exact hI.zero
  · exact fam_succ_top P q f hi

lemma inv_all (ha : EqAtomless.Atomless P) (hT : Thr P q f) (k : ℕ) : Inv P q f k := by
  induction k with
  | zero => exact inv_zero
  | succ k ih => exact inv_succ ha hT ih

lemma fam_lift (k m j : ℕ) : fam P q f (k+j) (m * 2^j) = fam P q f k m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show k + (j+1) = (k+j)+1 by ring, show m * 2^(j+1) = 2*(m*2^j) by ring, fam_succ_even, ih]

lemma fam_sub (ha : EqAtomless.Atomless P) (hT : Thr P q f) {k i k' i' : ℕ}
    (h : (i:ℝ)/2^k ≤ (i':ℝ)/2^k') : fam P q f k i ⊆ fam P q f k' i' := by
  rw [← fam_lift k i k', ← fam_lift k' i' k, show k' + k = k + k' by ring]
  apply (inv_all ha hT (k+k')).mono
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  exact_mod_cast h

end step

section V

variable (P : Measure Ω) (q : Ω → ℝ) (f : ℝ → ℝ)

/-- dyadic levels whose event contains `ω` -/
def dys (ω : Ω) : Set ℝ := {x | ∃ k i : ℕ, x = (i:ℝ)/2^k ∧ ω ∈ fam P q f k i}

/-- `V(ω) = inf {i/2^k : ω ∈ G(k,i)}` -/
noncomputable def Vf (ω : Ω) : ℝ := sInf (dys P q f ω)

variable {P q f}

lemma one_mem_dys (ω : Ω) : (1:ℝ) ∈ dys P q f ω := ⟨0, 1, by simp, by simp [fam]⟩

lemma dys_bdd (ω : Ω) : BddBelow (dys P q f ω) :=
  ⟨0, by rintro x ⟨k, i, rfl, _⟩; positivity⟩

lemma V_le {ω : Ω} {k i : ℕ} (h : ω ∈ fam P q f k i) : Vf P q f ω ≤ (i:ℝ)/2^k :=
  csInf_le (dys_bdd ω) ⟨k, i, rfl, h⟩

lemma V_lt_iff {ω : Ω} {x : ℝ} : Vf P q f ω < x ↔ ∃ k i : ℕ, (i:ℝ)/2^k < x ∧ ω ∈ fam P q f k i := by
  rw [Vf, csInf_lt_iff (dys_bdd ω) ⟨1, one_mem_dys ω⟩]
  constructor
  · rintro ⟨_, ⟨k, i, rfl, h⟩, hx⟩; exact ⟨k, i, hx, h⟩
  · rintro ⟨k, i, hx, h⟩; exact ⟨_, ⟨k, i, rfl, h⟩, hx⟩

lemma V_nonneg (ω : Ω) : 0 ≤ Vf P q f ω :=
  le_csInf ⟨1, one_mem_dys ω⟩ (by rintro x ⟨k, i, rfl, _⟩; positivity)

lemma V_le_one (ω : Ω) : Vf P q f ω ≤ 1 := csInf_le (dys_bdd ω) (one_mem_dys ω)

/-- a dyadic number strictly between `0 ≤ y < x` -/
lemma dyadic_between {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) :
    ∃ k i : ℕ, y < (i:ℝ)/2^k ∧ (i:ℝ)/2^k < x := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hyx) (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨k, ⌊y * 2^k⌋₊ + 1, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; push_cast; exact Nat.lt_floor_add_one _
  · have h1 : (⌊y * 2^k⌋₊ : ℝ) ≤ y * 2^k := Nat.floor_le (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    have h2 : (1:ℝ)/2^k = (1/2)^k := by rw [one_div_pow]
    have h3 : (2:ℝ)^k * (1/2)^k = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) k]

variable [IsProbabilityMeasure P]

lemma V_meas_Iio (ha : EqAtomless.Atomless P) (hT : Thr P q f) (x : ℝ) :
    MeasurableSet {ω | Vf P q f ω < x} := by
  have he : {ω | Vf P q f ω < x} =
      ⋃ k : ℕ, ⋃ i : ℕ, (if (i:ℝ)/2^k < x then fam P q f k i else ∅) := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, V_lt_iff]
    constructor
    · rintro ⟨k, i, hx, h⟩; exact ⟨k, i, by rw [if_pos hx]; exact h⟩
    · rintro ⟨k, i, h⟩
      by_cases hx : (i:ℝ)/2^k < x
      · rw [if_pos hx] at h; exact ⟨k, i, hx, h⟩
      · rw [if_neg hx] at h; exact absurd h (notMem_empty ω)
  rw [he]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun i => ?_
  split_ifs
  · exact (inv_all ha hT k).meas i
  · exact MeasurableSet.empty

lemma V_measurable (ha : EqAtomless.Atomless P) (hT : Thr P q f) : Measurable (Vf P q f) :=
  measurable_of_Iio fun x => V_meas_Iio ha hT x

/-- `P(V < x) = x` for `x ∈ [0,1]` -/
lemma V_prob_lt (ha : EqAtomless.Atomless P) (hT : Thr P q f) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    P.real {ω | Vf P q f ω < x} = x := by
  apply le_antisymm
  · -- upper bound: a countable directed union of events of probability `< x`
    let s : ℕ × ℕ → Set Ω := fun p => if (p.2:ℝ)/2^p.1 < x then fam P q f p.1 p.2 else ∅
    have hU : {ω | Vf P q f ω < x} = ⋃ p, s p := by
      ext ω
      simp only [mem_setOf_eq, mem_iUnion, V_lt_iff, s, Prod.exists]
      constructor
      · rintro ⟨k, i, hx, h⟩; exact ⟨k, i, by rw [if_pos hx]; exact h⟩
      · rintro ⟨k, i, h⟩
        by_cases hx : (i:ℝ)/2^k < x
        · rw [if_pos hx] at h; exact ⟨k, i, hx, h⟩
        · rw [if_neg hx] at h; exact absurd h (notMem_empty ω)
    have hsub : ∀ p p' : ℕ × ℕ, (p.2:ℝ)/2^p.1 ≤ (p'.2:ℝ)/2^p'.1 → (p'.2:ℝ)/2^p'.1 < x →
        s p ⊆ s p' := by
      intro p p' hle hlt
      simp only [s, if_pos hlt]
      split_ifs
      · exact fam_sub ha hT hle
      · exact empty_subset _
    have hd : Directed (· ⊆ ·) s := by
      intro p p'
      by_cases h1 : (p.2:ℝ)/2^p.1 < x
      · by_cases h2 : (p'.2:ℝ)/2^p'.1 < x
        · rcases le_total ((p.2:ℝ)/2^p.1) ((p'.2:ℝ)/2^p'.1) with h | h
          · exact ⟨p', hsub p p' h h2, subset_rfl⟩
          · exact ⟨p, subset_rfl, hsub p' p h h1⟩
        · exact ⟨p, subset_rfl, by simp only [s, if_neg h2]; exact empty_subset _⟩
      · exact ⟨p', by simp only [s, if_neg h1]; exact empty_subset _, subset_rfl⟩
    have hb : ∀ p, P (s p) ≤ ENNReal.ofReal x := by
      intro p
      simp only [s]
      split_ifs with h
      · have hle : p.2 ≤ 2^p.1 := by
          by_contra hc
          have : (1:ℝ) < (p.2:ℝ)/2^p.1 := by
            rw [one_lt_div (by positivity)]; exact_mod_cast not_le.1 hc
          linarith
        rw [← ofReal_measureReal, (inv_all ha hT p.1).prob p.2 hle]
        exact ENNReal.ofReal_le_ofReal h.le
      · simp
    have : P {ω | Vf P q f ω < x} ≤ ENNReal.ofReal x := by
      rw [hU, hd.measure_iUnion]; exact iSup_le hb
    exact ENNReal.toReal_le_of_le_ofReal hx0 this
  · refine le_of_forall_lt fun y hy => ?_
    rcases lt_or_ge y 0 with hy0 | hy0
    · exact lt_of_lt_of_le hy0 measureReal_nonneg
    obtain ⟨k, i, h1, h2⟩ := dyadic_between hy0 hy
    have hi : i ≤ 2^k := by
      by_contra hc
      have : (1:ℝ) < (i:ℝ)/2^k := by rw [one_lt_div (by positivity)]; exact_mod_cast not_le.1 hc
      linarith
    calc y < (i:ℝ)/2^k := h1
      _ = P.real (fam P q f k i) := ((inv_all ha hT k).prob i hi).symm
      _ ≤ _ := measureReal_mono fun ω hω => V_lt_iff.2 ⟨k, i, h2, hω⟩

/-- `P(V ≤ x) = x` for `x ∈ [0,1)` -/
lemma V_prob_le (ha : EqAtomless.Atomless P) (hT : Thr P q f) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    P.real {ω | Vf P q f ω ≤ x} = x := by
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hy : x < min (x + ε / 2) 1 := lt_min (by linarith) hx1
    have h1 : P.real {ω | Vf P q f ω ≤ x} ≤ P.real {ω | Vf P q f ω < min (x+ε/2) 1} :=
      measureReal_mono fun ω (hω : Vf P q f ω ≤ x) => show _ < _ from lt_of_le_of_lt hω hy
    have h2 : P.real {ω | Vf P q f ω < min (x+ε/2) 1} = min (x+ε/2) 1 :=
      V_prob_lt ha hT (by linarith) (min_le_right _ _)
    have h3 : min (x+ε/2) 1 ≤ x + ε/2 := min_le_left _ _
    linarith
  · have h := V_prob_lt ha hT hx0 hx1.le
    have : P.real {ω | Vf P q f ω < x} ≤ P.real {ω | Vf P q f ω ≤ x} :=
      measureReal_mono fun ω (hω : Vf P q f ω < x) => show _ ≤ _ from hω.le
    linarith

/-- `V` is uniform on `(0,1)` -/
lemma V_law (ha : EqAtomless.Atomless P) (hT : Thr P q f) :
    P.map (Vf P q f) = volume.restrict (Ioo 0 1) := by
  have hV := V_measurable ha hT
  have : IsProbabilityMeasure (P.map (Vf P q f)) := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply hV measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge a 0 with h0 | h0
  · have e1 : Vf P q f ⁻¹' Iic a = ∅ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le h0 (V_nonneg ω)
    have e2 : Iic a ∩ Ioo (0:ℝ) 1 = ∅ := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      intro h1; linarith [h1.1, h1.2.1]
    rw [e1, e2]; simp
  rcases lt_or_ge a 1 with h1 | h1
  · have e2 : Iic a ∩ Ioo (0:ℝ) 1 = Ioc 0 a := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨h, h', _⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨h, h', by linarith⟩
    rw [e2, Real.volume_Ioc, sub_zero, ← ofReal_measureReal]
    exact congrArg ENNReal.ofReal (V_prob_le ha hT h0 h1)
  · have e1 : Vf P q f ⁻¹' Iic a = univ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (V_le_one ω).trans h1
    have e2 : Iic a ∩ Ioo (0:ℝ) 1 = Ioo 0 1 := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioo]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro h; exact ⟨by linarith [h.2], h⟩
    rw [e1, e2, Real.volume_Ioo]; simp

/-- comonotone thresholds: `q ≤ f a` on `{V < a}`, `q ≥ f a` on `{V > a}` -/
lemma V_threshold (ha : EqAtomless.Atomless P) (hT : Thr P q f) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ ω, Vf P q f ω < a → q ω ≤ f a) ∧ (∀ ω, a < Vf P q f ω → f a ≤ q ω) := by
  constructor
  · intro ω hω
    obtain ⟨k, i, hi, hmem⟩ := V_lt_iff.1 hω
    have hI := inv_all ha hT k
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h, hI.zero] at hmem; exact absurd hmem (notMem_empty ω)
      · exact h
    have hik : i < 2^k := by
      by_contra hc
      have : (1:ℝ) ≤ (i:ℝ)/2^k := by rw [one_le_div (by positivity)]; exact_mod_cast not_lt.1 hc
      linarith
    exact (hI.hi i hi0 hik hmem).trans (hT.mono _ _ (dy_pos hi0) hi.le ha1)
  · intro ω hω
    refine hT.left a (q ω) ha0 ha1 fun r hr0 hra => ?_
    obtain ⟨k, i, h1, h2⟩ := dyadic_between hr0.le hra
    have hI := inv_all ha hT k
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h] at h1; simp at h1; linarith
      · exact h
    have hik : i < 2^k := by
      by_contra hc
      have : (1:ℝ) ≤ (i:ℝ)/2^k := by rw [one_le_div (by positivity)]; exact_mod_cast not_lt.1 hc
      linarith
    have hnot : ω ∉ fam P q f k i := fun hm => by linarith [V_le hm]
    have hq : ¬ q ω < f ((i:ℝ)/2^k) := fun h => hnot (hI.lo i hi0 hik h)
    exact (hT.mono _ _ hr0 h1.le (h2.trans ha1)).trans (not_lt.1 hq)

end V

section main

variable {P : Measure Ω} [IsProbabilityMeasure P] {q : Ω → ℝ}

lemma cdf_map (hq : Measurable q) (x : ℝ) : cdf (P.map q) x = P.real {ω | q ω ≤ x} := by
  have : IsProbabilityMeasure (P.map q) :=
    (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  rw [cdf_eq_real, map_measureReal_apply hq measurableSet_Iic]; rfl

/-- the left quantile of `q` satisfies the threshold hypotheses -/
lemma thr_quantile (hq : Measurable q) : Thr P q (EqUniformLaw.quantile (P.map q)) := by
  set f := EqUniformLaw.quantile (P.map q)
  have hql : ∀ u x, 0 < u → u < 1 → (f u ≤ x ↔ u ≤ P.real {ω | q ω ≤ x}) := fun u x h0 h1 => by
    rw [← cdf_map hq x]; exact EqUniformLaw.quantile_le (P.map q) ⟨h0, h1⟩
  refine ⟨hq, fun r s hr hrs hs => ?_, fun r hr0 hr1 => ?_, fun r hr0 hr1 => ?_,
    fun a z ha0 ha1 h => ?_⟩
  · exact (hql r _ hr (hrs.trans_lt hs)).2 (hrs.trans ((hql s _ (hr.trans_le hrs) hs).1 le_rfl))
  · by_contra hcon
    push_neg at hcon
    let A : ℕ → Set Ω := fun n => {ω | q ω ≤ f r - 1/((n:ℝ)+1)}
    have hAm : Monotone A := by
      intro n m hnm ω (hω : q ω ≤ f r - 1/((n:ℝ)+1))
      show q ω ≤ f r - 1/((m:ℝ)+1)
      have : 1/((m:ℝ)+1) ≤ 1/((n:ℝ)+1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
      linarith
    have hU : (⋃ n, A n) = {ω | q ω < f r} := by
      ext ω
      simp only [mem_iUnion, mem_setOf_eq, A]
      constructor
      · rintro ⟨n, hn⟩
        have : 0 < 1/((n:ℝ)+1) := by positivity
        linarith
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
        exact ⟨n, by linarith⟩
    have hlim : Tendsto (fun n => P.real (A n)) atTop (𝓝 (P.real {ω | q ω < f r})) := by
      rw [← hU]
      exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
        (tendsto_measure_iUnion_atTop hAm)
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hcon)).exists
    have := (hql r _ hr0 hr1).2 hn.le
    have : 0 < 1/((n:ℝ)+1) := by positivity
    linarith
  · exact (hql r _ hr0 hr1).1 le_rfl
  · rw [hql a z ha0 ha1]
    by_contra hcon
    push_neg at hcon
    have hc0 : 0 ≤ P.real {ω | q ω ≤ z} := measureReal_nonneg
    set c := P.real {ω | q ω ≤ z}
    have := (hql ((c + a)/2) z (by linarith) (by linarith)).1 (h _ (by linarith) (by linarith))
    linarith

/-- **Quantile coupling.** On an atomless probability space every real random variable `q` has a
comonotone uniform companion `V`. -/
theorem exists_coupling (ha : EqAtomless.Atomless P) (hq : Measurable q) :
    ∃ V : Ω → ℝ, Measurable V ∧ P.map V = volume.restrict (Ioo 0 1) ∧
      (∀ ω, 0 ≤ V ω ∧ V ω ≤ 1) ∧
      ∀ a, 0 < a → a < 1 → ∃ c : ℝ, (∀ ω, V ω < a → q ω ≤ c) ∧ (∀ ω, a < V ω → c ≤ q ω) := by
  have hT := thr_quantile (P := P) hq
  exact ⟨Vf P q _, V_measurable ha hT, V_law ha hT, fun ω => ⟨V_nonneg ω, V_le_one ω⟩,
    fun a h0 h1 => ⟨_, V_threshold ha hT h0 h1⟩⟩

/-- **Atomless ⇒ uniform** (converse of `EqUniformLaw.atomless_of_uniform`). -/
theorem exists_uniform (ha : EqAtomless.Atomless P) :
    ∃ U : Ω → ℝ, Measurable U ∧ P.map U = volume.restrict (Ioo 0 1) := by
  obtain ⟨V, hV, hlaw, -⟩ := exists_coupling (P := P) ha (measurable_const (a := (0:ℝ)))
  exact ⟨V, hV, hlaw⟩

/-- two random variables with `X ≤ Y` a.s. and the same law are a.s. equal -/
lemma ae_eq_of_le_of_map_eq {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hle : ∀ᵐ ω ∂P, X ω ≤ Y ω) (hmap : P.map X = P.map Y) : X =ᵐ[P] Y := by
  have hnull : ∀ t : ℚ, P ({ω | X ω ≤ t} \ {ω | Y ω ≤ t}) = 0 := by
    intro t
    have hA : MeasurableSet {ω | X ω ≤ t} := measurableSet_le hX measurable_const
    have hB : MeasurableSet {ω | Y ω ≤ t} := measurableSet_le hY measurable_const
    have hsub : {ω | Y ω ≤ t} ≤ᵐ[P] {ω | X ω ≤ t} := by
      filter_upwards [hle] with ω h
      exact fun hy : Y ω ≤ t => show X ω ≤ t from h.trans hy
    have heq : P {ω | X ω ≤ t} = P {ω | Y ω ≤ t} := by
      have h1 := congrArg (fun m : Measure ℝ => m (Iic (t:ℝ))) hmap
      simp only [Measure.map_apply hX measurableSet_Iic, Measure.map_apply hY measurableSet_Iic]
        at h1
      exact h1
    have hU : P ({ω | X ω ≤ t} ∪ {ω | Y ω ≤ t}) = P {ω | X ω ≤ t} :=
      measure_congr (union_ae_eq_left_iff_ae_subset.2 hsub)
    have hd := measure_sdiff (μ := P) (s₁ := {ω | X ω ≤ t} ∪ {ω | Y ω ≤ t})
      (s₂ := {ω | Y ω ≤ t}) subset_union_right hB.nullMeasurableSet (measure_ne_top P _)
    rw [union_diff_right, hU, heq, tsub_self] at hd
    exact hd
  have hlt : P {ω | X ω < Y ω} = 0 := by
    refine measure_mono_null (fun ω (hω : X ω < Y ω) => ?_) (measure_iUnion_null hnull)
    obtain ⟨t, h1, h2⟩ := exists_rat_btwn hω
    exact mem_iUnion.2 ⟨t, show X ω ≤ t from h1.le, fun h : Y ω ≤ t => absurd h (not_le.2 h2)⟩
  filter_upwards [hle, measure_eq_zero_iff_ae_notMem.1 hlt] with ω h1 h2
  exact le_antisymm h1 (not_lt.1 h2)

/-- **Quantile transform** (document's lemma eqP:rdu:unif): `q = F_q^{-1}(V)` a.s. with `V`
uniform on `(0,1)`. -/
theorem quantile_transform (ha : EqAtomless.Atomless P) (hq : Measurable q) :
    ∃ V : Ω → ℝ, Measurable V ∧ P.map V = volume.restrict (Ioo 0 1) ∧
      q =ᵐ[P] fun ω => EqUniformLaw.quantile (P.map q) (V ω) := by
  have hT := thr_quantile (P := P) hq
  set f := EqUniformLaw.quantile (P.map q)
  set V := Vf P q f
  have hV := V_measurable ha hT
  have hlaw := V_law ha hT
  have hmeasf : Measurable (fun ω => f (V ω)) :=
    (EqUniformLaw.measurable_quantile _).comp hV
  have hin : ∀ᵐ ω ∂P, V ω ∈ Ioo (0:ℝ) 1 := by
    have : (P.map V) (Ioo 0 1)ᶜ = 0 := by
      rw [hlaw, Measure.restrict_apply measurableSet_Ioo.compl]; simp
    rw [Measure.map_apply hV measurableSet_Ioo.compl] at this
    exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun ω h => by simpa using h
  have hle : ∀ᵐ ω ∂P, f (V ω) ≤ q ω := by
    filter_upwards [hin] with ω h
    exact hT.left _ _ h.1 h.2 fun r hr0 hr => (V_threshold ha hT hr0 (hr.trans h.2)).2 ω hr
  have hmap : P.map (fun ω => f (V ω)) = P.map q := by
    have : IsProbabilityMeasure (P.map q) :=
      (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
    rw [show (fun ω => f (V ω)) = f ∘ V from rfl,
      ← Measure.map_map (EqUniformLaw.measurable_quantile _) hV, hlaw,
      EqUniformLaw.quantile_map]
  exact ⟨V, hV, hlaw, (ae_eq_of_le_of_map_eq hmeasf hq hle hmap).symm⟩

#print axioms exists_coupling
#print axioms exists_uniform
#print axioms quantile_transform

end main

end EqQuantile
