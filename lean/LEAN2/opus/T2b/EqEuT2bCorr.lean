/-
eq:eu:T2b, the income correspondence F on the simplex of weights (proof of Theorem eq:eu:T2b in
APPROACH/proofs/eq.tex, section eqP:eu, first paragraph "F has non-empty convex values and a
closed graph").

For a weight vector λ and x ≥ 0 let `Ms u λ x = M(λ, x) = argmax_i λ_i u_i(x)` (a non-empty
finite set). The tie classes `E u X λ S = {ω | M(λ, X ω) = S}` partition Ω. A Borel selection
π ∈ 𝒮(λ) (π(x) ∈ Δ_n supported on M(λ, x)) is, up to the value of the income vector, the same as
a choice of one vector `w S ∈ Δ_n` supported on `S` for every tie class `S` (π(x) = w(M(λ, x)));
the income vector of π is then `Σ_S mass(λ, S) • w S` with
`mass(λ, S) = E[V_λ(X) 1{M(λ, X) = S}] / E[V_λ(X)]`.  So
  `F μ X u λ = { Σ_S mass(λ, S) • w S : w S ∈ Δ_n, supp (w S) ⊆ S }`
is the document's `F(λ)` restricted to selections that depend on x only through the tie set
`M(λ, x)` (by averaging π over each tie class every vector of the document's `F(λ)` is of this
form; that remark is not needed and not formalised: the proof only uses this F).

Proved here: `F_sub` (values in Δ_n), `F_convex`, `F_nonempty`, `F_zero` (y_i = 0 if λ_i = 0),
and `F_closed`: the graph `{(λ, y) | λ ∈ Δ_n, y ∈ F(λ)}` is closed. The closed-graph proof is
finite-dimensional (no weak* compactness): along λ^k → λ the joint masses
`J^k(S, S') = E[V_{λ^k} 1{M(λ^k, X) = S, M(λ, X) = S'}] / c(λ^k)` vanish in the limit unless
`S ⊆ S'` (upper semicontinuity of the tie sets, dominated convergence), and their sums over `S`
converge to `mass(λ, S')`; a convergent subsequence of `(w^k, J^k)` then gives a representation
of the limit income vector as an element of `F(λ)`.
-/
import EqEuT2aCore
import EqEuT2bKak

open MeasureTheory Filter Set Topology

set_option linter.unusedSectionVars false

namespace EqEuT2bFull

open EqEuS4 (J q Vmax Q)
open EqEuT2a (Δ)
open EqEuT2aFull

variable {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]

/-- `u_i(max x 0)`: agrees with `u_i` on `[0, ∞)` and is monotone (hence Borel) on `ℝ`. -/
noncomputable def ub (u : Fin n → ℝ → ℝ) (i : Fin n) (x : ℝ) : ℝ := u i (max x 0)

/-- `V_λ(x) = max_i λ_i u_i(x)` as a function of the real variable `x`. -/
noncomputable def vm (u : Fin n → ℝ → ℝ) (l : Fin n → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => l i * ub u i x

/-- `M(λ, x) = argmax_i λ_i u_i(x)`. -/
noncomputable def Ms (u : Fin n → ℝ → ℝ) (l : Fin n → ℝ) (x : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => l i * ub u i x = vm u l x

/-- `v ∈ Δ_n` supported on `S` (for `S = ∅` only `v = 0`; this class has mass `0`). -/
def Adm (S : Finset (Fin n)) (v : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ (∀ i, i ∉ S → v i = 0) ∧ (S.Nonempty → ∑ i, v i = 1)

/-- The tie class `{ω | M(λ, X ω) = S}`. -/
def E (u : Fin n → ℝ → ℝ) (X : Ω → ℝ) (l : Fin n → ℝ) (S : Finset (Fin n)) : Set Ω :=
  {ω | Ms u l (X ω) = S}

/-- `mass(λ, S) = E[V_λ(X) 1_{E S}] / E[V_λ(X)]`. -/
noncomputable def mass (μ : Measure Ω) (X : Ω → ℝ) (u : Fin n → ℝ → ℝ) (l : Fin n → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (∫ ω, (E u X l S).indicator (Vmax u l X) ω ∂μ) / ∫ ω, Vmax u l X ω ∂μ

/-- The income correspondence `F(λ)` (normalised incomes of tie-splitting selections). -/
def F (μ : Measure Ω) (X : Ω → ℝ) (u : Fin n → ℝ → ℝ) (l : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ w : Finset (Fin n) → Fin n → ℝ, (∀ S, Adm S (w S)) ∧ y = ∑ S, mass μ X u l S • w S}

/-- Default admissible vector: the unit vector of the smallest index of `S`. -/
noncomputable def e0 (S : Finset (Fin n)) : Fin n → ℝ :=
  if h : S.Nonempty then Pi.single (S.min' h) 1 else 0

theorem Adm_e0 (S : Finset (Fin n)) : Adm S (e0 S) := by
  unfold e0
  by_cases h : S.Nonempty
  · simp only [h, dite_true]
    refine ⟨fun i => ?_, fun i hi => ?_, fun _ => ?_⟩
    · by_cases hi : i = S.min' h <;> simp [hi]
    · have : i ≠ S.min' h := fun he => hi (by rw [he]; exact S.min'_mem h)
      simp [this]
    · simp
  · simp only [h, dite_false]
    exact ⟨fun _ => le_rfl, fun _ _ => rfl, fun h' => absurd h' h⟩

theorem Adm_le_one {S : Finset (Fin n)} {v : Fin n → ℝ} (h : Adm S v) (i : Fin n) : v i ≤ 1 := by
  by_cases hS : S.Nonempty
  · rw [← h.2.2 hS]
    exact Finset.single_le_sum (f := v) (fun j _ => h.1 j) (Finset.mem_univ i)
  · have : i ∉ S := fun hi => hS ⟨i, hi⟩
    rw [h.2.1 i this]
    exact zero_le_one

variable {μ : Measure Ω} {X : Ω → ℝ} {M : ℝ} {u : Fin n → ℝ → ℝ}

theorem ub_eq (hS : Setting μ X M u) (i : Fin n) (ω : Ω) : ub u i (X ω) = u i (X ω) := by
  simp only [ub, max_eq_left (hS.X_nonneg ω)]

theorem Vmax_eq_vm (hS : Setting μ X M u) (l : Fin n → ℝ) (ω : Ω) :
    Vmax u l X ω = vm u l (X ω) := by
  simp only [Vmax, vm, ub, max_eq_left (hS.X_nonneg ω)]

theorem ub_meas (hS : Setting μ X M u) (i : Fin n) : Measurable (ub u i) := by
  apply Monotone.measurable
  intro a b hab
  exact (hS.hu i).mono (hS.u_zero i) (show 0 ≤ max a 0 from le_max_right _ _)
    (show 0 ≤ max b 0 from le_max_right _ _) (max_le_max_right 0 hab)

theorem vm_meas (hS : Setting μ X M u) (l : Fin n → ℝ) : Measurable (vm u l) := by
  have h := Finset.measurable_sup' (Finset.univ_nonempty (α := Fin n))
    (f := fun i x => l i * ub u i x) (fun i _ => (ub_meas hS i).const_mul (l i))
  convert h using 1
  funext x
  simp only [vm, Finset.sup'_apply]

theorem le_vm (l : Fin n → ℝ) (x : ℝ) (i : Fin n) : l i * ub u i x ≤ vm u l x :=
  Finset.le_sup' (fun j => l j * ub u j x) (Finset.mem_univ i)

theorem mem_Ms {l : Fin n → ℝ} {x : ℝ} {i : Fin n} :
    i ∈ Ms u l x ↔ l i * ub u i x = vm u l x := by
  simp [Ms]

theorem exists_max (l : Fin n → ℝ) (x : ℝ) : ∃ j, vm u l x = l j * ub u j x := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin n))
    (fun i => l i * ub u i x)
  exact ⟨j, hj⟩

theorem Ms_nonempty (l : Fin n → ℝ) (x : ℝ) : (Ms u l x).Nonempty := by
  obtain ⟨j, hj⟩ := exists_max (u := u) l x
  exact ⟨j, mem_Ms.2 hj.symm⟩

theorem measSet_Ms (hS : Setting μ X M u) (l : Fin n → ℝ) (S : Finset (Fin n)) :
    MeasurableSet {x : ℝ | Ms u l x = S} := by
  have he : {x : ℝ | Ms u l x = S} = ⋂ i, {x | (l i * ub u i x = vm u l x ↔ i ∈ S)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro rfl i
      exact mem_Ms.symm
    · intro h
      ext i
      rw [mem_Ms]
      exact h i
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  have hm : MeasurableSet {x : ℝ | l i * ub u i x = vm u l x} :=
    measurableSet_eq_fun ((ub_meas hS i).const_mul _) (vm_meas hS l)
  by_cases hi : i ∈ S
  · have : {x : ℝ | (l i * ub u i x = vm u l x ↔ i ∈ S)} = {x | l i * ub u i x = vm u l x} := by
      ext x; simp [hi]
    rw [this]; exact hm
  · have : {x : ℝ | (l i * ub u i x = vm u l x ↔ i ∈ S)} = {x | l i * ub u i x = vm u l x}ᶜ := by
      ext x; simp [hi]
    rw [this]; exact hm.compl

theorem E_meas (hS : Setting μ X M u) (l : Fin n → ℝ) (S : Finset (Fin n)) :
    MeasurableSet (E u X l S) :=
  hS.X_meas (measSet_Ms hS l S)

theorem E_empty (l : Fin n → ℝ) : E u X l ∅ = ∅ := by
  ext ω
  simp only [E, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro h
  have := Ms_nonempty (u := u) l (X ω)
  rw [h] at this
  exact Finset.not_nonempty_empty this

theorem sum_indicator_E (l : Fin n → ℝ) (G : Ω → ℝ) (ω : Ω) :
    ∑ S, (E u X l S).indicator G ω = G ω := by
  rw [Fintype.sum_eq_single (Ms u l (X ω))]
  · exact Set.indicator_of_mem (show ω ∈ E u X l (Ms u l (X ω)) from rfl) _
  · intro S hS
    exact Set.indicator_of_notMem (fun h => hS h.symm) _

variable [IsProbabilityMeasure μ]

theorem IE_int (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) (S : Finset (Fin n)) :
    Integrable ((E u X l S).indicator (Vmax u l X)) μ :=
  (V_int hS hl).indicator (E_meas hS l S)

theorem mass_nonneg (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n))
    (S : Finset (Fin n)) : 0 ≤ mass μ X u l S :=
  div_nonneg (integral_nonneg fun ω =>
    Set.indicator_nonneg (fun ω _ => Vmax_nonneg hS hl ω) ω) (c_pos hS hl).le

theorem sum_mass (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) :
    ∑ S, mass μ X u l S = 1 := by
  unfold mass
  rw [← Finset.sum_div, ← integral_finsetSum _ (fun S _ => IE_int hS hl S)]
  simp_rw [sum_indicator_E]
  exact div_self (c_pos hS hl).ne'

theorem mass_empty (l : Fin n → ℝ) : mass μ X u l ∅ = 0 := by
  simp [mass, E_empty]

theorem mass_zero (hS : Setting μ X M u) {l : Fin n → ℝ} {i : Fin n} (hli : l i = 0)
    {S : Finset (Fin n)} (hiS : i ∈ S) : mass μ X u l S = 0 := by
  have h0 : (E u X l S).indicator (Vmax u l X) = fun _ => 0 := by
    funext ω
    by_cases h : ω ∈ E u X l S
    · rw [Set.indicator_of_mem h, Vmax_eq_vm hS]
      have hm : i ∈ Ms u l (X ω) := by
        rw [show Ms u l (X ω) = S from h]; exact hiS
      have := mem_Ms.1 hm
      rw [hli, zero_mul] at this
      exact this.symm
    · exact Set.indicator_of_notMem h _
  simp [mass, h0]

theorem F_sub (hS : Setting μ X M u) {l : Fin n → ℝ} (hl : l ∈ Δ (Fin n)) :
    F μ X u l ⊆ Δ (Fin n) := by
  rintro y ⟨w, hw, rfl⟩
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun S _ => mul_nonneg (mass_nonneg hS hl S) ((hw S).1 i)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    refine (Finset.sum_congr rfl fun S _ => ?_).trans (sum_mass hS hl)
    by_cases hSn : S.Nonempty
    · rw [(hw S).2.2 hSn, mul_one]
    · rw [Finset.not_nonempty_iff_eq_empty.1 hSn, mass_empty, zero_mul]

theorem F_convex (l : Fin n → ℝ) : Convex ℝ (F μ X u l) := by
  rintro y ⟨w, hw, rfl⟩ y' ⟨w', hw', rfl⟩ a b ha hb hab
  refine ⟨fun S => a • w S + b • w' S, fun S => ⟨fun i => ?_, fun i hi => ?_, fun hSn => ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha ((hw S).1 i)) (mul_nonneg hb ((hw' S).1 i))
  · simp [(hw S).2.1 i hi, (hw' S).2.1 i hi]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, (hw S).2.2 hSn, (hw' S).2.2 hSn]
    linarith
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring

theorem F_nonempty (l : Fin n → ℝ) : (F μ X u l).Nonempty :=
  ⟨_, fun S => e0 S, fun S => Adm_e0 S, rfl⟩

theorem F_zero (hS : Setting μ X M u) {l : Fin n → ℝ} :
    ∀ y ∈ F μ X u l, ∀ i, l i = 0 → y i = 0 := by
  rintro y ⟨w, hw, rfl⟩ i hli
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hiS : i ∈ S
  · rw [mass_zero hS hli hiS, zero_mul]
  · rw [(hw S).2.1 i hiS, mul_zero]

/-- For a fixed event `B`, `λ ↦ E[V_λ(X) 1_B]` is continuous on Δ_n. -/
theorem IE_cont (hS : Setting μ X M u) {B : Set Ω} (hB : MeasurableSet B) :
    ContinuousOn (fun l => ∫ ω, B.indicator (Vmax u l X) ω ∂μ) (Δ (Fin n)) := by
  refine continuousOn_of_dominated (fun l _ => ((Vmax_meas hS l).indicator hB).aestronglyMeasurable)
    (fun l hl => Eventually.of_forall fun ω =>
      (norm_indicator_le_norm_self _ _).trans (abs_Vmax_le hS hl ω))
    (integrable_const _) (Eventually.of_forall fun ω => ?_)
  by_cases h : ω ∈ B
  · simp only [Set.indicator_of_mem h]
    exact (Vmax_cont ω).continuousOn
  · simp only [Set.indicator_of_notMem h]
    exact continuousOn_const

/-- Upper semicontinuity of the tie sets: if `λ^k → λ` then eventually `M(λ^k, x) ⊆ M(λ, x)`. -/
theorem Ms_usc {lk : ℕ → Fin n → ℝ} {l : Fin n → ℝ} (hlk : Tendsto lk atTop (𝓝 l)) (x : ℝ) :
    ∀ᶠ k in atTop, Ms u (lk k) x ⊆ Ms u l x := by
  obtain ⟨j, hj⟩ := exists_max (u := u) l x
  have hc (i : Fin n) : Tendsto (fun k => lk k i * ub u i x) atTop (𝓝 (l i * ub u i x)) :=
    (((continuous_apply i).tendsto l).comp hlk).mul_const _
  have hev : ∀ᶠ k in atTop, ∀ i, i ∉ Ms u l x → lk k i * ub u i x < lk k j * ub u j x := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : i ∈ Ms u l x
    · exact Eventually.of_forall fun _ h => absurd hi h
    · have hlt : l i * ub u i x < l j * ub u j x := by
        rw [← hj]
        exact lt_of_le_of_ne (le_vm l x i) (fun he => hi (mem_Ms.2 he))
      exact ((hc i).eventually_lt (hc j) hlt).mono fun k hk _ => hk
  filter_upwards [hev] with k hk
  intro i hi
  by_contra hni
  have h1 := mem_Ms.1 hi
  have h2 := hk i hni
  have h3 := le_vm (u := u) (lk k) x j
  linarith

theorem F_closed (hS : Setting μ X M u) :
    IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 ∈ Δ (Fin n) ∧ p.2 ∈ F μ X u p.1} := by
  classical
  refine IsSeqClosed.isClosed ?_
  intro seq p hseq hlim
  have hlk : Tendsto (fun k => (seq k).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hyk : Tendsto (fun k => (seq k).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have hlkΔ : ∀ k, (seq k).1 ∈ Δ (Fin n) := fun k => (hseq k).1
  have hl : p.1 ∈ Δ (Fin n) :=
    EqEuT2b.Δ_closed.mem_of_tendsto hlk (Eventually.of_forall hlkΔ)
  refine ⟨hl, ?_⟩
  choose w hw hy using fun k => (hseq k).2
  set l := p.1 with hldef
  -- the joint masses
  let c : (Fin n → ℝ) → ℝ := fun l' => ∫ ω, Vmax u l' X ω ∂μ
  let G : ℕ → Finset (Fin n) × Finset (Fin n) → Ω → ℝ := fun k Q =>
    (E u X l Q.2).indicator ((E u X (seq k).1 Q.1).indicator (Vmax u (seq k).1 X))
  let Jk : ℕ → Finset (Fin n) × Finset (Fin n) → ℝ := fun k Q =>
    (∫ ω, G k Q ω ∂μ) / c (seq k).1
  have hGint : ∀ k Q, Integrable (G k Q) μ := fun k Q =>
    (IE_int hS (hlkΔ k) Q.1).indicator (E_meas hS l Q.2)
  have hGnn : ∀ k Q ω, 0 ≤ G k Q ω := fun k Q ω =>
    Set.indicator_nonneg (fun ω _ => Set.indicator_nonneg
      (fun ω _ => Vmax_nonneg hS (hlkΔ k) ω) ω) ω
  have hGle : ∀ k Q ω, G k Q ω ≤ Vmax u (seq k).1 X ω := fun k Q ω =>
    (Set.indicator_le_self' (fun ω _ => Set.indicator_nonneg
      (fun ω _ => Vmax_nonneg hS (hlkΔ k) ω) ω) ω).trans
      (Set.indicator_le_self' (fun ω _ => Vmax_nonneg hS (hlkΔ k) ω) ω)
  have hcpos : ∀ k, 0 < c (seq k).1 := fun k => c_pos hS (hlkΔ k)
  have hJnn : ∀ k Q, 0 ≤ Jk k Q := fun k Q =>
    div_nonneg (integral_nonneg (hGnn k Q)) (hcpos k).le
  have hJle : ∀ k Q, Jk k Q ≤ 1 := fun k Q => by
    refine (div_le_one (hcpos k)).2 ?_
    exact integral_mono (hGint k Q) (V_int hS (hlkΔ k)) (hGle k Q)
  -- mass(λ^k, S) = Σ_{S'} J^k(S, S')
  have hmassJ : ∀ k S, mass μ X u (seq k).1 S = ∑ S', Jk k (S, S') := by
    intro k S
    simp only [Jk, G]
    rw [← Finset.sum_div, ← integral_finsetSum _ (fun S' _ => hGint k (S, S'))]
    unfold mass
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact (sum_indicator_E (u := u) (X := X) l _ ω).symm
  -- Σ_S J^k(S, S') = E[V_{λ^k} 1_{E(λ, S')}] / c(λ^k)
  have hsumJ : ∀ k S', ∑ S, Jk k (S, S') =
      (∫ ω, (E u X l S').indicator (Vmax u (seq k).1 X) ω ∂μ) / c (seq k).1 := by
    intro k S'
    simp only [Jk, G]
    rw [← Finset.sum_div, ← integral_finsetSum _ (fun S _ => hGint k (S, S'))]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ E u X l S'
    · simp only [G, Set.indicator_of_mem h]
      exact sum_indicator_E (u := u) (X := X) (seq k).1 _ ω
    · simp only [G, Set.indicator_of_notMem h, Finset.sum_const_zero]
  -- convergence of c(λ^k)
  have hlkW : Tendsto (fun k => (seq k).1) atTop (𝓝[Δ (Fin n)] l) :=
    tendsto_nhdsWithin_iff.2 ⟨hlk, Eventually.of_forall hlkΔ⟩
  have hc : Tendsto (fun k => c (seq k).1) atTop (𝓝 (c l)) :=
    ((c_cont hS) l hl).tendsto.comp hlkW
  have hcl : c l ≠ 0 := (c_pos hS hl).ne'
  -- (A) J^k(S, S') → 0 unless S ⊆ S'
  have hJ0 : ∀ S S', ¬ S ⊆ S' → Tendsto (fun k => Jk k (S, S')) atTop (𝓝 0) := by
    intro S S' hSS
    have hI : Tendsto (fun k => ∫ ω, G k (S, S') ω ∂μ) atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (μ := μ) (bound := fun _ => Bnd u M)
        (F := fun k => G k (S, S')) (f := fun _ => (0:ℝ))
        (fun k => (hGint k (S, S')).aestronglyMeasurable) (integrable_const _)
        (fun k => Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hGnn k _ ω)]
          exact (hGle k _ ω).trans (Vmax_le hS (hlkΔ k) ω))
        (Eventually.of_forall fun ω => ?_)
      · simpa using this
      by_cases hω : ω ∈ E u X l S'
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ms_usc (u := u) hlk (X ω)] with k hk
        have hne : ω ∉ E u X (seq k).1 S := by
          intro h
          apply hSS
          have h' : Ms u (seq k).1 (X ω) = S := h
          have h'' : Ms u l (X ω) = S' := hω
          rw [← h', ← h'']
          exact hk
        simp only [G, Set.indicator_of_mem hω, Set.indicator_of_notMem hne]
      · simp only [G, Set.indicator_of_notMem hω]
        exact tendsto_const_nhds
    have h := hI.div hc hcl
    rw [zero_div] at h
    exact h
  -- (B) Σ_S J^k(S, S') → mass(λ, S')
  have hJsum : ∀ S', Tendsto (fun k => ∑ S, Jk k (S, S')) atTop (𝓝 (mass μ X u l S')) := by
    intro S'
    simp_rw [hsumJ]
    exact (((IE_cont hS (E_meas hS l S')) l hl).tendsto.comp hlkW).div hc hcl
  -- compactness: a convergent subsequence of (w^k, J^k)
  let z : ℕ → (Finset (Fin n) → Fin n → ℝ) × (Finset (Fin n) × Finset (Fin n) → ℝ) :=
    fun k => (w k, Jk k)
  let Bx : Set ((Finset (Fin n) → Fin n → ℝ) × (Finset (Fin n) × Finset (Fin n) → ℝ)) :=
    (Set.pi univ fun _ => Set.pi univ fun _ => Icc (0:ℝ) 1) ×ˢ (Set.pi univ fun _ => Icc (0:ℝ) 1)
  have hBx : IsCompact Bx :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hzB : ∀ k, z k ∈ Bx := fun k =>
    ⟨Set.mem_univ_pi.2 fun S => Set.mem_univ_pi.2 fun i =>
      ⟨(hw k S).1 i, Adm_le_one (hw k S) i⟩,
     Set.mem_univ_pi.2 fun Q => ⟨hJnn k Q, hJle k Q⟩⟩
  obtain ⟨⟨w0, J0⟩, -, φ, hφ, hzφ⟩ := hBx.tendsto_subseq hzB
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hw1 : Tendsto (fun k => w (φ k)) atTop (𝓝 w0) := (continuous_fst.tendsto _).comp hzφ
  have hJ1 : Tendsto (fun k => Jk (φ k)) atTop (𝓝 J0) := (continuous_snd.tendsto _).comp hzφ
  have hwS : ∀ S, Tendsto (fun k => w (φ k) S) atTop (𝓝 (w0 S)) := tendsto_pi_nhds.1 hw1
  have hwSi : ∀ S i, Tendsto (fun k => w (φ k) S i) atTop (𝓝 (w0 S i)) :=
    fun S => tendsto_pi_nhds.1 (hwS S)
  have hJQ : ∀ Q, Tendsto (fun k => Jk (φ k) Q) atTop (𝓝 (J0 Q)) := tendsto_pi_nhds.1 hJ1
  -- properties of the limit
  have hJ0nn : ∀ Q, 0 ≤ J0 Q := fun Q => ge_of_tendsto' (hJQ Q) fun k => hJnn _ Q
  have hJ0sub : ∀ S S', ¬ S ⊆ S' → J0 (S, S') = 0 := fun S S' h =>
    tendsto_nhds_unique (hJQ (S, S')) ((hJ0 S S' h).comp hφt)
  have hJ0sum : ∀ S', ∑ S, J0 (S, S') = mass μ X u l S' := fun S' =>
    tendsto_nhds_unique (tendsto_finsetSum _ fun S _ => hJQ (S, S')) ((hJsum S').comp hφt)
  have hJ0empty : ∀ S', J0 (∅, S') = 0 := by
    intro S'
    have hz : ∀ k, Jk k (∅, S') = 0 := fun k => by
      simp [Jk, G, E_empty]
    refine tendsto_nhds_unique (hJQ (∅, S')) ?_
    simp only [hz]
    exact tendsto_const_nhds
  have hw0nn : ∀ S i, 0 ≤ w0 S i := fun S i => ge_of_tendsto' (hwSi S i) fun k => (hw _ S).1 i
  have hw0supp : ∀ S i, i ∉ S → w0 S i = 0 := by
    intro S i hi
    refine tendsto_nhds_unique (hwSi S i) ?_
    simp only [(hw _ S).2.1 i hi]
    exact tendsto_const_nhds
  have hw0sum : ∀ S, S.Nonempty → ∑ i, w0 S i = 1 := by
    intro S hS'
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => hwSi S i) ?_
    simp only [(hw _ S).2.2 hS']
    exact tendsto_const_nhds
  -- the limit income vector
  have hp2 : p.2 = ∑ S, (∑ S', J0 (S, S')) • w0 S := by
    refine tendsto_nhds_unique (hyk.comp hφt) ?_
    have hrep : ∀ k, (seq (φ k)).2 = ∑ S, (∑ S', Jk (φ k) (S, S')) • w (φ k) S := fun k => by
      rw [hy (φ k)]
      exact Finset.sum_congr rfl fun S _ => by rw [hmassJ]
    have : Tendsto (fun k => ∑ S, (∑ S', Jk (φ k) (S, S')) • w (φ k) S) atTop
        (𝓝 (∑ S, (∑ S', J0 (S, S')) • w0 S)) :=
      tendsto_finsetSum _ fun S _ =>
        (tendsto_finsetSum _ fun S' _ => hJQ (S, S')).smul (hwS S)
    refine this.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply]
    exact (hrep k).symm
  -- the representation in F(λ)
  let v : Finset (Fin n) → Fin n → ℝ := fun S' =>
    if mass μ X u l S' = 0 then e0 S' else ∑ S, (J0 (S, S') / mass μ X u l S') • w0 S
  have hJzero : ∀ S', mass μ X u l S' = 0 → ∀ S, J0 (S, S') = 0 := by
    intro S' hm S
    have h := hJ0sum S'
    rw [hm] at h
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => hJ0nn (S, S'))).1 h S (Finset.mem_univ _)
  refine ⟨v, fun S' => ?_, ?_⟩
  · by_cases hm : mass μ X u l S' = 0
    · simp only [v, hm, ite_true]
      exact Adm_e0 S'
    · have hmpos : 0 < mass μ X u l S' := lt_of_le_of_ne (mass_nonneg hS hl S') (Ne.symm hm)
      simp only [v, hm, ite_false]
      refine ⟨fun i => ?_, fun i hi => ?_, fun _ => ?_⟩
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun S _ =>
          mul_nonneg (div_nonneg (hJ0nn _) hmpos.le) (hw0nn S i)
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun S _ => ?_
        by_cases hSS : S ⊆ S'
        · rw [hw0supp S i (fun h => hi (hSS h)), mul_zero]
        · rw [hJ0sub S S' hSS, zero_div, zero_mul]
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        have : ∀ S, J0 (S, S') / mass μ X u l S' * ∑ i, w0 S i =
            J0 (S, S') / mass μ X u l S' := by
          intro S
          by_cases hSn : S.Nonempty
          · rw [hw0sum S hSn, mul_one]
          · rw [Finset.not_nonempty_iff_eq_empty.1 hSn, hJ0empty, zero_div, zero_mul]
        simp_rw [this]
        rw [← Finset.sum_div, hJ0sum S', div_self hm]
  · rw [hp2]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S' _ => ?_
    by_cases hm : mass μ X u l S' = 0
    · simp only [v, hm, ite_true, zero_smul]
      exact Finset.sum_eq_zero fun S _ => by rw [hJzero S' hm S, zero_smul]
    · simp only [v, hm, ite_false, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun S _ => by rw [mul_div_cancel₀ _ hm]

#print axioms F_closed
#print axioms F_convex
#print axioms F_sub
#print axioms F_zero

end EqEuT2bFull
