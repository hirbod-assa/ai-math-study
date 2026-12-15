/-
MixSWeights (opus/mixS, 12 Dec 2026): Borel choice of convex weights and the random count vector.

Document: APPROACH/proofs/dep.tex, Lemma depP:mix:sharp-lem-weights (Borel choice of convex weights)
and the step "Integer counts" of the core lemma depP:mix:sharp-lem-T3.

* Count vectors with entries `≤ m` are `Kt J m = Fin J → Fin (m+1)` (a finite type), seen in `ℝ^J`
  through `vec`.
* `Valid ε α y l`: `l` is a probability vector on `Kt J m` with barycentre `y` whose support consists of
  admissible count vectors (`Adm ε α y x`: `Σ x = Σ y` and `α·x ≥ α·y - ε`; document: `x ∈ S_ε(y)`).
* `lam ε α y`: an explicit Borel function of `(α, y)` (`measurable_lam`).  For every finite set `T`
  of count vectors, `lamT T y` is a fixed linear left inverse of `w ↦ Σ_{t∈T} w_t (1, t)` applied to
  `(1, y)` (it exists when the points of `T` are affinely independent); `lam` is the average of those
  `lamT T y` that are valid.  `lam_valid`: if `y ∈ conv S_ε(y)` (with `Σ y = m' ≤ m`) then
  `lam ε α y` is valid.  This uses Carathéodory's theorem, as the document does; instead of taking
  the first affinely independent subset in an enumeration, all valid candidates are averaged
  (a convex combination of valid weight vectors is valid), which keeps the map Borel.
* `kvec l v`: the count vector drawn from the probability vector `l` with a uniform `v`
  (inverse distribution function on a fixed enumeration of `Kt J m`); `lintegral_kvec`:
  `E g(kvec l V) = Σ_κ l_κ g(κ)`; `ae_kvec`: a.s. the drawn vector has positive weight.
-/
import MixSAbsorber
import MixSConf

open MeasureTheory Set
open scoped ENNReal

namespace MixSO
open MixS

variable {J m : ℕ}

/-- count vectors with entries at most `m` -/
abbrev Kt (J m : ℕ) := Fin J → Fin (m + 1)

/-- a count vector as a real vector -/
def vec (κ : Kt J m) : Fin J → ℝ := fun j => ((κ j : ℕ) : ℝ)

theorem vec_injective : Function.Injective (vec : Kt J m → Fin J → ℝ) := by
  intro a b h
  funext j
  have := congrFun h j
  simp only [vec, Nat.cast_inj] at this
  exact Fin.ext this

theorem vec_nonneg (κ : Kt J m) (j : Fin J) : 0 ≤ vec κ j := Nat.cast_nonneg _

/-- admissibility of the count vector `x` for `(α, y)` -/
def Adm (ε : ℝ) (α y x : Fin J → ℝ) : Prop :=
  ∑ j, x j = ∑ j, y j ∧ ∑ j, α j * y j - ε ≤ ∑ j, α j * x j

/-- valid convex weights -/
def Valid (ε : ℝ) (α y : Fin J → ℝ) (l : Kt J m → ℝ) : Prop :=
  (∀ κ, 0 ≤ l κ) ∧ ∑ κ, l κ = 1 ∧ (∀ j, ∑ κ, l κ * vec κ j = y j) ∧
    ∀ κ, l κ ≠ 0 → Adm ε α y (vec κ)

/-- `w ↦ Σ_{t ∈ T} w_t (1, t)` -/
noncomputable def MT (T : Finset (Kt J m)) : (T → ℝ) →ₗ[ℝ] ℝ × (Fin J → ℝ) :=
  Fintype.linearCombination ℝ (fun t : T => ((1 : ℝ), vec t.1))

open Classical in
/-- a fixed linear left inverse of `MT T` when it is injective (else `0`) -/
noncomputable def GT (T : Finset (Kt J m)) : ℝ × (Fin J → ℝ) →ₗ[ℝ] (T → ℝ) :=
  if h : LinearMap.ker (MT T) = ⊥ then
    Classical.choose ((MT T).exists_leftInverse_of_injective h) else 0

theorem GT_MT (T : Finset (Kt J m)) (h : LinearMap.ker (MT T) = ⊥) (w : T → ℝ) :
    GT T (MT T w) = w := by
  have hs := Classical.choose_spec ((MT T).exists_leftInverse_of_injective h)
  have : GT T = Classical.choose ((MT T).exists_leftInverse_of_injective h) := by
    simp only [GT, dif_pos h]
  rw [this]
  exact LinearMap.congr_fun hs w

open Classical in
/-- the candidate weights attached to `T` -/
noncomputable def lamT (T : Finset (Kt J m)) (y : Fin J → ℝ) (κ : Kt J m) : ℝ :=
  if h : κ ∈ T then GT T ((1 : ℝ), y) ⟨κ, h⟩ else 0

theorem measurable_lamT (T : Finset (Kt J m)) : Measurable fun y : Fin J → ℝ => lamT T y := by
  have hc : Continuous (GT T) := LinearMap.continuous_of_finiteDimensional _
  have hc2 : Continuous fun y : Fin J → ℝ => GT T ((1 : ℝ), y) :=
    hc.comp (continuous_const.prodMk continuous_id)
  rw [measurable_pi_iff]
  intro κ
  by_cases h : κ ∈ T
  · have : (fun y => lamT T y κ) = fun y => GT T ((1 : ℝ), y) ⟨κ, h⟩ :=
      funext fun y => by simp only [lamT, dif_pos h]
    rw [this]
    exact ((continuous_apply _).comp hc2).measurable
  · have : (fun y => lamT T y κ) = fun _ => (0 : ℝ) :=
      funext fun y => by simp only [lamT, dif_neg h]
    rw [this]
    exact measurable_const

theorem measurable_Adm (ε : ℝ) {X : Type*} [MeasurableSpace X] {fα fy : X → Fin J → ℝ}
    (hα : Measurable fα) (hy : Measurable fy) (x : Fin J → ℝ) :
    Measurable fun p => Adm ε (fα p) (fy p) x := by
  unfold Adm
  refine Measurable.and ?_ ?_
  · exact measurableSet_setOfPred.1 (measurableSet_eq_fun measurable_const
      (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp hy))
  · exact measurableSet_setOfPred.1 (measurableSet_le
      ((Finset.measurable_sum _ fun j _ =>
        ((measurable_pi_apply j).comp hα).mul ((measurable_pi_apply j).comp hy)).sub measurable_const)
      (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp hα).mul measurable_const))

theorem measurable_valid (ε : ℝ) (T : Finset (Kt J m)) :
    Measurable fun p : (Fin J → ℝ) × (Fin J → ℝ) => Valid ε p.1 p.2 (lamT T p.2) := by
  have hl : ∀ κ, Measurable fun p : (Fin J → ℝ) × (Fin J → ℝ) => lamT T p.2 κ :=
    fun κ => ((measurable_pi_apply κ).comp (measurable_lamT T)).comp measurable_snd
  unfold Valid
  refine Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact Measurable.forall fun κ => measurableSet_setOfPred.1 (measurableSet_le measurable_const (hl κ))
  · exact measurableSet_setOfPred.1 (measurableSet_eq_fun (Finset.measurable_sum _ fun κ _ => hl κ)
      measurable_const)
  · exact Measurable.forall fun j => measurableSet_setOfPred.1 (measurableSet_eq_fun
      (Finset.measurable_sum _ fun κ _ => (hl κ).mul measurable_const)
      ((measurable_pi_apply j).comp measurable_snd))
  · exact Measurable.forall fun κ => ((hl κ).eq_const 0).not.imp
      (measurable_Adm ε measurable_fst measurable_snd _)

open Classical in
/-- indicator of the validity of the candidate `T` -/
noncomputable def ind (ε : ℝ) (T : Finset (Kt J m)) (α y : Fin J → ℝ) : ℝ :=
  if Valid ε α y (lamT T y) then 1 else 0

/-- **the Borel weights**: the average of the valid candidates -/
noncomputable def lam (ε : ℝ) (α y : Fin J → ℝ) (κ : Kt J m) : ℝ :=
  (∑ T : Finset (Kt J m), ind ε T α y * lamT T y κ) / ∑ T : Finset (Kt J m), ind ε T α y

theorem measurable_ind (ε : ℝ) (T : Finset (Kt J m)) :
    Measurable fun p : (Fin J → ℝ) × (Fin J → ℝ) => ind ε T p.1 p.2 := by
  classical
  unfold ind
  exact Measurable.ite (measurable_valid ε T).setOf measurable_const measurable_const

theorem measurable_lam (ε : ℝ) :
    Measurable fun p : (Fin J → ℝ) × (Fin J → ℝ) => (lam ε p.1 p.2 : Kt J m → ℝ) := by
  rw [measurable_pi_iff]
  intro κ
  unfold lam
  refine Measurable.div ?_ ?_
  · exact Finset.measurable_sum _ fun T _ => (measurable_ind ε T).mul
      (((measurable_pi_apply κ).comp (measurable_lamT T)).comp measurable_snd)
  · exact Finset.measurable_sum _ fun T _ => measurable_ind ε T

theorem ind_nonneg (ε : ℝ) (T : Finset (Kt J m)) (α y : Fin J → ℝ) : 0 ≤ ind ε T α y := by
  classical
  unfold ind; split_ifs <;> norm_num

/-- an average of valid weight vectors is valid -/
theorem lam_valid_of_exists {ε : ℝ} {α y : Fin J → ℝ}
    (hex : ∃ T : Finset (Kt J m), Valid ε α y (lamT T y)) :
    Valid ε α y (lam ε α y : Kt J m → ℝ) := by
  classical
  obtain ⟨T0, hT0⟩ := hex
  set S := ∑ T : Finset (Kt J m), ind ε T α y with hS
  have hS1 : 1 ≤ S := by
    have : ind ε T0 α y = 1 := by simp [ind, hT0]
    rw [← this]
    exact Finset.single_le_sum (f := fun T => ind ε T α y) (fun T _ => ind_nonneg ε T α y)
      (Finset.mem_univ T0)
  have hSpos : 0 < S := by linarith
  have hprod : ∀ (T : Finset (Kt J m)) (κ : Kt J m), 0 ≤ ind ε T α y * lamT T y κ := by
    intro T κ
    by_cases h : Valid ε α y (lamT T y)
    · simp only [ind, if_pos h, one_mul]; exact h.1 κ
    · simp [ind, h]
  have hsumT : ∀ T : Finset (Kt J m), ind ε T α y * ∑ κ, lamT T y κ = ind ε T α y := by
    intro T
    by_cases h : Valid ε α y (lamT T y)
    · simp only [ind, if_pos h, one_mul]; exact h.2.1
    · simp [ind, h]
  have hbarT : ∀ (T : Finset (Kt J m)) (j : Fin J), ind ε T α y * ∑ κ, lamT T y κ * vec κ j = ind ε T α y * y j := by
    intro T j
    by_cases h : Valid ε α y (lamT T y)
    · simp only [ind, if_pos h, one_mul]; exact h.2.2.1 j
    · simp [ind, h]
  refine ⟨fun κ => div_nonneg (Finset.sum_nonneg fun T _ => hprod T κ) hSpos.le, ?_, ?_, ?_⟩
  · unfold lam
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsumT]
    exact div_self hSpos.ne'
  · intro j
    unfold lam
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hbarT]
    rw [← Finset.sum_mul, ← hS]
    field_simp
  · intro κ hκ
    have hnum : ∑ T, ind ε T α y * lamT T y κ ≠ 0 := by
      intro h0; apply hκ; unfold lam; rw [h0, zero_div]
    obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnum
    have hv : Valid ε α y (lamT T y) := by
      by_contra h; apply hT; simp [ind, h]
    exact hv.2.2.2 κ (fun h0 => hT (by rw [h0, mul_zero]))

/-- **Carathéodory**: a point of `conv S_ε(y)` has valid weights supported on an affinely
independent set of count vectors -/
theorem exists_valid {ε : ℝ} {α y : Fin J → ℝ} {m' : ℕ} (hm' : m' ≤ m)
    (hys : ∑ j, y j = (m' : ℝ)) (hy : y ∈ convexHull ℝ (absS α ε m' y)) :
    ∃ T : Finset (Kt J m), Valid ε α y (lamT T y) := by
  classical
  obtain ⟨ι, hι, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hκ : ∀ i, ∃ κ : Kt J m, vec κ = z i ∧ Adm ε α y (z i) := by
    intro i
    obtain ⟨⟨n, hn⟩, hsum, hphi⟩ := hz ⟨i, rfl⟩
    have hle : ∀ j, n j ≤ m := by
      intro j
      have h1 : (n j : ℝ) ≤ ∑ i', (n i' : ℝ) :=
        Finset.single_le_sum (f := fun i' => (n i' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
          (Finset.mem_univ j)
      have h2 : ∑ i', (n i' : ℝ) = (m' : ℝ) := by
        rw [← hsum]; exact Finset.sum_congr rfl fun i' _ => (hn i').symm
      have : (n j : ℝ) ≤ (m : ℝ) := by
        have : (m' : ℝ) ≤ m := by exact_mod_cast hm'
        linarith
      exact_mod_cast this
    refine ⟨fun j => ⟨n j, Nat.lt_succ_of_le (hle j)⟩, funext fun j => by simp [vec, hn j], ?_, hphi⟩
    rw [hsum, hys]
  choose κ hκv hκa using hκ
  have hzinj : Function.Injective z := hai.injective
  have hκinj : Function.Injective κ := fun a b h => hzinj (by rw [← hκv a, ← hκv b, h])
  set T : Finset (Kt J m) := Finset.univ.image κ with hT
  let e : ι → T := fun i => ⟨κ i, Finset.mem_image_of_mem κ (Finset.mem_univ i)⟩
  have he : Function.Bijective e := by
    refine ⟨fun a b h => hκinj (congrArg Subtype.val h), fun t => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 t.2
    exact ⟨i, Subtype.ext hi⟩
  have hMT : ∀ c : T → ℝ, MT T c = ∑ i, c (e i) • ((1 : ℝ), z i) := by
    intro c
    rw [MT, Fintype.linearCombination_apply,
      ← he.sum_comp (fun t => c t • ((1 : ℝ), vec t.1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    show c (e i) • ((1 : ℝ), vec (κ i)) = c (e i) • ((1 : ℝ), z i)
    rw [hκv]
  have hker : LinearMap.ker (MT T) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [hMT] at hc
    have h1 : ∑ i, c (e i) = 0 := by
      have := congrArg Prod.fst hc
      simpa [Prod.fst_sum] using this
    have h2 : ∑ i, c (e i) • z i = 0 := by
      have := congrArg Prod.snd hc
      simpa [Prod.snd_sum] using this
    have h0 := (affineIndependent_iff_of_fintype ℝ z).1 hai (fun i => c (e i)) h1 (by
      rw [Finset.weightedVSub_eq_linear_combination _ h1]
      simpa using h2)
    funext t
    obtain ⟨i, rfl⟩ := he.2 t
    exact h0 i
  set w' : T → ℝ := fun t => w ((Equiv.ofBijective e he).symm t) with hw'
  have hw'e : ∀ i, w' (e i) = w i := fun i => by
    show w ((Equiv.ofBijective e he).symm (e i)) = w i
    exact congrArg w ((Equiv.ofBijective e he).symm_apply_apply i)
  have hMw : MT T w' = ((1 : ℝ), y) := by
    rw [hMT]
    simp_rw [hw'e]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, hw1]
    · simpa [Prod.snd_sum] using hwz
  have hlam : ∀ i, lamT T y (κ i) = w i := by
    intro i
    have hmem : κ i ∈ T := Finset.mem_image_of_mem κ (Finset.mem_univ i)
    simp only [lamT, dif_pos hmem]
    rw [← hMw, GT_MT T hker]
    exact hw'e i
  have hlam0 : ∀ κ0, κ0 ∉ T → lamT T y κ0 = 0 := fun κ0 h => by simp only [lamT, dif_neg h]
  have hsumK : ∀ g : Kt J m → ℝ, ∑ κ0, lamT T y κ0 * g κ0 = ∑ i, w i * g (κ i) := by
    intro g
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun κ0 _ h => by rw [hlam0 κ0 h, zero_mul])]
    have hsi := Finset.sum_image (s := Finset.univ) (g := κ)
      (f := fun κ0 => lamT T y κ0 * g κ0) (by intro a _ b _ h; exact hκinj h)
    refine hsi.trans ?_
    simp_rw [hlam]
  refine ⟨T, fun κ0 => ?_, ?_, fun j => ?_, fun κ0 hne => ?_⟩
  · by_cases h : κ0 ∈ T
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      rw [hlam]; exact (hw i).le
    · rw [hlam0 _ h]
  · have := hsumK (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hw1]
  · rw [hsumK (fun κ0 => vec κ0 j)]
    simp_rw [hκv]
    have := congrFun hwz j
    simpa [Finset.sum_apply] using this
  · have h : κ0 ∈ T := by
      by_contra h; exact hne (hlam0 _ h)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    rw [hκv]; exact hκa i

/-- **Lemma depP:mix:sharp-lem-weights.** -/
theorem lam_valid {ε : ℝ} {α y : Fin J → ℝ} {m' : ℕ} (hm' : m' ≤ m)
    (hys : ∑ j, y j = (m' : ℝ)) (hy : y ∈ convexHull ℝ (absS α ε m' y)) :
    Valid ε α y (lam ε α y : Kt J m → ℝ) :=
  lam_valid_of_exists (exists_valid hm' hys hy)

/-! ### Drawing a count vector -/

/-- a fixed enumeration of the count vectors -/
noncomputable def eK : Kt J m ≃ Fin (Fintype.card (Kt J m)) := Fintype.equivFin _

/-- cumulative weights -/
noncomputable def cum (l : Kt J m → ℝ) (κ : Kt J m) : ℝ :=
  ∑ κ' ∈ Finset.univ.filter (fun κ' => eK κ' < eK κ), l κ'

/-- the interval of the uniform phase that selects `κ` -/
def Iκ (l : Kt J m → ℝ) (κ : Kt J m) : Set ℝ := Ico (cum l κ) (cum l κ + l κ)

/-- the drawn count vector -/
noncomputable def kvec (l : Kt J m → ℝ) (v : ℝ) : Fin J → ℝ :=
  ∑ κ, (Iκ l κ).indicator (fun _ => vec κ) v

theorem measurable_cum (κ : Kt J m) : Measurable fun l : Kt J m → ℝ => cum l κ :=
  Finset.measurable_sum _ fun κ' _ => measurable_pi_apply κ'

theorem measurable_kvec : Measurable fun p : (Kt J m → ℝ) × ℝ => kvec p.1 p.2 := by
  classical
  unfold kvec
  refine Finset.measurable_sum _ fun κ _ => ?_
  have hset : MeasurableSet {p : (Kt J m → ℝ) × ℝ | p.2 ∈ Iκ p.1 κ} := by
    have : {p : (Kt J m → ℝ) × ℝ | p.2 ∈ Iκ p.1 κ} =
        {p | cum p.1 κ ≤ p.2} ∩ {p | p.2 < cum p.1 κ + p.1 κ} := by
      ext p; simp [Iκ]
    rw [this]
    exact (measurableSet_le ((measurable_cum κ).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd
        (((measurable_cum κ).comp measurable_fst).add ((measurable_pi_apply κ).comp measurable_fst)))
  have : (fun p : (Kt J m → ℝ) × ℝ => (Iκ p.1 κ).indicator (fun _ => vec κ) p.2) =
      fun p => if p.2 ∈ Iκ p.1 κ then vec κ else 0 := by
    funext p; simp [Set.indicator_apply]
  rw [this]
  exact Measurable.ite hset measurable_const measurable_const

section draw
variable {l : Kt J m → ℝ} (hl0 : ∀ κ, 0 ≤ l κ) (hl1 : ∑ κ, l κ = 1)
include hl0

theorem cum_nonneg (κ : Kt J m) : 0 ≤ cum l κ := Finset.sum_nonneg fun κ' _ => hl0 κ'

theorem cum_add_le (κ κ' : Kt J m) (h : eK κ < eK κ') : cum l κ + l κ ≤ cum l κ' := by
  unfold cum
  have hsub : insert κ (Finset.univ.filter (fun κ'' => eK κ'' < eK κ)) ⊆
      Finset.univ.filter (fun κ'' => eK κ'' < eK κ') := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp [h]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.trans h
  have hnot : κ ∉ Finset.univ.filter (fun κ'' => eK κ'' < eK κ) := by simp
  calc (∑ κ'' ∈ Finset.univ.filter (fun κ'' => eK κ'' < eK κ), l κ'') + l κ
      = ∑ κ'' ∈ insert κ (Finset.univ.filter (fun κ'' => eK κ'' < eK κ)), l κ'' := by
        rw [Finset.sum_insert hnot, add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hl0 x

include hl1 in
theorem cum_add_le_one (κ : Kt J m) : cum l κ + l κ ≤ 1 := by
  unfold cum
  have hnot : κ ∉ Finset.univ.filter (fun κ'' => eK κ'' < eK κ) := by simp
  rw [← hl1, add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hl0 x

theorem Iκ_disjoint : Pairwise (Function.onFun Disjoint (Iκ l)) := by
  intro κ κ' hne
  have hne' : eK κ ≠ eK κ' := fun h => hne (eK.injective h)
  rcases lt_or_gt_of_ne hne' with h | h
  · have := cum_add_le hl0 κ κ' h
    exact Set.disjoint_left.2 fun v hv hv' => absurd (hv'.1) (not_le.2 (hv.2.trans_le this))
  · have := cum_add_le hl0 κ' κ h
    exact Set.disjoint_left.2 fun v hv hv' => absurd (hv.1) (not_le.2 (hv'.2.trans_le this))

theorem kvec_eq {κ : Kt J m} {v : ℝ} (hv : v ∈ Iκ l κ) : kvec l v = vec κ := by
  unfold kvec
  rw [Finset.sum_eq_single κ]
  · exact Set.indicator_of_mem hv _
  · intro κ' _ hne
    exact Set.indicator_of_notMem (Set.disjoint_left.1 (Iκ_disjoint hl0 hne.symm) hv) _
  · intro h; exact absurd (Finset.mem_univ κ) h

include hl1 in
theorem Lu_Iκ (κ : Kt J m) : Lu (Iκ l κ) = ENNReal.ofReal (l κ) := by
  have h0 := cum_nonneg hl0 κ
  have h1 := cum_add_le_one hl0 hl1 κ
  have hm : MeasurableSet (Iκ l κ) := measurableSet_Ico
  rw [Measure.restrict_apply hm]
  have : Iκ l κ ∩ Ioo (0 : ℝ) 1 = Iκ l κ \ {0} := by
    ext v
    simp only [Iκ, mem_inter_iff, mem_Ico, mem_Ioo, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4, -⟩; exact ⟨⟨h2, h3⟩, h4.ne'⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩
      exact ⟨⟨h2, h3⟩, lt_of_le_of_ne (h0.trans h2) (Ne.symm h4), by linarith⟩
  rw [this, measure_sdiff_null Real.volume_singleton, Iκ, Real.volume_Ico]
  congr 1; ring

include hl1 in
theorem Lu_union_compl : Lu (⋃ κ, Iκ l κ)ᶜ = 0 := by
  have hU : Lu (⋃ κ, Iκ l κ) = 1 := by
    rw [measure_iUnion (Iκ_disjoint hl0) (fun κ => measurableSet_Ico), tsum_fintype]
    simp_rw [Lu_Iκ hl0 hl1]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun κ _ => hl0 κ), hl1, ENNReal.ofReal_one]
  have hU' : MeasurableSet (⋃ κ, Iκ l κ) :=
    MeasurableSet.iUnion fun κ => (measurableSet_Ico : MeasurableSet (Iκ l κ))
  rw [measure_compl hU' (measure_ne_top _ _), hU,
    measure_univ, tsub_self]

include hl1 in
/-- `E g(kvec l V) = Σ_κ l_κ g(κ)` -/
theorem lintegral_kvec (g : (Fin J → ℝ) → ℝ≥0∞) :
    ∫⁻ v, g (kvec l v) ∂Lu = ∑ κ, ENNReal.ofReal (l κ) * g (vec κ) := by
  have hU : MeasurableSet (⋃ κ, Iκ l κ) :=
    MeasurableSet.iUnion fun κ => (measurableSet_Ico : MeasurableSet (Iκ l κ))
  rw [← lintegral_add_compl _ hU, setLIntegral_measure_zero _ _ (Lu_union_compl hl0 hl1), add_zero,
    lintegral_iUnion (s := Iκ l) (fun κ => (measurableSet_Ico : MeasurableSet (Iκ l κ))) (Iκ_disjoint hl0), tsum_fintype]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hc : ∫⁻ a in Iκ l κ, g (kvec l a) ∂Lu = ∫⁻ a in Iκ l κ, g (vec κ) ∂Lu :=
    setLIntegral_congr_fun (measurableSet_Ico : MeasurableSet (Iκ l κ))
      (fun v hv => by rw [kvec_eq hl0 hv])
  rw [hc, setLIntegral_const, Lu_Iκ hl0 hl1, mul_comm]

include hl1 in
/-- a.s. the drawn vector has positive weight -/
theorem ae_kvec : ∀ᵐ v ∂Lu, ∃ κ, l κ ≠ 0 ∧ kvec l v = vec κ := by
  have h := Lu_union_compl hl0 hl1
  have hae : ∀ᵐ v ∂Lu, v ∈ ⋃ κ, Iκ l κ := by
    rw [ae_iff]; simpa [Set.compl_def] using h
  refine hae.mono fun v hv => ?_
  obtain ⟨κ, hκ⟩ := Set.mem_iUnion.1 hv
  refine ⟨κ, fun h0 => ?_, kvec_eq hl0 hκ⟩
  have := hκ.2; rw [h0, add_zero] at this; exact absurd hκ.1 (not_le.2 this)

end draw

end MixSO

#print axioms MixSO.lam_valid
#print axioms MixSO.measurable_lam
#print axioms MixSO.lintegral_kvec
#print axioms MixSO.ae_kvec
#print axioms MixSO.measurable_kvec
