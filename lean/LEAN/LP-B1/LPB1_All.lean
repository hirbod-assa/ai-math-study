/-
LP-B1 combined file: all results of this role in one file (same content as the individual files
LPB1_Lem2_10_Cut.lean, LPB1_Lem2_08_MergeSplit.lean, LPB1_Thm2_07_ConvexRegions.lean,
LPB1_Thm2_09_ThreeOutcomes.lean, LPB1_Thm2_11_Smoothing.lean, see their headers).
CREDIT result: Part B, Lemma 2.8, Theorem 2.7, Theorem 2.9, Lemma 2.10, Theorem 2.11 (partB.tex l.63-91).
Statement in words: see the individual files.
Lean statement: `cut_lemma`, `cut_lemma_gap`, `merge_lemma`, `split_lemma`, `thmA_a`, `thmA_b`,
  `thmA_WRA_iff`, `thmB`, `thmB_3WRA`, `thmB_S`, `thmB_RS`, `smoothing`, `smoothing_general`,
  fidelity bridge `V_eq_credit`, `V_ofCredit`.
Definitions and fidelity (shared definitions, verbatim copy of LPB1_Defs.lean; CREDIT = jury/CREDIT/partB.tex,
  note = PROOF/H8team/W1/H8-note.tex):
  * `Lottery` (supp : Finset ℝ, p : ℝ → ℝ, p > 0 on supp, Σ p = 1) and `Lottery.InI a b` (all values in [a,b]):
    CREDIT l.17 "values x_1<...<x_n in I with masses p_i>0".  The values are stored as a finite set, not as a
    sorted list; the bridge theorems `V_eq_credit`, `exists_enum`, `ofCredit`, `V_ofCredit` show that every
    Lottery has a strictly increasing enumeration x_1<...<x_n of its values and that, for it, `V`, `mean` and
    the number of values are exactly CREDIT's indexed formulas; conversely CREDIT data (x_i, p_i) define a
    Lottery.  So "for every lottery" quantifies over the same objects.
  * `Lottery.S t = P(X ≥ t)`, `Lottery.Sgt t = P(X > t)`: at x_i these are CREDIT's S_i and S_{i+1}
    (S_{n+1} = 0); `Sidx` is the literal indexed S_i used in the bridge.
  * `V u h X = Σ_{x ∈ supp} [h(P(X≥x)) - h(P(X>x))] u(x)`: CREDIT l.17 V_h(X) = Σ_i [h(S_i)-h(S_{i+1})] u(x_i)
    (bridge: `V_eq_credit`).  `gap u h X = V u h X - u(E X)`, `Lottery.mean = E X`: CREDIT l.17.
  * `IsUtility a b u`: continuous and strictly increasing on [a,b] (CREDIT l.16).  `IsWeighting h`:
    non-decreasing on [0,1], h 0 = 0, h 1 = 1, maps [0,1] into [0,1] (CREDIT l.16).  u, h are functions
    ℝ → ℝ; only their values on [a,b], [0,1] enter V (levels lie in [0,1]).
  * `WRA a b u h`, `kWRA k a b u h` (gap ≤ 0 for all lotteries in I, resp. those with ≤ k values):
    CREDIT l.19.
  * `Lottery.map f` = law of f(X) (so X ∧ c = `X.map (min · c)`, X ∨ c = `X.map (max · c)`).
  * Toolkit (proved, no assumptions): tail telescoping `tail_gt/tail_ge/sum_rank`; transport lemma `V_map`
    (V of f(X) for f monotone on the support; this is the note's Lemma lem:ties, l.107, in push-forward form);
    layer form `layer`, `V_layer`; `V_mono_h` and `gap_affine` (note Lemma lem:monlin, l.118).
Proof route: see the individual files.
Not covered: Theorem 2.11's clause "piecewise linear if h is a step function".
-/
import Mathlib

open Finset

namespace LPB1

/-! ## Definitions -/

/-- A finite lottery: a finite set of values `supp`, each with a positive mass `p x`,
total mass `1`.  (CREDIT partB l.17: values `x_1 < ... < x_n`, masses `p_i > 0`.) -/
structure Lottery where
  supp : Finset ℝ
  p : ℝ → ℝ
  pos : ∀ x ∈ supp, 0 < p x
  total : ∑ x ∈ supp, p x = 1

namespace Lottery

variable (X : Lottery)

/-- `S t = P(X ≥ t)`.  At a value `x_i` this is the level `S_i` of CREDIT. -/
noncomputable def S (t : ℝ) : ℝ := ∑ x ∈ X.supp.filter (fun x => t ≤ x), X.p x

/-- `Sgt t = P(X > t)`.  At a value `x_i` this is `S_{i+1}` (and `S_{n+1} = 0` at `x_n`). -/
noncomputable def Sgt (t : ℝ) : ℝ := ∑ x ∈ X.supp.filter (fun x => t < x), X.p x

/-- `E X`. -/
noncomputable def mean : ℝ := ∑ x ∈ X.supp, X.p x * x

/-- All values lie in `I = [a,b]`. -/
def InI (a b : ℝ) : Prop := ∀ x ∈ X.supp, x ∈ Set.Icc a b

/-- Predecessor of `t` in the support (the largest value `< t`); `t` itself if there is none. -/
noncomputable def prev (t : ℝ) : ℝ :=
  if hne : (X.supp.filter (fun x => x < t)).Nonempty then
    (X.supp.filter (fun x => x < t)).max' hne else t

/-- Law of `f(X)` (push-forward). -/
noncomputable def map (f : ℝ → ℝ) : Lottery where
  supp := X.supp.image f
  p := fun y => ∑ x ∈ X.supp.filter (fun x => f x = y), X.p x
  pos := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    apply Finset.sum_pos
    · intro z hz; exact X.pos z (Finset.mem_filter.1 hz).1
    · exact ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  total := by
    rw [Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem f hx)]
    exact X.total

end Lottery

/-- Rank-dependent utility, weighting applied to survival levels (CREDIT partB l.17):
`V_h(X) = Σ_i [h(S_i) - h(S_{i+1})] u(x_i)`, written with `S_i = P(X ≥ x_i)`,
`S_{i+1} = P(X > x_i)`. -/
noncomputable def V (u h : ℝ → ℝ) (X : Lottery) : ℝ :=
  ∑ x ∈ X.supp, (h (X.S x) - h (X.Sgt x)) * u x

/-- `gap_h(X) = V_h(X) - u(E X)`. -/
noncomputable def gap (u h : ℝ → ℝ) (X : Lottery) : ℝ := V u h X - u X.mean

/-- A utility on `I = [a,b]`: continuous and strictly increasing. -/
def IsUtility (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc a b) ∧ StrictMonoOn u (Set.Icc a b)

/-- A weighting: non-decreasing `[0,1] → [0,1]` with `h 0 = 0`, `h 1 = 1`. -/
def IsWeighting (h : ℝ → ℝ) : Prop :=
  MonotoneOn h (Set.Icc 0 1) ∧ h 0 = 0 ∧ h 1 = 1 ∧ Set.MapsTo h (Set.Icc 0 1) (Set.Icc 0 1)

/-- Weak risk aversion on `I = [a,b]`. -/
def WRA (a b : ℝ) (u h : ℝ → ℝ) : Prop :=
  ∀ X : Lottery, X.InI a b → gap u h X ≤ 0

/-- `k`-WRA: gap `≤ 0` for every lottery in `I` with at most `k` values. -/
def kWRA (k : ℕ) (a b : ℝ) (u h : ℝ → ℝ) : Prop :=
  ∀ X : Lottery, X.InI a b → X.supp.card ≤ k → gap u h X ≤ 0

/-! ## Basic facts -/

namespace Lottery

variable (X : Lottery)

lemma supp_nonempty : X.supp.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := X.total
  rw [h, Finset.sum_empty] at this
  exact zero_ne_one this

lemma p_nonneg {x : ℝ} (hx : x ∈ X.supp) : 0 ≤ X.p x := (X.pos x hx).le

lemma sum_filter_nonneg (P : ℝ → Prop) [DecidablePred P] :
    0 ≤ ∑ x ∈ X.supp.filter P, X.p x :=
  Finset.sum_nonneg (fun x hx => X.p_nonneg (Finset.mem_filter.1 hx).1)

lemma sum_filter_le_one (P : ℝ → Prop) [DecidablePred P] :
    ∑ x ∈ X.supp.filter P, X.p x ≤ 1 := by
  rw [← X.total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ hx _ => X.p_nonneg hx)

lemma S_nonneg (t : ℝ) : 0 ≤ X.S t := X.sum_filter_nonneg _
lemma Sgt_nonneg (t : ℝ) : 0 ≤ X.Sgt t := X.sum_filter_nonneg _
lemma S_le_one (t : ℝ) : X.S t ≤ 1 := X.sum_filter_le_one _
lemma Sgt_le_one (t : ℝ) : X.Sgt t ≤ 1 := X.sum_filter_le_one _
lemma S_mem (t : ℝ) : X.S t ∈ Set.Icc (0:ℝ) 1 := ⟨X.S_nonneg t, X.S_le_one t⟩
lemma Sgt_mem (t : ℝ) : X.Sgt t ∈ Set.Icc (0:ℝ) 1 := ⟨X.Sgt_nonneg t, X.Sgt_le_one t⟩

/-- Monotonicity of sums over filters with nested predicates. -/
lemma sum_filter_mono {P Q : ℝ → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x ∈ X.supp, P x → Q x) :
    ∑ x ∈ X.supp.filter P, X.p x ≤ ∑ x ∈ X.supp.filter Q, X.p x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hPQ x hx.1 hx.2⟩
  · intro x hx _
    exact X.p_nonneg (Finset.mem_filter.1 hx).1

lemma Sgt_le_S (t : ℝ) : X.Sgt t ≤ X.S t :=
  X.sum_filter_mono (fun _ _ h => h.le)

lemma S_antitone {t t' : ℝ} (h : t ≤ t') : X.S t' ≤ X.S t :=
  X.sum_filter_mono (fun _ _ hx => le_trans h hx)

lemma Sgt_antitone {t t' : ℝ} (h : t ≤ t') : X.Sgt t' ≤ X.Sgt t :=
  X.sum_filter_mono (fun _ _ hx => lt_of_le_of_lt h hx)

lemma S_le_Sgt_of_lt {t t' : ℝ} (h : t < t') : X.S t' ≤ X.Sgt t :=
  X.sum_filter_mono (fun _ _ hx => lt_of_lt_of_le h hx)

/-- `S x - Sgt x = p x` on the support. -/
lemma S_sub_Sgt {x : ℝ} (hx : x ∈ X.supp) : X.S x - X.Sgt x = X.p x := by
  unfold S Sgt
  have hfilt : X.supp.filter (fun y => x ≤ y) = insert x (X.supp.filter (fun y => x < y)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hy, hxy⟩
      rcases eq_or_lt_of_le hxy with h | h
      · left; exact h.symm
      · right; exact ⟨hy, h⟩
    · rintro (rfl | ⟨hy, h⟩)
      · exact ⟨hx, le_rfl⟩
      · exact ⟨hy, h.le⟩
  rw [hfilt, Finset.sum_insert (by simp)]
  ring

/-- Off the support, `S t = Sgt t`. -/
lemma S_eq_Sgt_of_not_mem {t : ℝ} (ht : t ∉ X.supp) : X.S t = X.Sgt t := by
  unfold S Sgt
  congr 1
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, lt_of_le_of_ne h ?_⟩
    rintro rfl; exact ht hy
  · rintro ⟨hy, h⟩; exact ⟨hy, h.le⟩

/-- If no value lies in `(t, z)` and `t < z`, then `P(X > t) = P(X ≥ z)`. -/
lemma Sgt_eq_S_of_gap {t z : ℝ} (htz : t < z) (hgap : ∀ w ∈ X.supp, t < w → z ≤ w) :
    X.Sgt t = X.S z := by
  unfold S Sgt
  congr 1
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hy, h⟩; exact ⟨hy, hgap y hy h⟩
  · rintro ⟨hy, h⟩; exact ⟨hy, lt_of_lt_of_le htz h⟩

lemma S_eq_one_of_le {t : ℝ} (ht : ∀ x ∈ X.supp, t ≤ x) : X.S t = 1 := by
  unfold S
  rw [Finset.filter_true_of_mem ht]
  exact X.total

lemma Sgt_eq_zero_of_ge {t : ℝ} (ht : ∀ x ∈ X.supp, x ≤ t) : X.Sgt t = 0 := by
  unfold Sgt
  rw [Finset.filter_false_of_mem (fun x hx => not_lt.2 (ht x hx))]
  simp

lemma Sgt_eq_one_of_lt {t : ℝ} (ht : ∀ x ∈ X.supp, t < x) : X.Sgt t = 1 := by
  unfold Sgt
  rw [Finset.filter_true_of_mem ht]
  exact X.total

/-! ### Tail telescoping -/

/-- `Σ_{x > t} [H(S x) - H(Sgt x)] = H(P(X>t)) - H(0)`, for any function `H`. -/
lemma tail_gt (H : ℝ → ℝ) (t : ℝ) :
    ∑ x ∈ X.supp.filter (fun x => t < x), (H (X.S x) - H (X.Sgt x)) = H (X.Sgt t) - H 0 := by
  suffices key : ∀ n : ℕ, ∀ t : ℝ, (X.supp.filter (fun x => t < x)).card = n →
      ∑ x ∈ X.supp.filter (fun x => t < x), (H (X.S x) - H (X.Sgt x)) = H (X.Sgt t) - H 0 from
    key _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t hcard
    by_cases hne : (X.supp.filter (fun x => t < x)).Nonempty
    · set F := X.supp.filter (fun x => t < x) with hF
      set z := F.min' hne with hz
      have hzF : z ∈ F := Finset.min'_mem F hne
      have hzsupp : z ∈ X.supp := (Finset.mem_filter.1 hzF).1
      have htz : t < z := (Finset.mem_filter.1 hzF).2
      have hzmin : ∀ w ∈ X.supp, t < w → z ≤ w := fun w hw htw =>
        Finset.min'_le F w (Finset.mem_filter.2 ⟨hw, htw⟩)
      have hsplit : F = insert z (X.supp.filter (fun x => z < x)) := by
        ext w
        simp only [hF, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hw, htw⟩
          rcases eq_or_lt_of_le (hzmin w hw htw) with h | h
          · left; exact h.symm
          · right; exact ⟨hw, h⟩
        · rintro (rfl | ⟨hw, h⟩)
          · exact ⟨hzsupp, htz⟩
          · exact ⟨hw, lt_trans htz h⟩
      have hznot : z ∉ X.supp.filter (fun x => z < x) := by simp
      have hcard' : (X.supp.filter (fun x => z < x)).card < n := by
        rw [← hcard, hsplit, Finset.card_insert_of_notMem hznot]
        omega
      rw [hsplit, Finset.sum_insert hznot, ih _ hcard' z rfl, X.Sgt_eq_S_of_gap htz hzmin]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : X.Sgt t = 0 := by unfold Sgt; rw [hne, Finset.sum_empty]
      rw [hne, Finset.sum_empty, h0]
      ring

/-- `Σ_{x ≥ t} [H(S x) - H(Sgt x)] = H(P(X≥t)) - H(0)`. -/
lemma tail_ge (H : ℝ → ℝ) (t : ℝ) :
    ∑ x ∈ X.supp.filter (fun x => t ≤ x), (H (X.S x) - H (X.Sgt x)) = H (X.S t) - H 0 := by
  by_cases ht : t ∈ X.supp
  · have hfilt : X.supp.filter (fun y => t ≤ y) = insert t (X.supp.filter (fun y => t < y)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hy, hxy⟩
        rcases eq_or_lt_of_le hxy with h | h
        · left; exact h.symm
        · right; exact ⟨hy, h⟩
      · rintro (rfl | ⟨hy, h⟩)
        · exact ⟨ht, le_rfl⟩
        · exact ⟨hy, h.le⟩
    rw [hfilt, Finset.sum_insert (by simp), X.tail_gt H t]
    ring
  · have hfilt : X.supp.filter (fun y => t ≤ y) = X.supp.filter (fun y => t < y) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hy, h⟩
        refine ⟨hy, lt_of_le_of_ne h ?_⟩
        rintro rfl; exact ht hy
      · rintro ⟨hy, h⟩; exact ⟨hy, h.le⟩
    rw [hfilt, X.tail_gt H t, X.S_eq_Sgt_of_not_mem ht]

/-- The rank weights sum to `H 1 - H 0`. -/
lemma sum_rank (H : ℝ → ℝ) :
    ∑ x ∈ X.supp, (H (X.S x) - H (X.Sgt x)) = H 1 - H 0 := by
  set t := X.supp.min' X.supp_nonempty - 1
  have ht : ∀ x ∈ X.supp, t < x := fun x hx => by
    have := Finset.min'_le X.supp x hx
    simp only [t]; linarith
  have := X.tail_gt H t
  rwa [Finset.filter_true_of_mem ht, X.Sgt_eq_one_of_lt ht] at this


/-! ### Push-forward -/

lemma map_supp (f : ℝ → ℝ) : (X.map f).supp = X.supp.image f := rfl

lemma map_p (f : ℝ → ℝ) (y : ℝ) :
    (X.map f).p y = ∑ x ∈ X.supp.filter (fun x => f x = y), X.p x := rfl

/-- Sums over a filter of the push-forward, pulled back. -/
lemma map_sum_filter (f : ℝ → ℝ) (P : ℝ → Prop) [DecidablePred P] :
    ∑ y ∈ (X.map f).supp.filter P, (X.map f).p y = ∑ x ∈ X.supp.filter (fun x => P (f x)), X.p x := by
  rw [map_supp]
  simp only [map_p]
  rw [← Finset.sum_fiberwise_of_maps_to (s := X.supp.filter (fun x => P (f x)))
    (t := (X.supp.image f).filter P) (g := f)]
  · apply Finset.sum_congr rfl
    intro y hy
    have hPy : P y := (Finset.mem_filter.1 hy).2
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hfx⟩; exact ⟨⟨hx, hfx ▸ hPy⟩, hfx⟩
    · rintro ⟨⟨hx, _⟩, hfx⟩; exact ⟨hx, hfx⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_image_of_mem f hx.1, hx.2⟩

lemma map_S (f : ℝ → ℝ) (y : ℝ) :
    (X.map f).S y = ∑ x ∈ X.supp.filter (fun x => y ≤ f x), X.p x :=
  X.map_sum_filter f (fun z => y ≤ z)

lemma map_Sgt (f : ℝ → ℝ) (y : ℝ) :
    (X.map f).Sgt y = ∑ x ∈ X.supp.filter (fun x => y < f x), X.p x :=
  X.map_sum_filter f (fun z => y < z)

/-- Sum of a function of the value against the push-forward masses. -/
lemma map_sum_mul (f : ℝ → ℝ) (g : ℝ → ℝ) :
    ∑ y ∈ (X.map f).supp, (X.map f).p y * g y = ∑ x ∈ X.supp, X.p x * g (f x) := by
  rw [map_supp]
  simp only [map_p, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := X.supp) (t := X.supp.image f) (g := f)
    (fun x hx => Finset.mem_image_of_mem f hx)]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.1 hx).2]

lemma map_mean (f : ℝ → ℝ) : (X.map f).mean = ∑ x ∈ X.supp, X.p x * f x :=
  X.map_sum_mul f id

lemma map_card_le (f : ℝ → ℝ) : (X.map f).supp.card ≤ X.supp.card := Finset.card_image_le

lemma map_InI {a b : ℝ} (f : ℝ → ℝ) (hf : ∀ x ∈ X.supp, f x ∈ Set.Icc a b) :
    (X.map f).InI a b := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact hf x hx

/-- **Transport lemma** (CREDIT/H8-note Lemma "layer form on a weakly ordered list", in
push-forward form): if `f` is monotone on the support, then
`V_h(f(X)) = Σ_x [h(S x) - h(Sgt x)] u(f x)`, for arbitrary functions `u`, `h`. -/
lemma V_map (u h f : ℝ → ℝ) (hf : MonotoneOn f X.supp) :
    V u h (X.map f) = ∑ x ∈ X.supp, (h (X.S x) - h (X.Sgt x)) * u (f x) := by
  unfold V
  rw [map_supp]
  rw [← Finset.sum_fiberwise_of_maps_to (s := X.supp) (t := X.supp.image f) (g := f)
    (fun x hx => Finset.mem_image_of_mem f hx)]
  apply Finset.sum_congr rfl
  intro y hy
  have hfib : ∀ x ∈ X.supp.filter (fun x => f x = y),
      (h (X.S x) - h (X.Sgt x)) * u (f x) = (h (X.S x) - h (X.Sgt x)) * u y := by
    intro x hx; rw [(Finset.mem_filter.1 hx).2]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_mul]
  congr 1
  -- the fibre
  set B := X.supp.filter (fun x => f x = y) with hB
  have hBne : B.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  set lo := B.min' hBne
  set hi := B.max' hBne
  have hloB : lo ∈ B := Finset.min'_mem B hBne
  have hhiB : hi ∈ B := Finset.max'_mem B hBne
  have hlo : lo ∈ X.supp ∧ f lo = y := Finset.mem_filter.1 hloB
  have hhi : hi ∈ X.supp ∧ f hi = y := Finset.mem_filter.1 hhiB
  have hge : ∀ x ∈ X.supp, (y ≤ f x ↔ lo ≤ x) := by
    intro x hx
    constructor
    · intro hyx
      by_contra hlt
      push Not at hlt
      have h1 : f x ≤ f lo := hf hx hlo.1 hlt.le
      have hfx : f x = y := le_antisymm (hlo.2 ▸ h1) hyx
      have := Finset.min'_le B x (Finset.mem_filter.2 ⟨hx, hfx⟩)
      exact absurd this (not_le.2 hlt)
    · intro hlox
      rw [← hlo.2]; exact hf hlo.1 hx hlox
  have hgt : ∀ x ∈ X.supp, (y < f x ↔ hi < x) := by
    intro x hx
    constructor
    · intro hyx
      by_contra hle
      push Not at hle
      have h1 : f x ≤ f hi := hf hx hhi.1 hle
      rw [hhi.2] at h1
      exact absurd hyx (not_lt.2 h1)
    · intro hhix
      have h1 : f hi ≤ f x := hf hhi.1 hx hhix.le
      rw [hhi.2] at h1
      rcases eq_or_lt_of_le h1 with h | h
      · have := Finset.le_max' B x (Finset.mem_filter.2 ⟨hx, h.symm⟩)
        exact absurd this (not_le.2 hhix)
      · exact h
  have hS : (X.map f).S y = X.S lo := by
    rw [map_S]; unfold S
    congr 1; ext x; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨hx, (hge x hx).1 h⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, (hge x hx).2 h⟩
  have hSgt : (X.map f).Sgt y = X.Sgt hi := by
    rw [map_Sgt]; unfold Sgt
    congr 1; ext x; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨hx, (hgt x hx).1 h⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, (hgt x hx).2 h⟩
  rw [hS, hSgt]
  -- split the tail `x ≥ lo` into the fibre and the tail `x > hi`
  have hsplit := Finset.sum_filter_add_sum_filter_not (X.supp.filter (fun x => lo ≤ x))
    (fun x => hi < x) (fun x => h (X.S x) - h (X.Sgt x))
  rw [X.tail_ge h lo] at hsplit
  simp only [Finset.filter_filter] at hsplit
  have e1 : X.supp.filter (fun x => lo ≤ x ∧ hi < x) = X.supp.filter (fun x => hi < x) := by
    ext x; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, _, h⟩; exact ⟨hx, h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, le_trans (Finset.min'_le B hi hhiB) h.le, h⟩
  have e2 : X.supp.filter (fun x => lo ≤ x ∧ ¬ hi < x) = B := by
    ext x; simp only [Finset.mem_filter, hB]
    constructor
    · rintro ⟨hx, hlox, hxhi⟩
      push Not at hxhi
      refine ⟨hx, le_antisymm ?_ ?_⟩
      · rw [← hhi.2]; exact hf hx hhi.1 hxhi
      · rw [← hlo.2]; exact hf hlo.1 hx hlox
    · rintro ⟨hx, hfx⟩
      exact ⟨hx, Finset.min'_le B x (Finset.mem_filter.2 ⟨hx, hfx⟩),
        not_lt.2 (Finset.le_max' B x (Finset.mem_filter.2 ⟨hx, hfx⟩))⟩
  rw [e1, e2, X.tail_gt h hi] at hsplit
  linarith

/-! ### Layer form -/

lemma prev_eq_of_gap {t z : ℝ} (ht : t ∈ X.supp) (htz : t < z)
    (hgap : ∀ w ∈ X.supp, t < w → z ≤ w) : X.prev z = t := by
  unfold prev
  have hne : (X.supp.filter (fun x => x < z)).Nonempty := ⟨t, Finset.mem_filter.2 ⟨ht, htz⟩⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  apply le_antisymm
  · apply Finset.max'_le
    intro w hw
    rw [Finset.mem_filter] at hw
    by_contra h
    push Not at h
    exact absurd (hgap w hw.1 h) (not_le.2 hw.2)
  · exact Finset.le_max' _ t (Finset.mem_filter.2 ⟨ht, htz⟩)

lemma prev_le (t : ℝ) : X.prev t ≤ t := by
  unfold prev
  split_ifs with hne
  · have := Finset.max'_mem _ hne
    exact (Finset.mem_filter.1 this).2.le
  · exact le_rfl

lemma prev_mem_or_eq (t : ℝ) : X.prev t ∈ X.supp ∨ X.prev t = t := by
  unfold prev
  split_ifs with hne
  · left; exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).1
  · right; rfl

/-- Top value `x_n`. -/
noncomputable def top : ℝ := X.supp.max' X.supp_nonempty
/-- Bottom value `x_1`. -/
noncomputable def bot : ℝ := X.supp.min' X.supp_nonempty

lemma le_top {x : ℝ} (hx : x ∈ X.supp) : x ≤ X.top := Finset.le_max' _ x hx
lemma bot_le {x : ℝ} (hx : x ∈ X.supp) : X.bot ≤ x := Finset.min'_le _ x hx
lemma top_mem : X.top ∈ X.supp := Finset.max'_mem _ _
lemma bot_mem : X.bot ∈ X.supp := Finset.min'_mem _ _

/-- Partial layer form from a value `t` upward. -/
lemma layer_from (H φ : ℝ → ℝ) (t : ℝ) (ht : t ∈ X.supp) :
    ∑ x ∈ X.supp.filter (fun x => t ≤ x), (H (X.S x) - H (X.Sgt x)) * φ x =
      H (X.S t) * φ t - H 0 * φ X.top +
        ∑ x ∈ X.supp.filter (fun x => t < x), H (X.S x) * (φ x - φ (X.prev x)) := by
  suffices key : ∀ n : ℕ, ∀ t ∈ X.supp, (X.supp.filter (fun x => t < x)).card = n →
      ∑ x ∈ X.supp.filter (fun x => t ≤ x), (H (X.S x) - H (X.Sgt x)) * φ x =
      H (X.S t) * φ t - H 0 * φ X.top +
        ∑ x ∈ X.supp.filter (fun x => t < x), H (X.S x) * (φ x - φ (X.prev x)) from
    key _ t ht rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hcard
    have hfilt : X.supp.filter (fun y => t ≤ y) = insert t (X.supp.filter (fun y => t < y)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hy, hxy⟩
        rcases eq_or_lt_of_le hxy with h | h
        · left; exact h.symm
        · right; exact ⟨hy, h⟩
      · rintro (rfl | ⟨hy, h⟩)
        · exact ⟨ht, le_rfl⟩
        · exact ⟨hy, h.le⟩
    rw [hfilt, Finset.sum_insert (by simp)]
    by_cases hne : (X.supp.filter (fun x => t < x)).Nonempty
    · set F := X.supp.filter (fun x => t < x) with hF
      set z := F.min' hne with hz
      have hzF : z ∈ F := Finset.min'_mem F hne
      have hzsupp : z ∈ X.supp := (Finset.mem_filter.1 hzF).1
      have htz : t < z := (Finset.mem_filter.1 hzF).2
      have hzmin : ∀ w ∈ X.supp, t < w → z ≤ w := fun w hw htw =>
        Finset.min'_le F w (Finset.mem_filter.2 ⟨hw, htw⟩)
      have hFz : F = X.supp.filter (fun x => z ≤ x) := by
        ext w
        simp only [hF, Finset.mem_filter]
        constructor
        · rintro ⟨hw, htw⟩; exact ⟨hw, hzmin w hw htw⟩
        · rintro ⟨hw, h⟩; exact ⟨hw, lt_of_lt_of_le htz h⟩
      have hsplit : F = insert z (X.supp.filter (fun x => z < x)) := by
        rw [hFz]
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hw, h⟩
          rcases eq_or_lt_of_le h with h | h
          · left; exact h.symm
          · right; exact ⟨hw, h⟩
        · rintro (rfl | ⟨hw, h⟩)
          · exact ⟨hzsupp, le_rfl⟩
          · exact ⟨hw, h.le⟩
      have hznot : z ∉ X.supp.filter (fun x => z < x) := by simp
      have hcard' : (X.supp.filter (fun x => z < x)).card < n := by
        rw [← hcard, hsplit, Finset.card_insert_of_notMem hznot]
        omega
      have IH := ih _ hcard' z hzsupp rfl
      have hprev : X.prev z = t := X.prev_eq_of_gap ht htz hzmin
      have hSgt : X.Sgt t = X.S z := X.Sgt_eq_S_of_gap htz hzmin
      -- rewrite the remaining sums
      have e1 : ∑ x ∈ F, (H (X.S x) - H (X.Sgt x)) * φ x =
          ∑ x ∈ X.supp.filter (fun x => z ≤ x), (H (X.S x) - H (X.Sgt x)) * φ x := by
        rw [hFz]
      rw [e1, IH, hsplit, Finset.sum_insert hznot, hprev, hSgt]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have htop : X.top = t := by
        apply le_antisymm _ (X.le_top ht)
        by_contra h
        push Not at h
        have : X.top ∈ X.supp.filter (fun x => t < x) := Finset.mem_filter.2 ⟨X.top_mem, h⟩
        rw [hne] at this
        exact absurd this (Finset.notMem_empty _)
      have h0 : X.Sgt t = 0 := by unfold Sgt; rw [hne, Finset.sum_empty]
      rw [hne, Finset.sum_empty, Finset.sum_empty, h0, htop]
      ring

/-- **Layer form**: `Σ_x [H(S x) - H(Sgt x)] φ(x) = H(1) φ(x_1) - H(0) φ(x_n)
+ Σ_{x > x_1} H(S x) (φ x - φ(prev x))`. -/
lemma layer (H φ : ℝ → ℝ) :
    ∑ x ∈ X.supp, (H (X.S x) - H (X.Sgt x)) * φ x =
      H 1 * φ X.bot - H 0 * φ X.top +
        ∑ x ∈ X.supp.filter (fun x => X.bot < x), H (X.S x) * (φ x - φ (X.prev x)) := by
  have h1 := X.layer_from H φ X.bot X.bot_mem
  have hall : X.supp.filter (fun x => X.bot ≤ x) = X.supp :=
    Finset.filter_true_of_mem (fun x hx => X.bot_le hx)
  rwa [hall, X.S_eq_one_of_le (fun x hx => X.bot_le hx)] at h1

lemma prev_lt_of_bot_lt {x : ℝ} (hx : x ∈ X.supp) (hb : X.bot < x) : X.prev x < x := by
  unfold prev
  have hne : (X.supp.filter (fun y => y < x)).Nonempty :=
    ⟨X.bot, Finset.mem_filter.2 ⟨X.bot_mem, hb⟩⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2

lemma prev_mem_of_bot_lt {x : ℝ} (hb : X.bot < x) : X.prev x ∈ X.supp := by
  unfold prev
  have hne : (X.supp.filter (fun y => y < x)).Nonempty :=
    ⟨X.bot, Finset.mem_filter.2 ⟨X.bot_mem, hb⟩⟩
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).1

/-- Telescoping of the increments: `Σ_{x > x_1} (φ x - φ(prev x)) = φ(x_n) - φ(x_1)`. -/
lemma sum_increments (φ : ℝ → ℝ) :
    ∑ x ∈ X.supp.filter (fun x => X.bot < x), (φ x - φ (X.prev x)) = φ X.top - φ X.bot := by
  have := X.layer (fun _ => 1) φ
  simp only [sub_self, zero_mul, Finset.sum_const_zero, one_mul] at this
  linarith

/-- The masses as rank weights of the identity weighting. -/
lemma sum_filter_p_eq (P : ℝ → Prop) [DecidablePred P] :
    ∑ x ∈ X.supp.filter P, X.p x = ∑ x ∈ X.supp.filter P, (X.S x - X.Sgt x) :=
  Finset.sum_congr rfl (fun x hx => (X.S_sub_Sgt (Finset.mem_filter.1 hx).1).symm)

end Lottery

namespace Lottery
variable (X : Lottery)

/-- Right neighbour of `z` capped by `c > z`. -/
lemma exists_right_nbr (z c : ℝ) (hzc : z < c) :
    ∃ R, z < R ∧ R ≤ c ∧ (∀ w ∈ X.supp, z < w → R ≤ w) ∧ (R = c ∨ R ∈ X.supp) := by
  classical
  set T := insert c (X.supp.filter (fun w => z < w))
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  refine ⟨T.min' hT, ?_, Finset.min'_le T c (Finset.mem_insert_self _ _), ?_, ?_⟩
  · have hm := Finset.min'_mem T hT
    rcases Finset.mem_insert.1 hm with h | h
    · rw [h]; exact hzc
    · exact (Finset.mem_filter.1 h).2
  · intro w hw hzw
    exact Finset.min'_le T w (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hw, hzw⟩))
  · have hm := Finset.min'_mem T hT
    rcases Finset.mem_insert.1 hm with h | h
    · left; exact h
    · right; exact (Finset.mem_filter.1 h).1

/-- Left neighbour of `z` capped by `c < z`. -/
lemma exists_left_nbr (z c : ℝ) (hcz : c < z) :
    ∃ L, L < z ∧ c ≤ L ∧ (∀ w ∈ X.supp, w < z → w ≤ L) ∧ (L = c ∨ L ∈ X.supp) := by
  classical
  set T := insert c (X.supp.filter (fun w => w < z))
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  refine ⟨T.max' hT, ?_, Finset.le_max' T c (Finset.mem_insert_self _ _), ?_, ?_⟩
  · have hm := Finset.max'_mem T hT
    rcases Finset.mem_insert.1 hm with h | h
    · rw [h]; exact hcz
    · exact (Finset.mem_filter.1 h).2
  · intro w hw hwz
    exact Finset.le_max' T w (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hw, hwz⟩))
  · have hm := Finset.max'_mem T hT
    rcases Finset.mem_insert.1 hm with h | h
    · left; exact h
    · right; exact (Finset.mem_filter.1 h).1

end Lottery

/-! ### Consequences for `V` -/

lemma V_layer (u h : ℝ → ℝ) (X : Lottery) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    V u h X = u X.bot + ∑ x ∈ X.supp.filter (fun x => X.bot < x), h (X.S x) * (u x - u (X.prev x)) := by
  unfold V
  rw [X.layer h u, h0, h1]
  ring

/-- Lemma "monotone in h" (H8-note Lemma lem:monlin, first half). -/
lemma V_mono_h (a b : ℝ) (u h₁ h₂ : ℝ → ℝ) (X : Lottery) (hX : X.InI a b)
    (hu : MonotoneOn u (Set.Icc a b))
    (h₁0 : h₁ 0 = 0) (h₁1 : h₁ 1 = 1) (h₂0 : h₂ 0 = 0) (h₂1 : h₂ 1 = 1)
    (hle : ∀ s ∈ Set.Icc (0:ℝ) 1, h₁ s ≤ h₂ s) : V u h₁ X ≤ V u h₂ X := by
  rw [V_layer u h₁ X h₁0 h₁1, V_layer u h₂ X h₂0 h₂1]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro x hx
  have hx' := Finset.mem_filter.1 hx
  have hpm := X.prev_mem_of_bot_lt hx'.2
  have hinc : 0 ≤ u x - u (X.prev x) :=
    sub_nonneg.2 (hu (hX _ hpm) (hX _ hx'.1) (X.prev_le x))
  exact mul_le_mul_of_nonneg_right (hle _ (X.S_mem x)) hinc

/-- Lemma "affine in h" (H8-note Lemma lem:monlin, second half). -/
lemma gap_affine (u h₁ h₂ : ℝ → ℝ) (X : Lottery) (δ : ℝ) :
    gap u (fun s => (1 - δ) * h₁ s + δ * h₂ s) X = (1 - δ) * gap u h₁ X + δ * gap u h₂ X := by
  unfold gap V
  have : ∀ x ∈ X.supp, ((1 - δ) * h₁ (X.S x) + δ * h₂ (X.S x) -
      ((1 - δ) * h₁ (X.Sgt x) + δ * h₂ (X.Sgt x))) * u x =
      (1 - δ) * ((h₁ (X.S x) - h₁ (X.Sgt x)) * u x) + δ * ((h₂ (X.S x) - h₂ (X.Sgt x)) * u x) := by
    intro x _; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end LPB1

namespace LPB1

/-! ## Fidelity bridge: the CREDIT indexed formulas (partB l.17) -/

/-- CREDIT levels for an enumeration `e` of the values (0-indexed):
`S_i = Σ_{j ≥ i} p(e j)`, so `S_0 = 1` and `S_n = 0`. -/
noncomputable def Sidx (X : Lottery) {n : ℕ} (e : Fin n → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j.val), X.p (e j)

/-- For any strictly increasing enumeration `x_1 < ... < x_n` of the values of `X`, `V_h(X)`
equals CREDIT's `Σ_i [h(S_i) - h(S_{i+1})] u(x_i)`, `E X = Σ_i p_i x_i`, and `X` has `n`
values. -/
theorem V_eq_credit (u h : ℝ → ℝ) (X : Lottery) {n : ℕ} (e : Fin n → ℝ) (he : StrictMono e)
    (himg : Finset.univ.image e = X.supp) :
    V u h X = ∑ i : Fin n, (h (Sidx X e i) - h (Sidx X e (i + 1))) * u (e i) ∧
      X.mean = ∑ i : Fin n, X.p (e i) * e i ∧ X.supp.card = n := by
  classical
  have hinj : Function.Injective e := he.injective
  have hsum : ∀ F : ℝ → ℝ, ∑ y ∈ X.supp, F y = ∑ i : Fin n, F (e i) := by
    intro F; rw [← himg, Finset.sum_image (fun i _ j _ hij => hinj hij)]
  have hS : ∀ i : Fin n, X.S (e i) = Sidx X e i := by
    intro i
    unfold Lottery.S Sidx
    rw [← himg, Finset.filter_image, Finset.sum_image (fun i _ j _ hij => hinj hij)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [he.le_iff_le, Fin.le_iff_val_le_val]
  have hSgt : ∀ i : Fin n, X.Sgt (e i) = Sidx X e (i + 1) := by
    intro i
    unfold Lottery.Sgt Sidx
    rw [← himg, Finset.filter_image, Finset.sum_image (fun i _ j _ hij => hinj hij)]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [he.lt_iff_lt, Fin.lt_iff_val_lt_val]
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold V
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hS, hSgt]
  · unfold Lottery.mean; exact hsum _
  · rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Every lottery has a strictly increasing enumeration of its values. -/
theorem exists_enum (X : Lottery) :
    ∃ (n : ℕ) (e : Fin n → ℝ), StrictMono e ∧ Finset.univ.image e = X.supp :=
  ⟨_, X.supp.orderEmbOfFin rfl, (X.supp.orderEmbOfFin rfl).strictMono,
    Finset.image_orderEmbOfFin_univ X.supp rfl⟩

/-- Conversely, CREDIT data `x_1 < ... < x_n`, `p_i > 0`, `Σ p_i = 1` define a lottery with
these values and masses. -/
noncomputable def ofCredit {n : ℕ} (x : Fin n → ℝ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (h1 : ∑ i, p i = 1) : Lottery where
  supp := Finset.univ.image x
  p := fun y => ∑ i ∈ Finset.univ.filter (fun i => x i = y), p i
  pos := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.sum_pos (fun j _ => hp j) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  total := by
    rw [Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem x (Finset.mem_univ i))]
    exact h1

lemma ofCredit_p {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (i : Fin n) : (ofCredit x p hp h1).p (x i) = p i := by
  show ∑ j ∈ Finset.univ.filter (fun j => x j = x i), p j = p i
  rw [Finset.sum_eq_single i]
  · intro j hj hji; exact absurd (hx.injective (Finset.mem_filter.1 hj).2) hji
  · intro hc; exact absurd (by simp : i ∈ Finset.univ.filter (fun j => x j = x i)) hc

/-- `V` of the lottery built from CREDIT data is CREDIT's formula. -/
theorem V_ofCredit (u h : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) :
    V u h (ofCredit x p hp h1) = ∑ i : Fin n,
      (h (∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val ≤ j.val), p j) -
        h (∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val + 1 ≤ j.val), p j)) * u (x i) := by
  rw [(V_eq_credit u h (ofCredit x p hp h1) x hx rfl).1]
  unfold Sidx
  simp only [ofCredit_p x hx p hp h1]

end LPB1

namespace LPB1

/-! ## CREDIT Part B, Lemma 2.10 (pB:cut) -/

/-- **Lemma 2.10 (cut).**  For every utility `u`, weighting `h`, lottery `X` and `c`:
`V_h(X) = V_h(X ∧ c) + V_h(X ∨ c) - u(c)`, where `X ∧ c` and `X ∨ c` are the laws of
`min(X,c)` and `max(X,c)`.  Only `h 0 = 0`, `h 1 = 1` are used; `u` is arbitrary and `c` need
not lie in `I`. -/
theorem cut_lemma (u h : ℝ → ℝ) (h0 : h 0 = 0) (h1 : h 1 = 1) (X : Lottery) (c : ℝ) :
    V u h X = V u h (X.map (fun x => min x c)) + V u h (X.map (fun x => max x c)) - u c := by
  have hmin : MonotoneOn (fun x => min x c) X.supp := fun x _ y _ hxy => min_le_min_right c hxy
  have hmax : MonotoneOn (fun x => max x c) X.supp := fun x _ y _ hxy => max_le_max_right c hxy
  rw [X.V_map u h _ hmin, X.V_map u h _ hmax, ← Finset.sum_add_distrib]
  have hpt : ∀ x ∈ X.supp, (h (X.S x) - h (X.Sgt x)) * u (min x c) +
      (h (X.S x) - h (X.Sgt x)) * u (max x c) =
      (h (X.S x) - h (X.Sgt x)) * u x + (h (X.S x) - h (X.Sgt x)) * u c := by
    intro x _
    rcases le_total x c with hxc | hxc
    · rw [min_eq_left hxc, max_eq_right hxc]
    · rw [min_eq_right hxc, max_eq_left hxc]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, X.sum_rank h, h0, h1]
  unfold V
  ring

/-- Second identity of the cut lemma (H8-note Lemma lem:cut): with `m₁ = E(X ∧ c)`,
`m₂ = E(X ∨ c)`, `E X = m₁ + m₂ - c` and
`gap(X) = gap(X ∧ c) + gap(X ∨ c) + [u(m₁) + u(m₂) - u(c) - u(m₁ + m₂ - c)]`. -/
theorem cut_lemma_gap (u h : ℝ → ℝ) (h0 : h 0 = 0) (h1 : h 1 = 1) (X : Lottery) (c : ℝ) :
    X.mean = (X.map (fun x => min x c)).mean + (X.map (fun x => max x c)).mean - c ∧
    gap u h X = gap u h (X.map (fun x => min x c)) + gap u h (X.map (fun x => max x c)) +
      (u (X.map (fun x => min x c)).mean + u (X.map (fun x => max x c)).mean - u c -
        u ((X.map (fun x => min x c)).mean + (X.map (fun x => max x c)).mean - c)) := by
  have hmean : X.mean = (X.map (fun x => min x c)).mean + (X.map (fun x => max x c)).mean - c := by
    rw [X.map_mean, X.map_mean, ← Finset.sum_add_distrib]
    have hpt : ∀ x ∈ X.supp, X.p x * min x c + X.p x * max x c = X.p x * x + X.p x * c := by
      intro x _
      rcases le_total x c with hxc | hxc
      · rw [min_eq_left hxc, max_eq_right hxc]
      · rw [min_eq_right hxc, max_eq_left hxc]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, X.total]
    unfold Lottery.mean; ring
  refine ⟨hmean, ?_⟩
  unfold gap
  rw [← hmean, cut_lemma u h h0 h1 X c]
  ring

end LPB1

namespace LPB1

/-! ## CREDIT Part B, Lemma 2.8 (pB:merge), part (i) -/

namespace Lottery

variable (X : Lottery)

/-- Splitting the tail `x ≥ xi` into the block `[xi,xj]` and the tail `x > xj`. -/
lemma sum_tail_split (F : ℝ → ℝ) {xi xj : ℝ} (hij : xi ≤ xj) :
    ∑ x ∈ X.supp.filter (fun x => xi ≤ x), F x =
      ∑ x ∈ X.supp.filter (fun x => xi ≤ x ∧ x ≤ xj), F x +
        ∑ x ∈ X.supp.filter (fun x => xj < x), F x := by
  rw [← Finset.sum_union]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, h⟩
      rcases le_or_gt x xj with h' | h'
      · left; exact ⟨hx, h, h'⟩
      · right; exact ⟨hx, h'⟩
    · rintro (⟨hx, h, _⟩ | ⟨hx, h⟩)
      · exact ⟨hx, h⟩
      · exact ⟨hx, le_trans hij h.le⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter] at hx hx'
    exact absurd hx.2.2 (not_le.2 hx'.2)

/-- Conditional mean of the block of values in `[xi, xj]`. -/
noncomputable def blockMean (xi xj : ℝ) : ℝ :=
  (∑ x ∈ X.supp.filter (fun x => xi ≤ x ∧ x ≤ xj), X.p x * x) /
    (∑ x ∈ X.supp.filter (fun x => xi ≤ x ∧ x ≤ xj), X.p x)

/-- `X` with the values in `[xi, xj]` replaced by their conditional mean (same total mass). -/
noncomputable def merge (xi xj : ℝ) : Lottery :=
  X.map (fun x => if xi ≤ x ∧ x ≤ xj then X.blockMean xi xj else x)

end Lottery

lemma rank_nonneg {h : ℝ → ℝ} (hw : IsWeighting h) (X : Lottery) (x : ℝ) :
    0 ≤ h (X.S x) - h (X.Sgt x) :=
  sub_nonneg.2 (hw.1 (X.Sgt_mem x) (X.S_mem x) (X.Sgt_le_S x))

/-- **Lemma 2.8 (i) (merging).**  Let `xi < xj` be values of `X`, `u` a utility on `I` that is
concave on `[xi, xj]`, `h` a weighting, and suppose that for every value `x` with
`xi < x ≤ xj` the level `h(S x)` lies weakly below the chord of `h` on `[S_{j+1}, S_i]`
(`S_i = P(X ≥ xi)`, `S_{j+1} = P(X > xj)`).  Then the lottery `X'` obtained by replacing the
values in `[xi, xj]` by their conditional mean `ȳ` (with their total mass) has the same mean,
its values are `ȳ` together with the values of `X` outside `[xi,xj]`, with `xi < ȳ < xj`
(so it has `#(values outside) + 1` values), it lies in `I`, and `gap_h(X') ≥ gap_h(X)`. -/
theorem merge_lemma (a b : ℝ) (u h : ℝ → ℝ) (hu : IsUtility a b u) (hw : IsWeighting h)
    (X : Lottery) (hX : X.InI a b) (xi xj : ℝ) (hxi : xi ∈ X.supp) (hxj : xj ∈ X.supp)
    (hij : xi < xj) (hconc : ConcaveOn ℝ (Set.Icc xi xj) u)
    (hchord : ∀ x ∈ X.supp, xi < x → x ≤ xj →
      h (X.S x) ≤ h (X.Sgt xj) + (h (X.S xi) - h (X.Sgt xj)) / (X.S xi - X.Sgt xj) *
        (X.S x - X.Sgt xj)) :
    (X.merge xi xj).mean = X.mean ∧ gap u h X ≤ gap u h (X.merge xi xj) ∧
    (X.merge xi xj).supp = insert (X.blockMean xi xj) (X.supp.filter (fun x => ¬ (xi ≤ x ∧ x ≤ xj))) ∧
    X.blockMean xi xj ∉ X.supp.filter (fun x => ¬ (xi ≤ x ∧ x ≤ xj)) ∧
    xi < X.blockMean xi xj ∧ X.blockMean xi xj < xj ∧ (X.merge xi xj).InI a b := by
  classical
  set B := X.supp.filter (fun x => xi ≤ x ∧ x ≤ xj) with hB
  set PB := ∑ x ∈ B, X.p x with hPB
  set PBx := ∑ x ∈ B, X.p x * x with hPBx
  set ybar := X.blockMean xi xj with hybar
  have hybar' : ybar = PBx / PB := rfl
  have hxiB : xi ∈ B := Finset.mem_filter.2 ⟨hxi, le_rfl, hij.le⟩
  have hxjB : xj ∈ B := Finset.mem_filter.2 ⟨hxj, hij.le, le_rfl⟩
  have hBsupp : ∀ x ∈ B, x ∈ X.supp ∧ xi ≤ x ∧ x ≤ xj := fun x hx => Finset.mem_filter.1 hx
  have hPBpos : 0 < PB := Finset.sum_pos' (fun x hx => X.p_nonneg (hBsupp x hx).1)
    ⟨xi, hxiB, X.pos xi hxi⟩
  -- xi < ybar < xj
  have hlow : xi < ybar := by
    rw [hybar', lt_div_iff₀ hPBpos, hPB, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro x hx
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hBsupp x hx).2.1 (X.p_nonneg (hBsupp x hx).1)
    · exact ⟨xj, hxjB, by rw [mul_comm]; exact mul_lt_mul_of_pos_left hij (X.pos xj hxj)⟩
  have hupp : ybar < xj := by
    rw [hybar', div_lt_iff₀ hPBpos, hPB, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro x hx
      rw [mul_comm xj]
      exact mul_le_mul_of_nonneg_left (hBsupp x hx).2.2 (X.p_nonneg (hBsupp x hx).1)
    · exact ⟨xi, hxiB, by rw [mul_comm xj]; exact mul_lt_mul_of_pos_left hij (X.pos xi hxi)⟩
  set f : ℝ → ℝ := fun x => if xi ≤ x ∧ x ≤ xj then ybar else x with hf
  have hmerge : X.merge xi xj = X.map f := rfl
  have hfmono : MonotoneOn f X.supp := by
    intro x _ y _ hxy
    simp only [hf]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · -- x in block, y not: y > xj
      have : xj < y := by
        by_contra hc; push Not at hc; exact h2 ⟨le_trans h1.1 hxy, hc⟩
      linarith
    · have : x < xi := by
        by_contra hc; push Not at hc; exact h1 ⟨hc, le_trans hxy h2.2⟩
      linarith
    · exact hxy
  have hIab : Set.Icc xi xj ⊆ Set.Icc a b := by
    intro t ht
    exact ⟨le_trans (hX xi hxi).1 ht.1, le_trans ht.2 (hX xj hxj).2⟩
  -- the mean
  have hmean : (X.merge xi xj).mean = X.mean := by
    rw [hmerge, X.map_mean]
    unfold Lottery.mean
    rw [← Finset.sum_filter_add_sum_filter_not X.supp (fun x => xi ≤ x ∧ x ≤ xj),
      ← Finset.sum_filter_add_sum_filter_not X.supp (fun x => xi ≤ x ∧ x ≤ xj) (fun x => X.p x * x)]
    congr 1
    · rw [← hB]
      have : ∀ x ∈ B, X.p x * f x = X.p x * ybar := by
        intro x hx; simp only [hf, if_pos (hBsupp x hx).2]
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← hPB, hybar', mul_div_cancel₀ _ hPBpos.ne']
    · apply Finset.sum_congr rfl
      intro x hx
      simp only [hf, if_neg (Finset.mem_filter.1 hx).2]
  refine ⟨hmean, ?_, ?_, ?_, hlow, hupp, ?_⟩
  rotate_left
  · -- support description
    rw [hmerge, Lottery.map_supp]
    ext y
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hb : xi ≤ x ∧ x ≤ xj
      · left; simp only [hf, if_pos hb]
      · right; simp only [hf, if_neg hb]; exact ⟨hx, hb⟩
    · rintro (rfl | ⟨hy, hb⟩)
      · exact ⟨xi, hxi, by simp only [hf, if_pos (⟨le_rfl, hij.le⟩ : xi ≤ xi ∧ xi ≤ xj)]⟩
      · exact ⟨y, hy, by simp only [hf, if_neg hb]⟩
  · intro hmem
    exact (Finset.mem_filter.1 hmem).2 ⟨hlow.le, hupp.le⟩
  · rw [hmerge]
    apply X.map_InI
    intro x hx
    simp only [hf]
    split_ifs
    · exact hIab ⟨hlow.le, hupp.le⟩
    · exact hX x hx
  -- the gap
  unfold gap
  rw [hmean]
  apply sub_le_sub_right
  rw [hmerge, X.V_map u h f hfmono]
  unfold V
  rw [← Finset.sum_filter_add_sum_filter_not X.supp (fun x => xi ≤ x ∧ x ≤ xj),
    ← Finset.sum_filter_add_sum_filter_not X.supp (fun x => xi ≤ x ∧ x ≤ xj)
      (fun x => (h (X.S x) - h (X.Sgt x)) * u (f x))]
  have hnot : ∑ x ∈ X.supp.filter (fun x => ¬ (xi ≤ x ∧ x ≤ xj)), (h (X.S x) - h (X.Sgt x)) * u (f x)
      = ∑ x ∈ X.supp.filter (fun x => ¬ (xi ≤ x ∧ x ≤ xj)), (h (X.S x) - h (X.Sgt x)) * u x := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [hf, if_neg (Finset.mem_filter.1 hx).2]
  rw [hnot]
  apply add_le_add_left
  rw [← hB]
  have hin : ∑ x ∈ B, (h (X.S x) - h (X.Sgt x)) * u (f x) =
      (∑ x ∈ B, (h (X.S x) - h (X.Sgt x))) * u ybar := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [hf, if_pos (hBsupp x hx).2]
  rw [hin]
  -- notation
  set s0 := X.S xi with hs0
  set q := X.Sgt xj with hq
  set π : ℝ → ℝ := fun x => h (X.S x) - h (X.Sgt x) with hπ
  have hπnn : ∀ x, 0 ≤ π x := fun x => rank_nonneg hw X x
  set Pi0 := ∑ x ∈ B, π x with hPi0
  have hPi0eq : Pi0 = h s0 - h q := by
    have h1 := X.sum_tail_split π hij.le
    rw [X.tail_ge h xi, X.tail_gt h xj] at h1
    rw [hPi0, hB]
    linarith
  have hPBeq : PB = s0 - q := by
    have h1 := X.sum_tail_split X.p hij.le
    have e1 : ∑ x ∈ X.supp.filter (fun x => xi ≤ x), X.p x = s0 := rfl
    have e2 : ∑ x ∈ X.supp.filter (fun x => xj < x), X.p x = q := rfl
    rw [e1, e2] at h1
    rw [hPB, hB]; linarith
  -- Jensen
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun x _ => hπnn x) : 0 ≤ Pi0) with hPi00 | hPi0pos
  · have hz : ∀ x ∈ B, π x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hπnn x)).1 hPi00.symm
    have hP0 : Pi0 = 0 := by rw [hPi0]; exact hPi00.symm
    rw [hP0, zero_mul]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro x hx
    have := hz x hx
    simp only [hπ] at this
    rw [this, zero_mul]
  set yhat := ∑ x ∈ B, (π x / Pi0) * x with hyhat
  have hw1 : ∑ x ∈ B, π x / Pi0 = 1 := by
    rw [← Finset.sum_div, div_self hPi0pos.ne']
  have hwnn : ∀ x ∈ B, 0 ≤ π x / Pi0 := fun x _ => div_nonneg (hπnn x) hPi0pos.le
  have hmemB : ∀ x ∈ B, x ∈ Set.Icc xi xj := fun x hx => ⟨(hBsupp x hx).2.1, (hBsupp x hx).2.2⟩
  have hJ := hconc.le_map_sum hwnn hw1 hmemB
  simp only [smul_eq_mul] at hJ
  have hyhat_mem : yhat ∈ Set.Icc xi xj := by
    constructor
    · calc xi = ∑ x ∈ B, (π x / Pi0) * xi := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ yhat := Finset.sum_le_sum (fun x hx =>
            mul_le_mul_of_nonneg_left (hBsupp x hx).2.1 (hwnn x hx))
    · calc yhat ≤ ∑ x ∈ B, (π x / Pi0) * xj := Finset.sum_le_sum (fun x hx =>
            mul_le_mul_of_nonneg_left (hBsupp x hx).2.2 (hwnn x hx))
        _ = xj := by rw [← Finset.sum_mul, hw1, one_mul]
  have hsumeq : ∑ x ∈ B, π x * u x = Pi0 * ∑ x ∈ B, (π x / Pi0) * u x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hne := hPi0pos.ne'
    calc π x * u x = (Pi0 / Pi0) * (π x * u x) := by rw [div_self hne, one_mul]
      _ = Pi0 * (π x / Pi0 * u x) := by ring
  -- key inequality yhat ≤ ybar
  have hkey : yhat ≤ ybar := by
    set κ := (h s0 - h q) / (s0 - q) with hκ
    have hsq : 0 < s0 - q := by rw [← hPBeq]; exact hPBpos
    set G : ℝ → ℝ := fun s => h s - (h q + κ * (s - q)) with hG
    set Gt : ℝ → ℝ := fun s => if q < s ∧ s < s0 then G s else 0 with hGt
    have hGq : G q = 0 := by simp only [hG]; ring
    have hGs0 : G s0 = 0 := by
      simp only [hG, hκ]; field_simp; ring
    have hS_le_s0 : ∀ x ∈ X.supp, xi ≤ x → X.S x ≤ s0 := fun x _ h => X.S_antitone h
    have hSgt_ge_q : ∀ x ∈ X.supp, x ≤ xj → q ≤ X.Sgt x := fun x _ h => X.Sgt_antitone h
    -- Claim A
    have hA : ∀ x ∈ B, π x = (Gt (X.S x) - Gt (X.Sgt x)) + κ * X.p x := by
      intro x hx
      obtain ⟨hxs, hx1, hx2⟩ := hBsupp x hx
      have hSx1 : X.S x ≤ s0 := hS_le_s0 x hxs hx1
      have hSgtx : q ≤ X.Sgt x := hSgt_ge_q x hxs hx2
      have hp := X.S_sub_Sgt hxs
      have hpx := X.pos x hxs
      have e1 : Gt (X.S x) = G (X.S x) := by
        simp only [hGt]
        split_ifs with hc
        · rfl
        · have : X.S x = s0 := by
            by_contra hne
            exact hc ⟨by linarith, lt_of_le_of_ne hSx1 hne⟩
          rw [this, hGs0]
      have e2 : Gt (X.Sgt x) = G (X.Sgt x) := by
        simp only [hGt]
        split_ifs with hc
        · rfl
        · have : X.Sgt x = q := by
            by_contra hne
            exact hc ⟨lt_of_le_of_ne hSgtx (Ne.symm hne), by linarith⟩
          rw [this, hGq]
      rw [e1, e2]
      simp only [hπ, hG]
      rw [← hp]; ring
    -- Claim B
    have hBc : ∀ x ∈ X.supp, x ∉ B → Gt (X.S x) - Gt (X.Sgt x) = 0 := by
      intro x hxs hxB
      have : ¬ (xi ≤ x ∧ x ≤ xj) := fun hc => hxB (Finset.mem_filter.2 ⟨hxs, hc⟩)
      rcases not_and_or.1 this with h1 | h1
      · push Not at h1
        have hge : s0 ≤ X.Sgt x := X.S_le_Sgt_of_lt h1
        have hge' : s0 ≤ X.S x := le_trans hge (X.Sgt_le_S x)
        simp only [hGt]
        rw [if_neg (fun hc => absurd hc.2 (not_lt.2 hge')),
          if_neg (fun hc => absurd hc.2 (not_lt.2 hge))]
        ring
      · push Not at h1
        have hle : X.S x ≤ q := X.S_le_Sgt_of_lt h1
        have hle' : X.Sgt x ≤ q := le_trans (X.Sgt_le_S x) hle
        simp only [hGt]
        rw [if_neg (fun hc => absurd hc.1 (not_lt.2 hle)),
          if_neg (fun hc => absurd hc.1 (not_lt.2 hle'))]
        ring
    -- Claim C
    have hC : ∑ x ∈ X.supp, (Gt (X.S x) - Gt (X.Sgt x)) * x ≤ 0 := by
      have hl := X.layer Gt id
      simp only [id] at hl
      rw [hl]
      have hG1 : Gt 1 = 0 := by
        simp only [hGt]; rw [if_neg]; intro hc; linarith [X.S_le_one xi, hc.2]
      have hG0 : Gt 0 = 0 := by
        simp only [hGt]; rw [if_neg]; intro hc; linarith [X.Sgt_nonneg xj, hc.1]
      rw [hG1, hG0, zero_mul, zero_mul, sub_zero, zero_add]
      apply Finset.sum_nonpos
      intro x hx
      have hxs := (Finset.mem_filter.1 hx).1
      apply mul_nonpos_of_nonpos_of_nonneg
      · simp only [hGt]
        split_ifs with hc
        · have hx1 : xi < x := by
            by_contra hc'; push Not at hc'
            have := X.S_antitone hc'
            linarith [hc.2]
          have hx2 : x ≤ xj := by
            by_contra hc'; push Not at hc'
            have := X.S_le_Sgt_of_lt hc'
            linarith [hc.1]
          have := hchord x hxs hx1 hx2
          simp only [hG]
          linarith
        · exact le_rfl
      · linarith [X.prev_le x]
    -- assemble
    have hsplit : ∑ x ∈ X.supp, (Gt (X.S x) - Gt (X.Sgt x)) * x =
        ∑ x ∈ B, (Gt (X.S x) - Gt (X.Sgt x)) * x := by
      rw [← Finset.sum_filter_add_sum_filter_not X.supp (fun x => xi ≤ x ∧ x ≤ xj), ← hB]
      have : ∑ x ∈ X.supp.filter (fun x => ¬ (xi ≤ x ∧ x ≤ xj)), (Gt (X.S x) - Gt (X.Sgt x)) * x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hx' := Finset.mem_filter.1 hx
        rw [hBc x hx'.1 (fun hc => hx'.2 (Finset.mem_filter.1 hc).2), zero_mul]
      rw [this, add_zero]
    have hPi0κ : Pi0 = κ * PB := by
      rw [hPi0eq, hPBeq, hκ]; field_simp
    have hmain : ∑ x ∈ B, π x * x ≤ κ * PBx := by
      have : ∑ x ∈ B, π x * x = ∑ x ∈ B, (Gt (X.S x) - Gt (X.Sgt x)) * x + κ * PBx := by
        rw [hPBx, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        rw [hA x hx]; ring
      rw [this, ← hsplit]
      linarith
    -- yhat = (Σ π x)/Pi0 ≤ κ PBx / Pi0 = PBx / PB
    have hyhat2 : yhat = (∑ x ∈ B, π x * x) / Pi0 := by
      rw [hyhat, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _; ring
    rw [hyhat2, hybar', div_le_div_iff₀ hPi0pos hPBpos]
    rw [← hPi0, hPi0κ]
    nlinarith [hmain, hPBpos]
  -- conclude
  have hu_mono : MonotoneOn u (Set.Icc a b) := hu.2.monotoneOn
  have h1 : u yhat ≤ u ybar :=
    hu_mono (hIab hyhat_mem) (hIab ⟨hlow.le, hupp.le⟩) hkey
  calc ∑ x ∈ B, (h (X.S x) - h (X.Sgt x)) * u x = ∑ x ∈ B, π x * u x := rfl
    _ = Pi0 * ∑ x ∈ B, (π x / Pi0) * u x := hsumeq
    _ ≤ Pi0 * u yhat := mul_le_mul_of_nonneg_left hJ hPi0pos.le
    _ ≤ Pi0 * u ybar := mul_le_mul_of_nonneg_left h1 hPi0pos.le
    _ = (∑ x ∈ B, (h (X.S x) - h (X.Sgt x))) * u ybar := rfl

end LPB1

namespace LPB1

/-! ## CREDIT Part B, Lemma 2.8 (pB:merge), part (ii): splitting -/

namespace Lottery
variable (X : Lottery)

/-- `X` with the value `x` split into `xm` (mass `wm`) and `xp` (mass `wp`), `wm + wp = p x`. -/
noncomputable def splitL (x xm xp wm wp : ℝ) (hx : x ∈ X.supp) (hm : xm ∉ X.supp.erase x)
    (hp : xp ∉ X.supp.erase x) (hne : xm ≠ xp) (hwm : 0 < wm) (hwp : 0 < wp)
    (hsum : wm + wp = X.p x) : Lottery where
  supp := insert xm (insert xp (X.supp.erase x))
  p := fun y => if y = xm then wm else if y = xp then wp else X.p y
  pos := by
    intro y hy
    rcases Finset.mem_insert.1 hy with h | h
    · rw [if_pos h]; exact hwm
    rcases Finset.mem_insert.1 h with h' | h'
    · rw [if_neg (fun hc => hne (hc.symm.trans h')), if_pos h']; exact hwp
    · have h1 : y ≠ xm := fun (hc : y = xm) => hm (hc ▸ h')
      have h2 : y ≠ xp := fun (hc : y = xp) => hp (hc ▸ h')
      rw [if_neg h1, if_neg h2]; exact X.pos y (Finset.mem_of_mem_erase h')
  total := by
    have hm' : xm ∉ insert xp (X.supp.erase x) := by
      rw [Finset.mem_insert, not_or]; exact ⟨hne, hm⟩
    rw [Finset.sum_insert hm', Finset.sum_insert hp, if_pos rfl, if_neg (Ne.symm hne), if_pos rfl]
    have : ∑ y ∈ X.supp.erase x, (if y = xm then wm else if y = xp then wp else X.p y) =
        ∑ y ∈ X.supp.erase x, X.p y := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [if_neg (fun (hc : y = xm) => hm (hc ▸ hy)), if_neg (fun (hc : y = xp) => hp (hc ▸ hy))]
    rw [this, ← add_assoc, hsum, Finset.add_sum_erase _ _ hx, X.total]

lemma splitL_sum (x xm xp wm wp : ℝ) (hx : x ∈ X.supp) (hm : xm ∉ X.supp.erase x)
    (hp : xp ∉ X.supp.erase x) (hne : xm ≠ xp) (hwm : 0 < wm) (hwp : 0 < wp)
    (hsum : wm + wp = X.p x) (g : ℝ → ℝ) :
    ∑ y ∈ (X.splitL x xm xp wm wp hx hm hp hne hwm hwp hsum).supp,
        (X.splitL x xm xp wm wp hx hm hp hne hwm hwp hsum).p y * g y =
      ∑ y ∈ X.supp, X.p y * g y - X.p x * g x + wm * g xm + wp * g xp := by
  show ∑ y ∈ insert xm (insert xp (X.supp.erase x)),
      (if y = xm then wm else if y = xp then wp else X.p y) * g y = _
  have hm' : xm ∉ insert xp (X.supp.erase x) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hne, hm⟩
  rw [Finset.sum_insert hm', Finset.sum_insert hp, if_pos rfl, if_neg (Ne.symm hne), if_pos rfl]
  have : ∑ y ∈ X.supp.erase x, (if y = xm then wm else if y = xp then wp else X.p y) * g y =
      ∑ y ∈ X.supp.erase x, X.p y * g y := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [if_neg (fun (hc : y = xm) => hm (hc ▸ hy)), if_neg (fun (hc : y = xp) => hp (hc ▸ hy))]
  rw [this, ← Finset.add_sum_erase _ _ hx]
  ring

lemma splitL_sum_filter (x xm xp wm wp : ℝ) (hx : x ∈ X.supp) (hm : xm ∉ X.supp.erase x)
    (hp : xp ∉ X.supp.erase x) (hne : xm ≠ xp) (hwm : 0 < wm) (hwp : 0 < wp)
    (hsum : wm + wp = X.p x) (P : ℝ → Prop) [DecidablePred P] :
    ∑ y ∈ (X.splitL x xm xp wm wp hx hm hp hne hwm hwp hsum).supp.filter P,
        (X.splitL x xm xp wm wp hx hm hp hne hwm hwp hsum).p y =
      ∑ y ∈ X.supp.filter P, X.p y - (if P x then X.p x else 0) + (if P xm then wm else 0) +
        (if P xp then wp else 0) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have := X.splitL_sum x xm xp wm wp hx hm hp hne hwm hwp hsum (fun y => if P y then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [this]

end Lottery

/-- First-order step of Lemma 2.8(ii): with `u'(x) = d > 0` and `B(1-ϑ) - Aϑ > 0`, the change
`A(u(x - ϑδ) - u(x)) + B(u(x + (1-ϑ)δ) - u(x))` is positive for all small `δ > 0`. -/
lemma first_order_pos (u : ℝ → ℝ) (x d A B ϑ : ℝ) (hd : HasDerivAt u d x) (hd0 : 0 < d)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hc : 0 < B * (1 - ϑ) - A * ϑ) :
    ∃ ρ > 0, ∀ δ, 0 < δ → δ < ρ →
      0 < A * (u (x - ϑ * δ) - u x) + B * (u (x + (1 - ϑ) * δ) - u x) := by
  set c := B * (1 - ϑ) - A * ϑ with hcdef
  set ε := d * c / (2 * (|A| + |B| + 1)) with hε
  have hε0 : 0 < ε := div_pos (mul_pos hd0 hc) (by positivity)
  have hlo := (hasDerivAt_iff_isLittleO_nhds_zero.1 hd).def hε0
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.eventually_nhds_iff.1 hlo
  refine ⟨ρ, hρ0, ?_⟩
  intro δ hδ0 hδρ
  have hb1 := hρ (show dist (-(ϑ * δ)) 0 < ρ by
    rw [dist_zero_right, norm_neg, Real.norm_eq_abs, abs_of_pos (mul_pos hϑ0 hδ0)]; nlinarith)
  have hb2 := hρ (show dist ((1 - ϑ) * δ) 0 < ρ by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith) hδ0)]; nlinarith)
  simp only [Real.norm_eq_abs, smul_eq_mul] at hb1 hb2
  rw [show x + -(ϑ * δ) = x - ϑ * δ by ring] at hb1
  rw [abs_neg, abs_of_pos (mul_pos hϑ0 hδ0)] at hb1
  rw [abs_of_pos (mul_pos (by linarith : (0:ℝ) < 1 - ϑ) hδ0)] at hb2
  set r₁ := u (x - ϑ * δ) - u x - -(ϑ * δ) * d
  set r₂ := u (x + (1 - ϑ) * δ) - u x - (1 - ϑ) * δ * d
  have e1 : A * (u (x - ϑ * δ) - u x) + B * (u (x + (1 - ϑ) * δ) - u x) =
      δ * d * c + (A * r₁ + B * r₂) := by
    simp only [r₁, r₂, hcdef]; ring
  have hAr : |A * r₁| ≤ |A| * (ε * (ϑ * δ)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
  have hBr : |B * r₂| ≤ |B| * (ε * ((1 - ϑ) * δ)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)
  have hsmall : |A| * (ε * (ϑ * δ)) + |B| * (ε * ((1 - ϑ) * δ)) ≤ ε * δ * (|A| + |B|) := by
    have h1 : |A| * (ε * (ϑ * δ)) ≤ |A| * (ε * δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hδ0.le hϑ1.le) hε0.le) (abs_nonneg _)
    have h2 : |B| * (ε * ((1 - ϑ) * δ)) ≤ |B| * (ε * δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hδ0.le (by linarith)) hε0.le) (abs_nonneg _)
    linarith
  have hεbound : ε * (|A| + |B|) < d * c := by
    rw [hε]
    have hpos : 0 < 2 * (|A| + |B| + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    have := mul_pos hd0 hc
    nlinarith [abs_nonneg A, abs_nonneg B]
  have hr : -(A * r₁ + B * r₂) ≤ ε * δ * (|A| + |B|) := by
    have := neg_abs_le (A * r₁); have := neg_abs_le (B * r₂); linarith
  rw [e1]
  have : ε * δ * (|A| + |B|) < δ * d * c := by
    have := mul_lt_mul_of_pos_left hεbound hδ0; linarith
  linarith

/-- Lottery part of Lemma 2.8(ii): the split lottery and its gap change. -/
lemma split_construct (a b : ℝ) (u h : ℝ → ℝ) (X : Lottery) (hX : X.InI a b) (x : ℝ)
    (hx : x ∈ X.supp) (ϑ δ L R : ℝ) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (hδ0 : 0 < δ)
    (haL : a ≤ L) (hRb : R ≤ b) (hLmax : ∀ w ∈ X.supp, w < x → w ≤ L)
    (hRmin : ∀ w ∈ X.supp, x < w → R ≤ w) (hLxm : L < x - ϑ * δ) (hxpR : x + (1 - ϑ) * δ < R) :
    ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ Y.supp.card = X.supp.card + 1 ∧
      V u h Y - V u h X =
        (h (X.S x) - h (X.Sgt x + ϑ * X.p x)) * (u (x - ϑ * δ) - u x) +
        (h (X.Sgt x + ϑ * X.p x) - h (X.Sgt x)) * (u (x + (1 - ϑ) * δ) - u x) := by
  classical
  set p := X.p x with hpdef
  have hp0 : 0 < p := X.pos x hx
  set xm := x - ϑ * δ with hxm
  set xp := x + (1 - ϑ) * δ with hxp
  have hxmx : xm < x := by rw [hxm]; nlinarith
  have hxxp : x < xp := by rw [hxp]; nlinarith
  have hgapw : ∀ w ∈ X.supp, w ≠ x → w < xm ∨ xp < w := by
    intro w hw hwx
    rcases lt_or_gt_of_ne hwx with h1 | h1
    · left; exact lt_of_le_of_lt (hLmax w hw h1) hLxm
    · right; exact lt_of_lt_of_le hxpR (hRmin w hw h1)
  have hm : xm ∉ X.supp.erase x := by
    intro hc'
    rcases hgapw xm (Finset.mem_of_mem_erase hc') (Finset.ne_of_mem_erase hc') with h1 | h1
    · exact lt_irrefl _ h1
    · linarith
  have hpn : xp ∉ X.supp.erase x := by
    intro hc'
    rcases hgapw xp (Finset.mem_of_mem_erase hc') (Finset.ne_of_mem_erase hc') with h1 | h1
    · linarith
    · exact lt_irrefl _ h1
  have hne : xm ≠ xp := by linarith
  have hwm : 0 < (1 - ϑ) * p := mul_pos (by linarith) hp0
  have hwp : 0 < ϑ * p := mul_pos hϑ0 hp0
  have hsum : (1 - ϑ) * p + ϑ * p = X.p x := by ring
  set Y := X.splitL x xm xp ((1 - ϑ) * p) (ϑ * p) hx hm hpn hne hwm hwp hsum with hYdef
  have hYsupp : Y.supp = insert xm (insert xp (X.supp.erase x)) := rfl
  have hSY : ∀ t, Y.S t = X.S t - (if t ≤ x then p else 0) + (if t ≤ xm then (1 - ϑ) * p else 0) +
      (if t ≤ xp then ϑ * p else 0) := fun t =>
    X.splitL_sum_filter x xm xp _ _ hx hm hpn hne hwm hwp hsum (fun y => t ≤ y)
  have hSgtY : ∀ t, Y.Sgt t = X.Sgt t - (if t < x then p else 0) +
      (if t < xm then (1 - ϑ) * p else 0) + (if t < xp then ϑ * p else 0) := fun t =>
    X.splitL_sum_filter x xm xp _ _ hx hm hpn hne hwm hwp hsum (fun y => t < y)
  have hpS : X.S x - X.Sgt x = p := X.S_sub_Sgt hx
  have hgapS : X.S xm = X.S x := by
    unfold Lottery.S; congr 1; ext w; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, h1⟩
      refine ⟨hw, ?_⟩
      by_contra h2; push Not at h2
      rcases hgapw w hw h2.ne with h3 | h3 <;> linarith
    · rintro ⟨hw, h1⟩; exact ⟨hw, by linarith⟩
  have hgapSgt : X.Sgt xm = X.S x := by
    unfold Lottery.S Lottery.Sgt; congr 1; ext w; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, h1⟩
      refine ⟨hw, ?_⟩
      by_contra h2; push Not at h2
      rcases hgapw w hw h2.ne with h3 | h3 <;> linarith
    · rintro ⟨hw, h1⟩; exact ⟨hw, by linarith⟩
  have hgapS' : X.S xp = X.Sgt x := by
    unfold Lottery.S Lottery.Sgt; congr 1; ext w; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, h1⟩; exact ⟨hw, by linarith⟩
    · rintro ⟨hw, h1⟩
      refine ⟨hw, ?_⟩
      rcases hgapw w hw h1.ne' with h3 | h3 <;> linarith
  have hgapSgt' : X.Sgt xp = X.Sgt x := by
    unfold Lottery.Sgt; congr 1; ext w; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hw, h1⟩; exact ⟨hw, by linarith⟩
    · rintro ⟨hw, h1⟩
      refine ⟨hw, ?_⟩
      rcases hgapw w hw h1.ne' with h3 | h3 <;> linarith
  have hY1 : Y.S xm = X.S x := by
    rw [hSY, if_pos hxmx.le, if_pos le_rfl, if_pos (by linarith), hgapS]; ring
  have hY2 : Y.Sgt xm = X.Sgt x + ϑ * p := by
    rw [hSgtY, if_pos hxmx, if_neg (lt_irrefl _), if_pos (by linarith), hgapSgt]
    linarith
  have hY3 : Y.S xp = X.Sgt x + ϑ * p := by
    rw [hSY, if_neg (not_le.2 hxxp), if_neg (by linarith), if_pos le_rfl, hgapS']; ring
  have hY4 : Y.Sgt xp = X.Sgt x := by
    rw [hSgtY, if_neg (by linarith), if_neg (by linarith), if_neg (lt_irrefl _), hgapSgt']; ring
  have hYo : ∀ w ∈ X.supp.erase x, Y.S w = X.S w ∧ Y.Sgt w = X.Sgt w := by
    intro w hw
    have hw' := Finset.mem_of_mem_erase hw
    rcases hgapw w hw' (Finset.ne_of_mem_erase hw) with h1 | h1
    · rw [hSY, hSgtY, if_pos (by linarith), if_pos (by linarith), if_pos (by linarith),
        if_pos (by linarith), if_pos (by linarith), if_pos (by linarith)]
      constructor <;> ring
    · rw [hSY, hSgtY, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
        if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      constructor <;> ring
  have hm' : xm ∉ insert xp (X.supp.erase x) := by
    rw [Finset.mem_insert, not_or]; exact ⟨hne, hm⟩
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hYsupp] at hy
    have hLa := haL; have hRb' := hRb
    rcases Finset.mem_insert.1 hy with h1 | h1
    · rw [h1]; exact ⟨by linarith, by linarith⟩
    rcases Finset.mem_insert.1 h1 with h2 | h2
    · rw [h2]; exact ⟨by linarith, by linarith⟩
    · exact hX y (Finset.mem_of_mem_erase h2)
  · unfold Lottery.mean
    have hs := X.splitL_sum x xm xp _ _ hx hm hpn hne hwm hwp hsum id
    simp only [id] at hs
    refine hs.trans ?_
    simp only [hxm, hxp]
    ring
  · rw [hYsupp, Finset.card_insert_of_notMem hm', Finset.card_insert_of_notMem hpn,
      Finset.card_erase_of_mem hx]
    have := Finset.card_pos.2 ⟨x, hx⟩
    omega
  · unfold V
    rw [hYsupp, Finset.sum_insert hm', Finset.sum_insert hpn, ← Finset.add_sum_erase _ _ hx]
    have : ∑ w ∈ X.supp.erase x, (h (Y.S w) - h (Y.Sgt w)) * u w =
        ∑ w ∈ X.supp.erase x, (h (X.S w) - h (X.Sgt w)) * u w := by
      apply Finset.sum_congr rfl
      intro w hw; rw [(hYo w hw).1, (hYo w hw).2]
    rw [this, hY1, hY2, hY3, hY4]
    ring

/-- **Lemma 2.8 (ii) (splitting).**  If `a < x < b` is a value of `X`, `u` has a derivative
`u'(x) > 0`, and `h` is strictly above its chord on `[S_{i+1}, S_i] = [P(X>x), P(X≥x)]` at some
`s' ∈ (S_{i+1}, S_i)`, then splitting `x` into two values gives a lottery in `I` with the same
mean, one more value, and strictly larger gap. -/
theorem split_lemma (a b : ℝ) (u h : ℝ → ℝ) (X : Lottery) (hX : X.InI a b) (x : ℝ)
    (hx : x ∈ X.supp) (hax : a < x) (hxb : x < b) (d : ℝ) (hd : HasDerivAt u d x) (hd0 : 0 < d)
    (s' : ℝ) (hs1 : X.Sgt x < s') (hs2 : s' < X.S x)
    (habove : h (X.Sgt x) + (h (X.S x) - h (X.Sgt x)) / (X.S x - X.Sgt x) * (s' - X.Sgt x) < h s') :
    ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ Y.supp.card = X.supp.card + 1 ∧
      gap u h X < gap u h Y := by
  set p := X.p x with hpdef
  have hp0 : 0 < p := X.pos x hx
  have hpS : X.S x - X.Sgt x = p := X.S_sub_Sgt hx
  set ϑ := (s' - X.Sgt x) / p with hϑ
  have hϑ0 : 0 < ϑ := div_pos (by linarith) hp0
  have hϑ1 : ϑ < 1 := by rw [hϑ, div_lt_one hp0]; linarith
  have hs'eq : X.Sgt x + ϑ * p = s' := by rw [hϑ]; field_simp; ring
  have hcpos : 0 < (h s' - h (X.Sgt x)) * (1 - ϑ) - (h (X.S x) - h s') * ϑ := by
    have e : (h (X.S x) - h (X.Sgt x)) / (X.S x - X.Sgt x) * (s' - X.Sgt x) =
        (h (X.S x) - h (X.Sgt x)) * ϑ := by
      rw [hpS, hϑ]; ring
    rw [e] at habove
    nlinarith
  obtain ⟨ρ, hρ0, hρ⟩ := first_order_pos u x d (h (X.S x) - h s') (h s' - h (X.Sgt x)) ϑ hd hd0
    hϑ0 hϑ1 hcpos
  obtain ⟨L, hLx, haL, hLmax, -⟩ := X.exists_left_nbr x a hax
  obtain ⟨R, hxR, hRb, hRmin, -⟩ := X.exists_right_nbr x b hxb
  set δ := min (ρ / 2) (min ((x - L) / 2) ((R - x) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδL : δ ≤ (x - L) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδR : δ ≤ (R - x) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hLxm : L < x - ϑ * δ := by
    have : ϑ * δ < δ := by nlinarith
    linarith
  have hxpR : x + (1 - ϑ) * δ < R := by
    have : (1 - ϑ) * δ < δ := by nlinarith
    linarith
  obtain ⟨Y, hY, hmY, hcY, hVY⟩ := split_construct a b u h X hX x hx ϑ δ L R hϑ0 hϑ1 hδ0 haL hRb
    hLmax hRmin hLxm hxpR
  refine ⟨Y, hY, hmY, hcY, ?_⟩
  have := hρ δ hδ0 hδρ
  rw [hs'eq] at hVY
  unfold gap
  rw [hmY]
  linarith

end LPB1

namespace LPB1

/-! ## CREDIT Part B, Theorem 2.7 (pB:A): at most one free value in the convex regions -/

/-- Convexity is kept under an affine change of variable. -/
lemma convexOn_comp_affine {u : ℝ → ℝ} {s D : Set ℝ} (hu : ConvexOn ℝ s u) (hD : Convex ℝ D)
    (c k : ℝ) (hmaps : ∀ t ∈ D, c + k * t ∈ s) : ConvexOn ℝ D (fun t => u (c + k * t)) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  have := hu.2 (hmaps x hx) (hmaps y hy) ha hb hab
  simp only [smul_eq_mul] at this ⊢
  have e : c + k * (a * x + b * y) = a * (c + k * x) + b * (c + k * y) := by
    linear_combination (-c) * hab
  rw [e]; exact this

lemma concaveOn_comp_affine {u : ℝ → ℝ} {s D : Set ℝ} (hu : ConcaveOn ℝ s u) (hD : Convex ℝ D)
    (c k : ℝ) (hmaps : ∀ t ∈ D, c + k * t ∈ s) : ConcaveOn ℝ D (fun t => u (c + k * t)) := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  have := hu.2 (hmaps x hx) (hmaps y hy) ha hb hab
  simp only [smul_eq_mul] at this ⊢
  have e : c + k * (a * x + b * y) = a * (c + k * x) + b * (c + k * y) := by
    linear_combination (-c) * hab
  rw [e]; exact this

lemma convexOn_lincomb {g₁ g₂ : ℝ → ℝ} {D : Set ℝ} (h₁ : ConvexOn ℝ D g₁) (h₂ : ConvexOn ℝ D g₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) : ConvexOn ℝ D (fun t => c₁ * g₁ t + c₂ * g₂ t) := by
  refine ⟨h₁.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have e1 := h₁.2 hx hy ha hb hab
  have e2 := h₂.2 hx hy ha hb hab
  simp only [smul_eq_mul] at e1 e2 ⊢
  have := mul_le_mul_of_nonneg_left e1 hc₁
  have := mul_le_mul_of_nonneg_left e2 hc₂
  nlinarith

/-- A sum in which only the terms at `z₁ ≠ z₂` change. -/
lemma sum_two_change (s : Finset ℝ) {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ s) (hz₂ : z₂ ∈ s) (hne : z₁ ≠ z₂)
    (w g f : ℝ → ℝ) (hf : ∀ x ∈ s, x ≠ z₁ → x ≠ z₂ → f x = x) :
    ∑ x ∈ s, w x * g (f x) =
      ∑ x ∈ s, w x * g x + w z₁ * (g (f z₁) - g z₁) + w z₂ * (g (f z₂) - g z₂) := by
  have h : ∑ x ∈ s, (w x * g (f x) - w x * g x) =
      (w z₁ * g (f z₁) - w z₁ * g z₁) + (w z₂ * g (f z₂) - w z₂ * g z₂) := by
    apply Finset.sum_eq_add_of_mem z₁ z₂ hz₁ hz₂ hne
    intro c hc hc'
    rw [hf c hc hc'.1 hc'.2]; ring
  rw [Finset.sum_sub_distrib] at h
  linarith


/-- The map moving `z₁ ↦ c₁`, `z₂ ↦ c₂` and fixing everything else. -/
noncomputable def moveF (z₁ z₂ c₁ c₂ : ℝ) : ℝ → ℝ :=
  fun x => if x = z₁ then c₁ else if x = z₂ then c₂ else x

lemma moveF_z₁ (z₁ z₂ c₁ c₂ : ℝ) : moveF z₁ z₂ c₁ c₂ z₁ = c₁ := by simp [moveF]
lemma moveF_z₂ {z₁ z₂ : ℝ} (h : z₁ ≠ z₂) (c₁ c₂ : ℝ) : moveF z₁ z₂ c₁ c₂ z₂ = c₂ := by
  simp [moveF, Ne.symm h]
lemma moveF_other {z₁ z₂ x : ℝ} (h₁ : x ≠ z₁) (h₂ : x ≠ z₂) (c₁ c₂ : ℝ) :
    moveF z₁ z₂ c₁ c₂ x = x := by simp [moveF, h₁, h₂]

section CoreA

variable {ι : Type*} (α β : ι → ℝ)

/-- Union of the open convex regions. -/
def Ounion : Set ℝ := ⋃ l, Set.Ioo (α l) (β l)

/-- Counting: if `f` fixes the support outside `{z₁, z₂}` (both in `O`), and the image of some
`z ∈ {z₁,z₂}` leaves `O` or coincides with the image of another value, then the number of values
in `O` drops. -/
lemma count_drop (O : Set ℝ) [DecidablePred (· ∈ O)] (s : Finset ℝ) (f : ℝ → ℝ) {z₁ z₂ z : ℝ}
    (hz₁ : z₁ ∈ s) (hz₂ : z₂ ∈ s) (hO₁ : z₁ ∈ O) (hO₂ : z₂ ∈ O) (hz : z = z₁ ∨ z = z₂)
    (hfix : ∀ x ∈ s, x ≠ z₁ → x ≠ z₂ → f x = x)
    (hcase : f z ∉ O ∨ ∃ w ∈ s, w ≠ z ∧ f w = f z) :
    ((s.image f).filter (· ∈ O)).card < (s.filter (· ∈ O)).card := by
  classical
  set A := s.filter (· ∈ O)
  have hzA : z ∈ A := by
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.2 ⟨hz₁, hO₁⟩
    · exact Finset.mem_filter.2 ⟨hz₂, hO₂⟩
  have hsub : (s.image f).filter (· ∈ O) ⊆ (A.erase z).image f := by
    intro y hy
    rw [Finset.mem_filter, Finset.mem_image] at hy
    obtain ⟨⟨x, hx, rfl⟩, hyO⟩ := hy
    have hxO : x ∈ O := by
      by_contra hxO
      have h1 : x ≠ z₁ := fun h => hxO (h ▸ hO₁)
      have h2 : x ≠ z₂ := fun h => hxO (h ▸ hO₂)
      rw [hfix x hx h1 h2] at hyO
      exact hxO hyO
    by_cases hxz : x = z
    · subst hxz
      rcases hcase with hc | ⟨w, hw, hwz, hfw⟩
      · exact absurd hyO hc
      · have hwO : w ∈ O := by
          by_contra hwO
          have h1 : w ≠ z₁ := fun h => hwO (h ▸ hO₁)
          have h2 : w ≠ z₂ := fun h => hwO (h ▸ hO₂)
          rw [hfix w hw h1 h2] at hfw
          exact hwO (hfw ▸ hyO)
        exact Finset.mem_image.2 ⟨w, Finset.mem_erase.2 ⟨hwz, Finset.mem_filter.2 ⟨hw, hwO⟩⟩, hfw⟩
    · exact Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨hxz, Finset.mem_filter.2 ⟨hx, hxO⟩⟩, rfl⟩
  calc ((s.image f).filter (· ∈ O)).card ≤ ((A.erase z).image f).card := Finset.card_le_card hsub
    _ ≤ (A.erase z).card := Finset.card_image_le
    _ < A.card := Finset.card_erase_lt_of_mem hzA

open Classical in
/-- **Pair move** (the step of the proof of Theorem 2.7(a)): two values `z₁ < z₂` in open convex
regions can be moved, keeping the mean, without lowering the gap, so that the number of values in
`O` drops. -/
lemma pair_move (a b : ℝ) (u h : ℝ → ℝ) (hw : IsWeighting h)
    (hconv : ∀ l, ConvexOn ℝ (Set.Icc (α l) (β l)) u)
    (hend : ∀ l m, α l ∉ Set.Ioo (α m) (β m) ∧ β l ∉ Set.Ioo (α m) (β m))
    (hab : ∀ l, a ≤ α l ∧ β l ≤ b)
    (X : Lottery) (hX : X.InI a b) (z₁ z₂ : ℝ) (hz₁ : z₁ ∈ X.supp) (hz₂ : z₂ ∈ X.supp)
    (h12 : z₁ < z₂) (hO₁ : z₁ ∈ Ounion α β) (hO₂ : z₂ ∈ Ounion α β) :
    ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
      Y.supp.card ≤ X.supp.card ∧
      (Y.supp.filter (· ∈ Ounion α β)).card < (X.supp.filter (· ∈ Ounion α β)).card ∧
      (∀ y ∈ Y.supp, y ∉ Ounion α β → y ∈ X.supp ∨ ∃ l, y = α l ∨ y = β l) := by
  classical
  obtain ⟨l₁, hl₁⟩ := Set.mem_iUnion.1 hO₁
  obtain ⟨l₂, hl₂⟩ := Set.mem_iUnion.1 hO₂
  have hne : z₁ ≠ z₂ := h12.ne
  set p₁ := X.p z₁ with hp₁def
  set p₂ := X.p z₂ with hp₂def
  have hp₁ : 0 < p₁ := X.pos z₁ hz₁
  have hp₂ : 0 < p₂ := X.pos z₂ hz₂
  set π : ℝ → ℝ := fun x => h (X.S x) - h (X.Sgt x) with hπ
  have hπ₁ : 0 ≤ π z₁ := sub_nonneg.2 (hw.1 (X.Sgt_mem z₁) (X.S_mem z₁) (X.Sgt_le_S z₁))
  have hπ₂ : 0 ≤ π z₂ := sub_nonneg.2 (hw.1 (X.Sgt_mem z₂) (X.S_mem z₂) (X.Sgt_le_S z₂))
  obtain ⟨R₁, hzR₁, hR₁β, hR₁min, hR₁c⟩ := X.exists_right_nbr z₁ (β l₁) hl₁.2
  obtain ⟨L₁, hL₁z, hL₁α, hL₁max, hL₁c⟩ := X.exists_left_nbr z₁ (α l₁) hl₁.1
  obtain ⟨R₂, hzR₂, hR₂β, hR₂min, hR₂c⟩ := X.exists_right_nbr z₂ (β l₂) hl₂.2
  obtain ⟨L₂, hL₂z, hL₂α, hL₂max, hL₂c⟩ := X.exists_left_nbr z₂ (α l₂) hl₂.1
  -- the feasible interval of the parameter
  set e₁ := (R₁ - z₁) / p₂ with he₁def
  set e₂ := (z₂ - L₂) / p₁ with he₂def
  set e₃ := (z₂ - z₁) / (p₁ + p₂) with he₃def
  set d₁ := (L₁ - z₁) / p₂ with hd₁def
  set d₂ := (z₂ - R₂) / p₁ with hd₂def
  set tp := min (min e₁ e₂) e₃ with htp
  set tm := max d₁ d₂ with htm
  have he₁ : 0 < e₁ := div_pos (by linarith) hp₂
  have he₂ : 0 < e₂ := div_pos (by linarith) hp₁
  have he₃ : 0 < e₃ := div_pos (by linarith) (by linarith)
  have hd₁ : d₁ < 0 := div_neg_of_neg_of_pos (by linarith) hp₂
  have hd₂ : d₂ < 0 := div_neg_of_neg_of_pos (by linarith) hp₁
  have htp_pos : 0 < tp := lt_min (lt_min he₁ he₂) he₃
  have htm_neg : tm < 0 := max_lt hd₁ hd₂
  -- feasibility of every parameter in [tm, tp]
  have feas : ∀ t, tm ≤ t → t ≤ tp →
      L₁ ≤ z₁ + p₂ * t ∧ z₁ + p₂ * t ≤ R₁ ∧ L₂ ≤ z₂ - p₁ * t ∧ z₂ - p₁ * t ≤ R₂ ∧
      z₁ + p₂ * t ≤ z₂ - p₁ * t := by
    intro t h1 h2
    have t1 : t ≤ e₁ := le_trans h2 (le_trans (min_le_left _ _) (min_le_left _ _))
    have t2 : t ≤ e₂ := le_trans h2 (le_trans (min_le_left _ _) (min_le_right _ _))
    have t3 : t ≤ e₃ := le_trans h2 (min_le_right _ _)
    have s1 : d₁ ≤ t := le_trans (le_max_left _ _) h1
    have s2 : d₂ ≤ t := le_trans (le_max_right _ _) h1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := (div_le_iff₀ hp₂).1 s1; linarith
    · have := (le_div_iff₀ hp₂).1 t1; linarith
    · have := (le_div_iff₀ hp₁).1 t2; linarith
    · have := (div_le_iff₀ hp₁).1 s2; linarith
    · have := (le_div_iff₀ (by linarith : (0:ℝ) < p₁ + p₂)).1 t3; nlinarith
  -- the moved lottery for parameter t
  set F : ℝ → ℝ → ℝ := fun t => moveF z₁ z₂ (z₁ + p₂ * t) (z₂ - p₁ * t) with hF
  have hFz₁ : ∀ t, F t z₁ = z₁ + p₂ * t := fun t => moveF_z₁ _ _ _ _
  have hFz₂ : ∀ t, F t z₂ = z₂ - p₁ * t := fun t => moveF_z₂ hne _ _
  have hFo : ∀ t, ∀ x ∈ X.supp, x ≠ z₁ → x ≠ z₂ → F t x = x :=
    fun t x _ h1 h2 => moveF_other h1 h2 _ _
  have hmono : ∀ t, tm ≤ t → t ≤ tp → MonotoneOn (F t) X.supp := by
    intro t h1 h2 x hx y hy hxy
    obtain ⟨f1, f2, f3, f4, f5⟩ := feas t h1 h2
    by_cases hx1 : x = z₁
    · subst hx1
      rw [hFz₁]
      by_cases hy1 : y = x
      · rw [hy1, hFz₁]
      by_cases hy2 : y = z₂
      · rw [hy2, hFz₂]; exact f5
      rw [hFo t y hy hy1 hy2]
      exact le_trans f2 (hR₁min y hy (lt_of_le_of_ne hxy (Ne.symm hy1)))
    by_cases hx2 : x = z₂
    · subst hx2
      rw [hFz₂]
      by_cases hy1 : y = z₁
      · exact absurd (hy1 ▸ hxy) (not_le.2 h12)
      by_cases hy2 : y = x
      · rw [hy2, hFz₂]
      rw [hFo t y hy hy1 hy2]
      exact le_trans f4 (hR₂min y hy (lt_of_le_of_ne hxy (Ne.symm hy2)))
    rw [hFo t x hx hx1 hx2]
    by_cases hy1 : y = z₁
    · subst hy1; rw [hFz₁]
      exact le_trans (hL₁max x hx (lt_of_le_of_ne hxy hx1)) f1
    by_cases hy2 : y = z₂
    · subst hy2; rw [hFz₂]
      exact le_trans (hL₂max x hx (lt_of_le_of_ne hxy hx2)) f3
    rw [hFo t y hy hy1 hy2]; exact hxy
  have hmem₁ : ∀ t, tm ≤ t → t ≤ tp → z₁ + p₂ * t ∈ Set.Icc (α l₁) (β l₁) := by
    intro t h1 h2
    obtain ⟨f1, f2, -, -, -⟩ := feas t h1 h2
    exact ⟨le_trans hL₁α f1, le_trans f2 hR₁β⟩
  have hmem₂ : ∀ t, tm ≤ t → t ≤ tp → z₂ - p₁ * t ∈ Set.Icc (α l₂) (β l₂) := by
    intro t h1 h2
    obtain ⟨-, -, f3, f4, -⟩ := feas t h1 h2
    exact ⟨le_trans hL₂α f3, le_trans f4 hR₂β⟩
  -- φ and its convexity
  set φ : ℝ → ℝ := fun t => π z₁ * u (z₁ + p₂ * t) + π z₂ * u (z₂ + (-p₁) * t) with hφ
  have hφconv : ConvexOn ℝ (Set.Icc tm tp) φ := by
    apply convexOn_lincomb _ _ hπ₁ hπ₂
    · exact convexOn_comp_affine (hconv l₁) (convex_Icc _ _) z₁ p₂ (fun t ht => hmem₁ t ht.1 ht.2)
    · apply convexOn_comp_affine (hconv l₂) (convex_Icc _ _) z₂ (-p₁)
      intro t ht
      have := hmem₂ t ht.1 ht.2
      rwa [show z₂ + -p₁ * t = z₂ - p₁ * t by ring]
  have hφ0 : φ 0 ≤ max (φ tm) (φ tp) := by
    apply hφconv.le_on_segment ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    rw [segment_eq_Icc (by linarith)]
    exact ⟨htm_neg.le, htp_pos.le⟩
  -- the properties of the moved lottery
  have hmove : ∀ t, tm ≤ t → t ≤ tp →
      (X.map (F t)).InI a b ∧ (X.map (F t)).mean = X.mean ∧
      gap u h (X.map (F t)) = gap u h X + (φ t - φ 0) ∧
      (X.map (F t)).supp.card ≤ X.supp.card ∧
      (∀ y ∈ (X.map (F t)).supp, y ∉ Ounion α β → y ∈ X.supp ∨ ∃ l, y = α l ∨ y = β l) := by
    intro t h1 h2
    have hmean : (X.map (F t)).mean = X.mean := by
      rw [X.map_mean]
      have := sum_two_change X.supp hz₁ hz₂ hne X.p id (F t) (hFo t)
      simp only [id] at this
      rw [this, hFz₁, hFz₂]
      unfold Lottery.mean
      ring
    refine ⟨?_, hmean, ?_, X.map_card_le _, ?_⟩
    · apply X.map_InI
      intro x hx
      by_cases hx1 : x = z₁
      · subst hx1; rw [hFz₁]
        have := hmem₁ t h1 h2
        exact ⟨le_trans (hab l₁).1 this.1, le_trans this.2 (hab l₁).2⟩
      by_cases hx2 : x = z₂
      · subst hx2; rw [hFz₂]
        have := hmem₂ t h1 h2
        exact ⟨le_trans (hab l₂).1 this.1, le_trans this.2 (hab l₂).2⟩
      rw [hFo t x hx hx1 hx2]; exact hX x hx
    · unfold gap
      rw [hmean, X.V_map u h (F t) (hmono t h1 h2)]
      have := sum_two_change X.supp hz₁ hz₂ hne π u (F t) (hFo t)
      simp only [hπ] at this
      rw [this, hFz₁, hFz₂]
      unfold V
      simp only [hφ, hπ]
      ring_nf
    · intro y hy hyO
      rw [Lottery.map_supp, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      by_cases hx1 : x = z₁
      · subst hx1
        right
        rw [hFz₁] at hyO ⊢
        have hm := hmem₁ t h1 h2
        refine ⟨l₁, ?_⟩
        by_contra hc
        push Not at hc
        exact hyO (Set.mem_iUnion.2 ⟨l₁, lt_of_le_of_ne hm.1 (Ne.symm hc.1),
          lt_of_le_of_ne hm.2 hc.2⟩)
      by_cases hx2 : x = z₂
      · subst hx2
        right
        rw [hFz₂] at hyO ⊢
        have hm := hmem₂ t h1 h2
        refine ⟨l₂, ?_⟩
        by_contra hc
        push Not at hc
        exact hyO (Set.mem_iUnion.2 ⟨l₂, lt_of_le_of_ne hm.1 (Ne.symm hc.1),
          lt_of_le_of_ne hm.2 hc.2⟩)
      left; rw [hFo t x hx hx1 hx2]; exact hx
  -- endpoints: no endpoint of a region is in O
  have hαO : ∀ l, α l ∉ Ounion α β := fun l hc => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hc; exact (hend l m).1 hm
  have hβO : ∀ l, β l ∉ Ounion α β := fun l hc => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hc; exact (hend l m).2 hm
  -- the count drops at both end points
  have hdrop : ∀ t, (t = tp ∨ t = tm) →
      ((X.supp.image (F t)).filter (· ∈ Ounion α β)).card <
        (X.supp.filter (· ∈ Ounion α β)).card := by
    intro t ht
    have h1 : tm ≤ t := by rcases ht with rfl | rfl <;> linarith
    have h2 : t ≤ tp := by rcases ht with rfl | rfl <;> linarith
    obtain ⟨-, -, -, -, f5⟩ := feas t h1 h2
    rcases ht with rfl | rfl
    · -- upper end point
      rcases min_choice (min e₁ e₂) e₃ with hmin | hmin <;> rw [← htp] at hmin
      · rcases min_choice e₁ e₂ with hmin' | hmin' <;> rw [hmin'] at hmin
        · -- z₁ reaches R₁
          have hpos : z₁ + p₂ * tp = R₁ := by
            rw [hmin, he₁def]; field_simp; ring
          apply count_drop _ X.supp (F tp) hz₁ hz₂ hO₁ hO₂ (Or.inl rfl) (hFo tp)
          rw [hFz₁, hpos]
          rcases hR₁c with hc | hc
          · left; rw [hc]; exact hβO l₁
          · right
            have hR₁z₂ : R₁ ≠ z₂ := by
              intro hc'; rw [← hpos] at hc'
              have : z₂ - p₁ * tp < z₂ := by nlinarith
              linarith
            exact ⟨R₁, hc, hzR₁.ne', hFo tp R₁ hc hzR₁.ne' hR₁z₂⟩
        · -- z₂ reaches L₂
          have hpos : z₂ - p₁ * tp = L₂ := by
            rw [hmin, he₂def]; field_simp; ring
          apply count_drop _ X.supp (F tp) hz₁ hz₂ hO₁ hO₂ (Or.inr rfl) (hFo tp)
          rw [hFz₂, hpos]
          rcases hL₂c with hc | hc
          · left; rw [hc]; exact hαO l₂
          · right
            have hL₂z₁ : L₂ ≠ z₁ := by
              intro hc'; rw [← hpos] at hc'
              have : z₁ < z₁ + p₂ * tp := by nlinarith
              linarith
            exact ⟨L₂, hc, hL₂z.ne, hFo tp L₂ hc hL₂z₁ hL₂z.ne⟩
      · -- collision
        have hpos : z₁ + p₂ * tp = z₂ - p₁ * tp := by
          rw [hmin, he₃def]; field_simp; ring
        apply count_drop _ X.supp (F tp) hz₁ hz₂ hO₁ hO₂ (Or.inl rfl) (hFo tp)
        right
        exact ⟨z₂, hz₂, hne.symm, by rw [hFz₂, hFz₁, hpos]⟩
    · -- lower end point
      rcases max_choice d₁ d₂ with hmax | hmax <;> rw [← htm] at hmax
      · have hpos : z₁ + p₂ * tm = L₁ := by
          rw [hmax, hd₁def]; field_simp; ring
        apply count_drop _ X.supp (F tm) hz₁ hz₂ hO₁ hO₂ (Or.inl rfl) (hFo tm)
        rw [hFz₁, hpos]
        rcases hL₁c with hc | hc
        · left; rw [hc]; exact hαO l₁
        · right
          exact ⟨L₁, hc, hL₁z.ne, hFo tm L₁ hc hL₁z.ne (by linarith)⟩
      · have hpos : z₂ - p₁ * tm = R₂ := by
          rw [hmax, hd₂def]; field_simp; ring
        apply count_drop _ X.supp (F tm) hz₁ hz₂ hO₁ hO₂ (Or.inr rfl) (hFo tm)
        rw [hFz₂, hpos]
        rcases hR₂c with hc | hc
        · left; rw [hc]; exact hβO l₂
        · right
          exact ⟨R₂, hc, hzR₂.ne', hFo tm R₂ hc (by linarith) hzR₂.ne'⟩
  -- choose the better end point
  have hfin : ∀ t, (t = tp ∨ t = tm) → φ 0 ≤ φ t →
      ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
      Y.supp.card ≤ X.supp.card ∧
      (Y.supp.filter (· ∈ Ounion α β)).card < (X.supp.filter (· ∈ Ounion α β)).card ∧
      (∀ y ∈ Y.supp, y ∉ Ounion α β → y ∈ X.supp ∨ ∃ l, y = α l ∨ y = β l) := by
    intro t ht hφt
    have h1 : tm ≤ t := by rcases ht with rfl | rfl <;> linarith
    have h2 : t ≤ tp := by rcases ht with rfl | rfl <;> linarith
    obtain ⟨i1, i2, i3, i4, i5⟩ := hmove t h1 h2
    refine ⟨X.map (F t), i1, i2, by rw [i3]; linarith, i4, ?_, i5⟩
    rw [Lottery.map_supp]
    exact hdrop t ht
  rcases le_max_iff.1 hφ0 with hbest | hbest
  · exact hfin tm (Or.inr rfl) hbest
  · exact hfin tp (Or.inl rfl) hbest


open Classical in
/-- **Core of Theorem 2.7(a)** for an arbitrary family of open convex regions
`(α l, β l)` (no endpoint inside a region, all inside `[a,b]`, `u` convex on each closed region):
every lottery in `I` can be replaced by one with the same mean, no smaller gap, no more values,
at most one value in `O`, and whose values outside `O` are values of `X` or region endpoints. -/
theorem coreA (a b : ℝ) (u h : ℝ → ℝ) (hw : IsWeighting h)
    (hconv : ∀ l, ConvexOn ℝ (Set.Icc (α l) (β l)) u)
    (hend : ∀ l m, α l ∉ Set.Ioo (α m) (β m) ∧ β l ∉ Set.Ioo (α m) (β m))
    (hab : ∀ l, a ≤ α l ∧ β l ≤ b)
    (X : Lottery) (hX : X.InI a b) :
    ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
      Y.supp.card ≤ X.supp.card ∧ (Y.supp.filter (· ∈ Ounion α β)).card ≤ 1 ∧
      (∀ y ∈ Y.supp, y ∉ Ounion α β → y ∈ X.supp ∨ ∃ l, y = α l ∨ y = β l) := by
  suffices key : ∀ n : ℕ, ∀ X : Lottery, X.InI a b →
      (X.supp.filter (· ∈ Ounion α β)).card = n →
      ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
      Y.supp.card ≤ X.supp.card ∧ (Y.supp.filter (· ∈ Ounion α β)).card ≤ 1 ∧
      (∀ y ∈ Y.supp, y ∉ Ounion α β → y ∈ X.supp ∨ ∃ l, y = α l ∨ y = β l) from
    key _ X hX rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX hn
    by_cases hle : n ≤ 1
    · exact ⟨X, hX, rfl, le_rfl, le_rfl, hn ▸ hle, fun y hy _ => Or.inl hy⟩
    push Not at hle
    rw [← hn] at hle
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.1 hle
    have hy₁' := Finset.mem_filter.1 hy₁
    have hy₂' := Finset.mem_filter.1 hy₂
    have step : ∀ z₁ z₂, z₁ ∈ X.supp → z₂ ∈ X.supp → z₁ < z₂ → z₁ ∈ Ounion α β →
        z₂ ∈ Ounion α β → ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
        Y.supp.card ≤ X.supp.card ∧ (Y.supp.filter (· ∈ Ounion α β)).card ≤ 1 ∧
        (∀ y ∈ Y.supp, y ∉ Ounion α β → y ∈ X.supp ∨ ∃ l, y = α l ∨ y = β l) := by
      intro z₁ z₂ hz₁ hz₂ h12 hO₁ hO₂
      obtain ⟨X', hX', hm', hg', hc', hcnt', hout'⟩ :=
        pair_move α β a b u h hw hconv hend hab X hX z₁ z₂ hz₁ hz₂ h12 hO₁ hO₂
      obtain ⟨Y, hY, hmY, hgY, hcY, hcntY, houtY⟩ := ih _ (hn ▸ hcnt') X' hX' rfl
      refine ⟨Y, hY, hmY.trans hm', hg'.trans hgY, hcY.trans hc', hcntY, ?_⟩
      intro y hy hyO
      rcases houtY y hy hyO with h1 | h1
      · exact hout' y h1 hyO
      · exact Or.inr h1
    rcases lt_or_gt_of_ne hne with h | h
    · exact step y₁ y₂ hy₁'.1 hy₂'.1 h hy₁'.2 hy₂'.2
    · exact step y₂ y₁ hy₂'.1 hy₁'.1 h hy₂'.2 hy₁'.2

open Classical in
/-- **Core of Theorem 2.7(b)**: if `Y` has exactly the value `z` in the open convex region
`(α l, β l)` and no other value in `O`, and `E Y ∈ [γ, δ]` with `u` concave on `[γ, δ]`, then
moving `z` alone gives `Y'` with no smaller gap, no more values, at most one value in `O`, and
either no value in `O` or `E Y' ∈ {γ, δ}`. -/
theorem coreB (a b : ℝ) (u h : ℝ → ℝ) (hw : IsWeighting h)
    (hconv : ∀ l, ConvexOn ℝ (Set.Icc (α l) (β l)) u)
    (hend : ∀ l m, α l ∉ Set.Ioo (α m) (β m) ∧ β l ∉ Set.Ioo (α m) (β m))
    (hab : ∀ l, a ≤ α l ∧ β l ≤ b)
    (γ δ : ℝ) (hconc : ConcaveOn ℝ (Set.Icc γ δ) u)
    (Y : Lottery) (hY : Y.InI a b) (hone : (Y.supp.filter (· ∈ Ounion α β)).card ≤ 1)
    (z : ℝ) (hz : z ∈ Y.supp) (hzO : z ∈ Ounion α β) (hmean : Y.mean ∈ Set.Icc γ δ) :
    ∃ t : ℝ, let Y' := Y.map (fun x => if x = z then t else x)
      Y'.InI a b ∧ gap u h Y ≤ gap u h Y' ∧ Y'.supp.card ≤ Y.supp.card ∧
      (Y'.supp.filter (· ∈ Ounion α β)).card ≤ 1 ∧
      ((Y'.supp.filter (· ∈ Ounion α β)).card = 0 ∨ Y'.mean = γ ∨ Y'.mean = δ) := by
  obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hzO
  have honly : ∀ w ∈ Y.supp, w ∈ Ounion α β → w = z := by
    intro w hw hwO
    exact Finset.card_le_one.1 hone w (Finset.mem_filter.2 ⟨hw, hwO⟩) z
      (Finset.mem_filter.2 ⟨hz, hzO⟩)
  have hout : ∀ w ∈ Y.supp, w ≠ z → w ∉ Set.Ioo (α l) (β l) := by
    intro w hw hwz hwI
    exact hwz (honly w hw (Set.mem_iUnion.2 ⟨l, hwI⟩))
  set μ := Y.p z with hμ
  have hμpos : 0 < μ := Y.pos z hz
  set M₀ := Y.mean with hM₀
  set Pz := h (Y.S z) - h (Y.Sgt z) with hPz
  have hPznn : 0 ≤ Pz := sub_nonneg.2 (hw.1 (Y.Sgt_mem z) (Y.S_mem z) (Y.Sgt_le_S z))
  set t₁ := max (α l) (z + (γ - M₀) / μ) with ht₁
  set t₂ := min (β l) (z + (δ - M₀) / μ) with ht₂
  have hγM : (γ - M₀) / μ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hmean.1]) hμpos.le
  have hδM : 0 ≤ (δ - M₀) / μ := div_nonneg (by linarith [hmean.2]) hμpos.le
  have ht₁z : t₁ ≤ z := max_le hl.1.le (by linarith)
  have hzt₂ : z ≤ t₂ := le_min hl.2.le (by linarith)
  have hJ : ∀ t ∈ Set.Icc t₁ t₂, t ∈ Set.Icc (α l) (β l) ∧
      M₀ + μ * (t - z) ∈ Set.Icc γ δ := by
    intro t ht
    have a1 : α l ≤ t := le_trans (le_max_left _ _) ht.1
    have a2 : z + (γ - M₀) / μ ≤ t := le_trans (le_max_right _ _) ht.1
    have b1 : t ≤ β l := le_trans ht.2 (min_le_left _ _)
    have b2 : t ≤ z + (δ - M₀) / μ := le_trans ht.2 (min_le_right _ _)
    refine ⟨⟨a1, b1⟩, ?_, ?_⟩
    · have : (γ - M₀) / μ ≤ t - z := by linarith
      have := (div_le_iff₀ hμpos).1 this
      linarith
    · have : t - z ≤ (δ - M₀) / μ := by linarith
      have := (le_div_iff₀ hμpos).1 this
      linarith
  set f : ℝ → ℝ → ℝ := fun t x => if x = z then t else x with hf
  have hfmono : ∀ t ∈ Set.Icc t₁ t₂, MonotoneOn (f t) Y.supp := by
    intro t ht x hx y hy hxy
    have htI := (hJ t ht).1
    simp only [hf]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · rw [h1] at hxy
      have hyz : z < y := lt_of_le_of_ne hxy (Ne.symm h2)
      have := hout y hy h2
      have : β l ≤ y := by
        by_contra hc; push Not at hc; exact this ⟨lt_trans hl.1 hyz, hc⟩
      linarith [htI.2]
    · rw [h2] at hxy
      have hxz : x < z := lt_of_le_of_ne hxy h1
      have := hout x hx h1
      have : x ≤ α l := by
        by_contra hc; push Not at hc; exact this ⟨hc, lt_trans hxz hl.2⟩
      linarith [htI.1]
    · exact hxy
  have hsum1 : ∀ (w g : ℝ → ℝ) (t : ℝ),
      ∑ x ∈ Y.supp, w x * g (f t x) = ∑ x ∈ Y.supp, w x * g x + w z * (g t - g z) := by
    intro w g t
    have : ∑ x ∈ Y.supp, (w x * g (f t x) - w x * g x) = w z * g t - w z * g z := by
      rw [Finset.sum_eq_single z]
      · simp [hf]
      · intro x _ hxz; simp [hf, hxz]
      · intro hc; exact absurd hz hc
    rw [Finset.sum_sub_distrib] at this
    linarith
  have hmeanf : ∀ t, (Y.map (f t)).mean = M₀ + μ * (t - z) := by
    intro t
    rw [Y.map_mean]
    have := hsum1 Y.p id t
    simp only [id] at this
    rw [this, hM₀]; unfold Lottery.mean; ring
  have hgapf : ∀ t ∈ Set.Icc t₁ t₂, gap u h (Y.map (f t)) =
      (V u h Y - Pz * u z) + (Pz * u t - u (M₀ + μ * (t - z))) := by
    intro t ht
    unfold gap
    rw [hmeanf, Y.V_map u h (f t) (hfmono t ht)]
    have := hsum1 (fun x => h (Y.S x) - h (Y.Sgt x)) u t
    rw [this]
    unfold V
    simp only [hPz]
    ring
  set Γ : ℝ → ℝ := fun t => Pz * u (0 + 1 * t) + 1 * (-u ((M₀ - μ * z) + μ * t)) with hΓ
  have hΓeq : ∀ t, Γ t = Pz * u t - u (M₀ + μ * (t - z)) := by
    intro t; simp only [hΓ]; ring_nf
  have hΓconv : ConvexOn ℝ (Set.Icc t₁ t₂) Γ := by
    apply convexOn_lincomb _ _ hPznn zero_le_one
    · exact convexOn_comp_affine (hconv l) (convex_Icc _ _) 0 1
        (fun t ht => by rw [zero_add, one_mul]; exact (hJ t ht).1)
    · have := (concaveOn_comp_affine hconc (convex_Icc t₁ t₂) (M₀ - μ * z) μ
        (fun t ht => by
          have := (hJ t ht).2
          rwa [show M₀ - μ * z + μ * t = M₀ + μ * (t - z) by ring])).neg
      exact this
  have hΓz : Γ z ≤ max (Γ t₁) (Γ t₂) := by
    apply hΓconv.le_on_segment ⟨le_rfl, le_trans ht₁z hzt₂⟩ ⟨le_trans ht₁z hzt₂, le_rfl⟩
    rw [segment_eq_Icc (le_trans ht₁z hzt₂)]
    exact ⟨ht₁z, hzt₂⟩
  have hαO : ∀ l', α l' ∉ Ounion α β := fun l' hc => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hc; exact (hend l' m).1 hm
  have hβO : ∀ l', β l' ∉ Ounion α β := fun l' hc => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hc; exact (hend l' m).2 hm
  -- the filter of the moved lottery is inside {t}
  have hfilt : ∀ t, ((Y.map (f t)).supp.filter (· ∈ Ounion α β)) ⊆ {t} := by
    intro t y hy
    rw [Finset.mem_filter, Lottery.map_supp, Finset.mem_image] at hy
    obtain ⟨⟨x, hx, rfl⟩, hyO⟩ := hy
    rw [Finset.mem_singleton]
    simp only [hf] at hyO ⊢
    split_ifs with hxz
    · rfl
    · rw [if_neg hxz] at hyO
      exact absurd (honly x hx hyO) hxz
  have hfin : ∀ t, (t = t₁ ∨ t = t₂) → Γ z ≤ Γ t →
      let Y' := Y.map (f t)
      Y'.InI a b ∧ gap u h Y ≤ gap u h Y' ∧ Y'.supp.card ≤ Y.supp.card ∧
      (Y'.supp.filter (· ∈ Ounion α β)).card ≤ 1 ∧
      ((Y'.supp.filter (· ∈ Ounion α β)).card = 0 ∨ Y'.mean = γ ∨ Y'.mean = δ) := by
    intro t ht hΓt
    have htJ : t ∈ Set.Icc t₁ t₂ := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, le_trans ht₁z hzt₂⟩
      · exact ⟨le_trans ht₁z hzt₂, le_rfl⟩
    have hzJ : z ∈ Set.Icc t₁ t₂ := ⟨ht₁z, hzt₂⟩
    refine ⟨?_, ?_, Y.map_card_le _, ?_, ?_⟩
    · apply Y.map_InI
      intro x hx
      simp only [hf]
      split_ifs
      · have := (hJ t htJ).1
        exact ⟨le_trans (hab l).1 this.1, le_trans this.2 (hab l).2⟩
      · exact hY x hx
    · have e0 : gap u h Y = (V u h Y - Pz * u z) + (Pz * u z - u (M₀ + μ * (z - z))) := by
        unfold gap; rw [sub_self, mul_zero, add_zero]; ring
      rw [e0, hgapf t htJ, ← hΓeq, ← hΓeq]
      linarith
    · exact le_trans (Finset.card_le_card (hfilt t)) (by simp)
    · have hempty : t ∉ Ounion α β →
          ((Y.map (f t)).supp.filter (· ∈ Ounion α β)).card = 0 := by
        intro htO
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have h1 := Finset.mem_singleton.1 (hfilt t hy)
        have h2 := (Finset.mem_filter.1 hy).2
        rw [h1] at h2
        exact htO h2
      rcases ht with rfl | rfl
      · rcases max_choice (α l) (z + (γ - M₀) / μ) with hc | hc <;> rw [← ht₁] at hc
        · left; apply hempty; rw [hc]; exact hαO l
        · right; left
          rw [hmeanf, hc]; field_simp; ring
      · rcases min_choice (β l) (z + (δ - M₀) / μ) with hc | hc <;> rw [← ht₂] at hc
        · left; apply hempty; rw [hc]; exact hβO l
        · right; right
          rw [hmeanf, hc]; field_simp; ring
  rcases le_max_iff.1 hΓz with hc | hc
  · exact ⟨t₁, hfin t₁ (Or.inl rfl) hc⟩
  · exact ⟨t₂, hfin t₂ (Or.inr rfl) hc⟩

end CoreA

/-! ### Theorem 2.7 with breakpoints `a = d_0 < ... < d_{r+1} = b` -/

section ThmA

variable {r : ℕ} (d : Fin (r + 2) → ℝ) (u : ℝ → ℝ)

/-- `O`: the union of the open regions `(d_l, d_{l+1})` on which `u` is convex. -/
def Oconv : Set ℝ :=
  ⋃ (l : Fin (r + 1)) (_ : ConvexOn ℝ (Set.Icc (d l.castSucc) (d l.succ)) u),
    Set.Ioo (d l.castSucc) (d l.succ)

/-- The regions on which `u` is convex, as an indexed family. -/
abbrev CvxIdx := {l : Fin (r + 1) // ConvexOn ℝ (Set.Icc (d l.castSucc) (d l.succ)) u}

lemma Oconv_eq : Oconv d u =
    Ounion (fun l : CvxIdx d u => d l.1.castSucc) (fun l : CvxIdx d u => d l.1.succ) := by
  ext x
  simp only [Oconv, Ounion, Set.mem_iUnion, Subtype.exists]

lemma breakpoint_not_mem (hd : StrictMono d) (m : Fin (r + 2)) (l : Fin (r + 1)) :
    d m ∉ Set.Ioo (d l.castSucc) (d l.succ) := by
  rintro ⟨h1, h2⟩
  have h1' := hd.lt_iff_lt.1 h1
  have h2' := hd.lt_iff_lt.1 h2
  rw [Fin.lt_iff_val_lt_val, Fin.coe_castSucc] at h1'
  rw [Fin.lt_iff_val_lt_val, Fin.val_succ] at h2'
  omega

open Classical in
/-- **Theorem 2.7 (a)** (CREDIT Part B, pB:A; H8-note Thm thm:A(a)).  Breakpoints
`a = d_0 < ... < d_{r+1} = b`, `u` convex or concave on each region, `O` = union of the open
convex regions.  For any weighting `h` and lottery `X` in `I` there is a lottery `Y` in `I`
with `E Y = E X`, `gap_h(Y) ≥ gap_h(X)`, no more values than `X`, at most one value in `O`,
and whose values outside `O` are values of `X` or breakpoints. -/
theorem thmA_a (a b : ℝ) (hd : StrictMono d) (hd0 : d 0 = a) (hdl : d (Fin.last (r + 1)) = b)
    (_hshape : ∀ l : Fin (r + 1), ConvexOn ℝ (Set.Icc (d l.castSucc) (d l.succ)) u ∨
      ConcaveOn ℝ (Set.Icc (d l.castSucc) (d l.succ)) u)
    (h : ℝ → ℝ) (hw : IsWeighting h) (X : Lottery) (hX : X.InI a b) :
    ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
      Y.supp.card ≤ X.supp.card ∧ (Y.supp.filter (· ∈ Oconv d u)).card ≤ 1 ∧
      (∀ y ∈ Y.supp, y ∉ Oconv d u → y ∈ X.supp ∨ ∃ m : Fin (r + 2), y = d m) := by
  have hend : ∀ l m : CvxIdx d u,
      d l.1.castSucc ∉ Set.Ioo (d m.1.castSucc) (d m.1.succ) ∧
      d l.1.succ ∉ Set.Ioo (d m.1.castSucc) (d m.1.succ) :=
    fun l m => ⟨breakpoint_not_mem d hd _ m.1, breakpoint_not_mem d hd _ m.1⟩
  have hab : ∀ l : CvxIdx d u, a ≤ d l.1.castSucc ∧ d l.1.succ ≤ b := fun l =>
    ⟨hd0 ▸ hd.monotone (Fin.zero_le _), hdl ▸ hd.monotone (Fin.le_last _)⟩
  obtain ⟨Y, h1, h2, h3, h4, h5, h6⟩ := coreA (fun l : CvxIdx d u => d l.1.castSucc)
    (fun l : CvxIdx d u => d l.1.succ) a b u h hw (fun l => l.2) hend hab X hX
  refine ⟨Y, h1, h2, h3, h4, ?_, ?_⟩
  · rw [Oconv_eq]; convert h5
  · intro y hy hyO
    rw [Oconv_eq] at hyO
    rcases h6 y hy hyO with h | ⟨l, hl | hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, hl⟩
    · exact Or.inr ⟨_, hl⟩

open Classical in
/-- **Theorem 2.7 (b)** (H8-note Thm thm:A(b)): if `Y` has at most one value in `O`, it has a
value `z ∈ O`, and `E Y` lies in a region `[d_q, d_{q+1}]` on which `u` is concave, then moving
`z` alone gives `Y'` with no smaller gap, no more values, at most one value in `O`, and either no
value in `O` or `E Y' ∈ {d_q, d_{q+1}}`. -/
theorem thmA_b (a b : ℝ) (hd : StrictMono d) (hd0 : d 0 = a) (hdl : d (Fin.last (r + 1)) = b)
    (h : ℝ → ℝ) (hw : IsWeighting h) (Y : Lottery) (hY : Y.InI a b)
    (hone : (Y.supp.filter (· ∈ Oconv d u)).card ≤ 1) (z : ℝ) (hz : z ∈ Y.supp)
    (hzO : z ∈ Oconv d u) (q : Fin (r + 1))
    (hq : ConcaveOn ℝ (Set.Icc (d q.castSucc) (d q.succ)) u)
    (hmean : Y.mean ∈ Set.Icc (d q.castSucc) (d q.succ)) :
    ∃ t : ℝ, let Y' := Y.map (fun x => if x = z then t else x)
      Y'.InI a b ∧ gap u h Y ≤ gap u h Y' ∧ Y'.supp.card ≤ Y.supp.card ∧
      (Y'.supp.filter (· ∈ Oconv d u)).card ≤ 1 ∧
      ((Y'.supp.filter (· ∈ Oconv d u)).card = 0 ∨
        Y'.mean = d q.castSucc ∨ Y'.mean = d q.succ) := by
  have hend : ∀ l m : CvxIdx d u,
      d l.1.castSucc ∉ Set.Ioo (d m.1.castSucc) (d m.1.succ) ∧
      d l.1.succ ∉ Set.Ioo (d m.1.castSucc) (d m.1.succ) :=
    fun l m => ⟨breakpoint_not_mem d hd _ m.1, breakpoint_not_mem d hd _ m.1⟩
  have hab : ∀ l : CvxIdx d u, a ≤ d l.1.castSucc ∧ d l.1.succ ≤ b := fun l =>
    ⟨hd0 ▸ hd.monotone (Fin.zero_le _), hdl ▸ hd.monotone (Fin.le_last _)⟩
  rw [Oconv_eq] at hone hzO ⊢
  convert coreB (fun l : CvxIdx d u => d l.1.castSucc) (fun l : CvxIdx d u => d l.1.succ) a b u h
    hw (fun l => l.2) hend hab _ _ hq Y hY (by convert hone) z hz hzO hmean using 0

open Classical in
/-- **Theorem 2.7, consequence** (CREDIT Part B, pB:A): `(u,h)` is WRA iff `gap_h ≤ 0` on the
lotteries in `I` with at most one value in `O` whose mean, if they have such a value, is not in
the interior of a region on which `u` is concave. -/
theorem thmA_WRA_iff (a b : ℝ) (hd : StrictMono d) (hd0 : d 0 = a)
    (hdl : d (Fin.last (r + 1)) = b)
    (hshape : ∀ l : Fin (r + 1), ConvexOn ℝ (Set.Icc (d l.castSucc) (d l.succ)) u ∨
      ConcaveOn ℝ (Set.Icc (d l.castSucc) (d l.succ)) u)
    (h : ℝ → ℝ) (hw : IsWeighting h) :
    WRA a b u h ↔ ∀ L : Lottery, L.InI a b → (L.supp.filter (· ∈ Oconv d u)).card ≤ 1 →
      ((L.supp.filter (· ∈ Oconv d u)).card = 1 → ¬ ∃ q : Fin (r + 1),
        ConcaveOn ℝ (Set.Icc (d q.castSucc) (d q.succ)) u ∧
        L.mean ∈ Set.Ioo (d q.castSucc) (d q.succ)) → gap u h L ≤ 0 := by
  constructor
  · intro hW L hL _ _; exact hW L hL
  intro hT X hX
  obtain ⟨Y, hY, -, hgY, -, hcY, -⟩ := thmA_a d u a b hd hd0 hdl hshape h hw X hX
  refine le_trans hgY ?_
  by_cases hq : ∃ q : Fin (r + 1), ConcaveOn ℝ (Set.Icc (d q.castSucc) (d q.succ)) u ∧
      Y.mean ∈ Set.Ioo (d q.castSucc) (d q.succ)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcY with h0 | h1
    · exact hT Y hY hcY (fun h1 => absurd (h0 ▸ h1) (by norm_num))
    obtain ⟨z, hzf⟩ := Finset.card_eq_one.1 h1
    have hzmem : z ∈ Y.supp.filter (· ∈ Oconv d u) := by rw [hzf]; exact Finset.mem_singleton_self z
    obtain ⟨q, hqc, hqm⟩ := hq
    obtain ⟨t, h1', h2', -, h4', h5'⟩ := thmA_b d u a b hd hd0 hdl h hw Y hY hcY z
      (Finset.mem_filter.1 hzmem).1 (Finset.mem_filter.1 hzmem).2 q hqc ⟨hqm.1.le, hqm.2.le⟩
    refine le_trans h2' (hT _ h1' h4' ?_)
    intro hc1
    rcases h5' with h0 | hm | hm
    · rw [h0] at hc1; exact absurd hc1 (by norm_num)
    · rintro ⟨q', -, hq'⟩; rw [hm] at hq'; exact breakpoint_not_mem d hd _ q' hq'
    · rintro ⟨q', -, hq'⟩; rw [hm] at hq'; exact breakpoint_not_mem d hd _ q' hq'
  · exact hT Y hY hcY (fun _ => hq)

end ThmA

end LPB1

namespace LPB1

/-! ## CREDIT Part B, Theorem 2.9 (pB:B): three outcomes under one-sided star shape -/

/-- Merging all values in `[a, c₁]` (the lowest block) under star shape at `1`. -/
lemma reduce_low (a b c₁ : ℝ) (u h : ℝ → ℝ) (hu : IsUtility a b u) (hw : IsWeighting h)
    (hconc : ConcaveOn ℝ (Set.Icc a c₁) u)
    (hSt1 : MonotoneOn (fun s => (1 - h s) / (1 - s)) (Set.Ico 0 1))
    (Y : Lottery) (hY : Y.InI a b) :
    ∃ Y' : Lottery, Y'.InI a b ∧ Y'.mean = Y.mean ∧ gap u h Y ≤ gap u h Y' ∧
      (Y'.supp.filter (fun x => x ∈ Set.Icc a c₁)).card ≤ 1 ∧
      (∀ x, c₁ < x → (x ∈ Y'.supp ↔ x ∈ Y.supp)) := by
  classical
  set F := Y.supp.filter (fun x => x ∈ Set.Icc a c₁) with hF
  by_cases hF1 : F.card ≤ 1
  · exact ⟨Y, hY, rfl, le_rfl, hF1, fun _ _ => Iff.rfl⟩
  push Not at hF1
  have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
  set xj := F.max' hFne with hxj
  have hxjF : xj ∈ F := Finset.max'_mem F hFne
  have hxjs : xj ∈ Y.supp := (Finset.mem_filter.1 hxjF).1
  have hxjc : xj ≤ c₁ := (Finset.mem_filter.1 hxjF).2.2
  set xi := Y.bot with hxi
  have hxis : xi ∈ Y.supp := Y.bot_mem
  have hxiF : xi ∈ F := by
    refine Finset.mem_filter.2 ⟨hxis, (hY xi hxis).1, le_trans (Y.bot_le hxjs) hxjc⟩
  have hij : xi < xj := by
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.1 hF1
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_of_le_of_lt (Y.bot_le (Finset.mem_filter.1 hy₁).1)
        (lt_of_lt_of_le h (Finset.le_max' F y₂ hy₂))
    · exact lt_of_le_of_lt (Y.bot_le (Finset.mem_filter.1 hy₂).1)
        (lt_of_lt_of_le h (Finset.le_max' F y₁ hy₁))
  have hconc' : ConcaveOn ℝ (Set.Icc xi xj) u :=
    hconc.subset (fun t ht => ⟨le_trans (hY xi hxis).1 ht.1, le_trans ht.2 hxjc⟩)
      (convex_Icc _ _)
  have hS1 : Y.S xi = 1 := Y.S_eq_one_of_le (fun x hx => Y.bot_le hx)
  have hchord : ∀ x ∈ Y.supp, xi < x → x ≤ xj →
      h (Y.S x) ≤ h (Y.Sgt xj) + (h (Y.S xi) - h (Y.Sgt xj)) / (Y.S xi - Y.Sgt xj) *
        (Y.S x - Y.Sgt xj) := by
    intro x hx hxix hxxj
    rw [hS1, hw.2.2.1]
    set q := Y.Sgt xj
    have hSx_lt : Y.S x < 1 := by
      have h1 := Y.S_le_Sgt_of_lt hxix
      have h2 := Y.S_sub_Sgt hxis
      have h3 := Y.pos xi hxis
      rw [hS1] at h2
      linarith
    have hq_le : q ≤ Y.Sgt x := Y.Sgt_antitone hxxj
    have hq_lt : q < Y.S x := by
      have := Y.S_sub_Sgt hx; have := Y.pos x hx; linarith
    have hq0 : 0 ≤ q := Y.Sgt_nonneg _
    have hmono := hSt1 ⟨hq0, by linarith⟩ ⟨by linarith, hSx_lt⟩ hq_lt.le
    simp only at hmono
    have h1q : 0 < 1 - q := by linarith
    have h1s : 0 < 1 - Y.S x := by linarith
    rw [div_le_div_iff₀ h1q h1s] at hmono
    have e : h q + (1 - h q) / (1 - q) * (Y.S x - q) =
        (h q * (1 - q) + (1 - h q) * (Y.S x - q)) / (1 - q) := by
      field_simp
    rw [e, le_div_iff₀ h1q]
    nlinarith
  obtain ⟨hmean, hgap, hsupp, hnotin, hlow, hupp, hInI⟩ :=
    merge_lemma a b u h hu hw Y hY xi xj hxis hxjs hij hconc' hchord
  refine ⟨Y.merge xi xj, hInI, hmean, hgap, ?_, ?_⟩
  · apply Finset.card_le_one.2
    have : ∀ y ∈ (Y.merge xi xj).supp.filter (fun x => x ∈ Set.Icc a c₁), y = Y.blockMean xi xj := by
      intro y hy
      rw [Finset.mem_filter, hsupp, Finset.mem_insert] at hy
      rcases hy.1 with h | h
      · exact h
      · exfalso
        have hy' := Finset.mem_filter.1 h
        apply hy'.2
        exact ⟨Y.bot_le hy'.1, Finset.le_max' F y (Finset.mem_filter.2 ⟨hy'.1, hy.2⟩)⟩
    intro y₁ h₁ y₂ h₂
    rw [this y₁ h₁, this y₂ h₂]
  · intro x hx
    rw [hsupp, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro (h | h)
      · exfalso; rw [h] at hx; linarith
      · exact h.1
    · intro h
      right
      exact ⟨h, fun hc => by linarith [hc.2]⟩

/-- Merging all values in `[c₂, b] \ [a, c₁]` (the top block) under star shape at `0`. -/
lemma reduce_high (a b c₁ c₂ : ℝ) (u h : ℝ → ℝ) (hu : IsUtility a b u) (hw : IsWeighting h)
    (hconc : ConcaveOn ℝ (Set.Icc c₂ b) u)
    (hSt0 : MonotoneOn (fun s => h s / s) (Set.Ioc 0 1))
    (Y : Lottery) (hY : Y.InI a b) :
    ∃ Y' : Lottery, Y'.InI a b ∧ Y'.mean = Y.mean ∧ gap u h Y ≤ gap u h Y' ∧
      (Y'.supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁)).card ≤ 1 ∧
      (∀ x, (x < c₂ ∨ x ≤ c₁) → (x ∈ Y'.supp ↔ x ∈ Y.supp)) := by
  classical
  set F := Y.supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁) with hF
  by_cases hF1 : F.card ≤ 1
  · exact ⟨Y, hY, rfl, le_rfl, hF1, fun _ _ => Iff.rfl⟩
  push Not at hF1
  have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
  set xi := F.min' hFne with hxi
  have hxiF : xi ∈ F := Finset.min'_mem F hFne
  have hxis : xi ∈ Y.supp := (Finset.mem_filter.1 hxiF).1
  have hxi2 : c₂ ≤ xi := (Finset.mem_filter.1 hxiF).2.1.1
  have hxi1 : c₁ < xi := by
    have h := (Finset.mem_filter.1 hxiF).2.2
    by_contra hc; push Not at hc
    exact h ⟨(hY xi hxis).1, hc⟩
  set xj := Y.top with hxj
  have hxjs : xj ∈ Y.supp := Y.top_mem
  have hij : xi < xj := by
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.1 hF1
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_of_le_of_lt (Finset.min'_le F y₁ hy₁)
        (lt_of_lt_of_le h (Y.le_top (Finset.mem_filter.1 hy₂).1))
    · exact lt_of_le_of_lt (Finset.min'_le F y₂ hy₂)
        (lt_of_lt_of_le h (Y.le_top (Finset.mem_filter.1 hy₁).1))
  have hconc' : ConcaveOn ℝ (Set.Icc xi xj) u :=
    hconc.subset (fun t ht => ⟨le_trans hxi2 ht.1, le_trans ht.2 (hY xj hxjs).2⟩)
      (convex_Icc _ _)
  have hSgt0 : Y.Sgt xj = 0 := Y.Sgt_eq_zero_of_ge (fun x hx => Y.le_top hx)
  have hchord : ∀ x ∈ Y.supp, xi < x → x ≤ xj →
      h (Y.S x) ≤ h (Y.Sgt xj) + (h (Y.S xi) - h (Y.Sgt xj)) / (Y.S xi - Y.Sgt xj) *
        (Y.S x - Y.Sgt xj) := by
    intro x hx hxix _
    rw [hSgt0, hw.2.1, sub_zero, sub_zero, zero_add]
    have hSx_pos : 0 < Y.S x := by
      have := Y.S_sub_Sgt hx; have := Y.pos x hx; have := Y.Sgt_nonneg x; linarith
    have hSx_lt : Y.S x < Y.S xi := by
      have h1 := Y.S_le_Sgt_of_lt hxix
      have h2 := Y.S_sub_Sgt hxis
      have h3 := Y.pos xi hxis
      linarith
    have hmono := hSt0 ⟨hSx_pos, Y.S_le_one x⟩ ⟨by linarith, Y.S_le_one xi⟩ hSx_lt.le
    simp only at hmono
    have hpos2 : 0 < Y.S xi := by linarith
    rw [div_le_div_iff₀ hSx_pos hpos2] at hmono
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos2]
    nlinarith
  obtain ⟨hmean, hgap, hsupp, hnotin, hlow, hupp, hInI⟩ :=
    merge_lemma a b u h hu hw Y hY xi xj hxis hxjs hij hconc' hchord
  refine ⟨Y.merge xi xj, hInI, hmean, hgap, ?_, ?_⟩
  · apply Finset.card_le_one.2
    have : ∀ y ∈ (Y.merge xi xj).supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁),
        y = Y.blockMean xi xj := by
      intro y hy
      rw [Finset.mem_filter, hsupp, Finset.mem_insert] at hy
      rcases hy.1 with h | h
      · exact h
      · exfalso
        have hy' := Finset.mem_filter.1 h
        apply hy'.2
        exact ⟨Finset.min'_le F y (Finset.mem_filter.2 ⟨hy'.1, hy.2⟩), Y.le_top hy'.1⟩
    intro y₁ h₁ y₂ h₂
    rw [this y₁ h₁, this y₂ h₂]
  · intro x hx
    have hxlt : x < xi := by rcases hx with hx | hx <;> linarith
    rw [hsupp, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro (h | h)
      · exfalso; rw [h] at hxlt; linarith
      · exact h.1
    · intro h
      right
      exact ⟨h, fun hc => by linarith [hc.1]⟩

/-- **Theorem 2.9** (CREDIT Part B, pB:B; H8-note Thm thm:B).  Let `a ≤ c₁ ≤ c₂ ≤ b`, `u` a
utility concave on `[a,c₁]`, convex on `[c₁,c₂]`, concave on `[c₂,b]`, and `h` a weighting that
is star-shaped at `1` if `c₁ > a` and star-shaped at `0` if `c₂ < b`.  Then for every lottery
`X` in `I` there is a lottery `Y` in `I` with `E Y = E X`, `gap_h(Y) ≥ gap_h(X)` and at most one
value in each of `G₁ = [a,c₁]`, `G₂ = (c₁,c₂)`, `G₃ = [c₂,b] \ [a,c₁]`. -/
theorem thmB (a b c₁ c₂ : ℝ) (hac : a ≤ c₁) (hc : c₁ ≤ c₂) (hcb : c₂ ≤ b)
    (u h : ℝ → ℝ) (hu : IsUtility a b u) (hw : IsWeighting h)
    (hcv1 : ConcaveOn ℝ (Set.Icc a c₁) u) (hcx : ConvexOn ℝ (Set.Icc c₁ c₂) u)
    (hcv2 : ConcaveOn ℝ (Set.Icc c₂ b) u)
    (hSt1 : a < c₁ → MonotoneOn (fun s => (1 - h s) / (1 - s)) (Set.Ico 0 1))
    (hSt0 : c₂ < b → MonotoneOn (fun s => h s / s) (Set.Ioc 0 1))
    (X : Lottery) (hX : X.InI a b) :
    ∃ Y : Lottery, Y.InI a b ∧ Y.mean = X.mean ∧ gap u h X ≤ gap u h Y ∧
      (Y.supp.filter (fun x => x ∈ Set.Icc a c₁)).card ≤ 1 ∧
      (Y.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂)).card ≤ 1 ∧
      (Y.supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁)).card ≤ 1 := by
  classical
  -- Step 2 (convex region) first
  obtain ⟨Y₁, hY₁, hm₁, hg₁, hG2₁⟩ : ∃ Y₁ : Lottery, Y₁.InI a b ∧ Y₁.mean = X.mean ∧
      gap u h X ≤ gap u h Y₁ ∧ (Y₁.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂)).card ≤ 1 := by
    rcases eq_or_lt_of_le hc with heq | hlt
    · refine ⟨X, hX, rfl, le_rfl, ?_⟩
      rw [heq, Finset.card_le_one]
      intro x hx; exact absurd (Finset.mem_filter.1 hx).2 (by simp)
    · have hend : ∀ l m : Unit, (fun _ : Unit => c₁) l ∉ Set.Ioo ((fun _ : Unit => c₁) m)
          ((fun _ : Unit => c₂) m) ∧ (fun _ : Unit => c₂) l ∉ Set.Ioo ((fun _ : Unit => c₁) m)
          ((fun _ : Unit => c₂) m) := fun _ _ => ⟨fun h => lt_irrefl _ h.1, fun h => lt_irrefl _ h.2⟩
      obtain ⟨Y, hY, hm, hg, -, hcnt, -⟩ := coreA (fun _ : Unit => c₁) (fun _ : Unit => c₂) a b u h
        hw (fun _ => hcx) hend (fun _ => ⟨hac, hcb⟩) X hX
      refine ⟨Y, hY, hm, hg, ?_⟩
      have : (fun x => x ∈ Ounion (fun _ : Unit => c₁) (fun _ : Unit => c₂)) =
          (fun x => x ∈ Set.Ioo c₁ c₂) := by
        funext x; simp [Ounion]
      convert hcnt using 3
      simp [Ounion]
  -- Step 1a: merge the low block
  obtain ⟨Y₂, hY₂, hm₂, hg₂, hG1₂, hkeep₂⟩ : ∃ Y₂ : Lottery, Y₂.InI a b ∧ Y₂.mean = Y₁.mean ∧
      gap u h Y₁ ≤ gap u h Y₂ ∧ (Y₂.supp.filter (fun x => x ∈ Set.Icc a c₁)).card ≤ 1 ∧
      (∀ x, c₁ < x → (x ∈ Y₂.supp ↔ x ∈ Y₁.supp)) := by
    rcases eq_or_lt_of_le hac with heq | hlt
    · refine ⟨Y₁, hY₁, rfl, le_rfl, ?_, fun _ _ => Iff.rfl⟩
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      rw [← heq] at hx' hy'
      linarith [hx'.1, hx'.2, hy'.1, hy'.2]
    · exact reduce_low a b c₁ u h hu hw hcv1 (hSt1 hlt) Y₁ hY₁
  -- Step 1b: merge the high block
  obtain ⟨Y₃, hY₃, hm₃, hg₃, hG3₃, hkeep₃⟩ : ∃ Y₃ : Lottery, Y₃.InI a b ∧ Y₃.mean = Y₂.mean ∧
      gap u h Y₂ ≤ gap u h Y₃ ∧
      (Y₃.supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁)).card ≤ 1 ∧
      (∀ x, (x < c₂ ∨ x ≤ c₁) → (x ∈ Y₃.supp ↔ x ∈ Y₂.supp)) := by
    rcases eq_or_lt_of_le hcb with heq | hlt
    · refine ⟨Y₂, hY₂, rfl, le_rfl, ?_, fun _ _ => Iff.rfl⟩
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx' := (Finset.mem_filter.1 hx).2.1
      have hy' := (Finset.mem_filter.1 hy).2.1
      rw [heq] at hx' hy'
      linarith [hx'.1, hx'.2, hy'.1, hy'.2]
    · exact reduce_high a b c₁ c₂ u h hu hw hcv2 (hSt0 hlt) Y₂ hY₂
  refine ⟨Y₃, hY₃, by rw [hm₃, hm₂, hm₁], le_trans hg₁ (le_trans hg₂ hg₃), ?_, ?_, hG3₃⟩
  · have : Y₃.supp.filter (fun x => x ∈ Set.Icc a c₁) = Y₂.supp.filter (fun x => x ∈ Set.Icc a c₁) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(hkeep₃ x (Or.inr h2.2)).1 h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨(hkeep₃ x (Or.inr h2.2)).2 h1, h2⟩
    rw [this]; exact hG1₂
  · have : Y₃.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂) = Y₁.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hkeep₂ x h2.1).1 ((hkeep₃ x (Or.inl h2.2)).1 h1), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hkeep₃ x (Or.inl h2.2)).2 ((hkeep₂ x h2.1).2 h1), h2⟩
    rw [this]; exact hG2₁

/-- **Theorem 2.9, "in particular"**: under the hypotheses of Theorem 2.9, `3`-WRA implies WRA. -/
theorem thmB_3WRA (a b c₁ c₂ : ℝ) (hac : a ≤ c₁) (hc : c₁ ≤ c₂) (hcb : c₂ ≤ b)
    (u h : ℝ → ℝ) (hu : IsUtility a b u) (hw : IsWeighting h)
    (hcv1 : ConcaveOn ℝ (Set.Icc a c₁) u) (hcx : ConvexOn ℝ (Set.Icc c₁ c₂) u)
    (hcv2 : ConcaveOn ℝ (Set.Icc c₂ b) u)
    (hSt1 : a < c₁ → MonotoneOn (fun s => (1 - h s) / (1 - s)) (Set.Ico 0 1))
    (hSt0 : c₂ < b → MonotoneOn (fun s => h s / s) (Set.Ioc 0 1)) :
    kWRA 3 a b u h → WRA a b u h := by
  classical
  intro h3 X hX
  obtain ⟨Y, hY, -, hg, h1, h2, h3'⟩ :=
    thmB a b c₁ c₂ hac hc hcb u h hu hw hcv1 hcx hcv2 hSt1 hSt0 X hX
  refine le_trans hg (h3 Y hY ?_)
  have hcover : Y.supp ⊆ Y.supp.filter (fun x => x ∈ Set.Icc a c₁) ∪
      Y.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂) ∪
      Y.supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁) := by
    intro x hx
    have hxI := hY x hx
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases ha : x ≤ c₁
    · left; left; exact ⟨hx, hxI.1, ha⟩
    push Not at ha
    by_cases hb : x < c₂
    · left; right; exact ⟨hx, ha, hb⟩
    push Not at hb
    right; exact ⟨hx, ⟨hb, hxI.2⟩, fun hc' => by linarith [hc'.2]⟩
  have e1 := Finset.card_le_card hcover
  have e2 := Finset.card_union_le (Y.supp.filter (fun x => x ∈ Set.Icc a c₁) ∪
      Y.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂))
    (Y.supp.filter (fun x => x ∈ Set.Icc c₂ b ∧ x ∉ Set.Icc a c₁))
  have e3 := Finset.card_union_le (Y.supp.filter (fun x => x ∈ Set.Icc a c₁))
      (Y.supp.filter (fun x => x ∈ Set.Ioo c₁ c₂))
  omega

end LPB1

namespace LPB1

lemma concaveOn_Icc_self (u : ℝ → ℝ) (c : ℝ) : ConcaveOn ℝ (Set.Icc c c) u := by
  refine ⟨convex_Icc c c, ?_⟩
  intro x hx y hy α β _ _ hab
  have hx' : x = c := le_antisymm hx.2 hx.1
  have hy' : y = c := le_antisymm hy.2 hy.1
  rw [hx', hy']
  simp only [smul_eq_mul]
  rw [← add_mul, hab, one_mul, ← add_mul, hab, one_mul]

/-- **Theorem 2.9, S-shaped case**: `u` convex on `[a,c]`, concave on `[c,b]`, `h` star-shaped
at `0`: `3`-WRA implies WRA. -/
theorem thmB_S (a b c : ℝ) (hac : a ≤ c) (hcb : c ≤ b) (u h : ℝ → ℝ) (hu : IsUtility a b u)
    (hw : IsWeighting h) (hcx : ConvexOn ℝ (Set.Icc a c) u) (hcv : ConcaveOn ℝ (Set.Icc c b) u)
    (hSt0 : MonotoneOn (fun s => h s / s) (Set.Ioc 0 1)) : kWRA 3 a b u h → WRA a b u h :=
  thmB_3WRA a b a c le_rfl hac hcb u h hu hw (concaveOn_Icc_self u a) hcx hcv
    (fun hc => absurd hc (lt_irrefl a)) (fun _ => hSt0)

/-- **Theorem 2.9, reverse-S case**: `u` concave on `[a,c]`, convex on `[c,b]`, `h` star-shaped
at `1`: `3`-WRA implies WRA. -/
theorem thmB_RS (a b c : ℝ) (hac : a ≤ c) (hcb : c ≤ b) (u h : ℝ → ℝ) (hu : IsUtility a b u)
    (hw : IsWeighting h) (hcv : ConcaveOn ℝ (Set.Icc a c) u) (hcx : ConvexOn ℝ (Set.Icc c b) u)
    (hSt1 : MonotoneOn (fun s => (1 - h s) / (1 - s)) (Set.Ico 0 1)) :
    kWRA 3 a b u h → WRA a b u h :=
  thmB_3WRA a b c b hac hcb le_rfl u h hu hw hcv hcx (concaveOn_Icc_self u b)
    (fun _ => hSt1) (fun hc => absurd hc (lt_irrefl b))

end LPB1

namespace LPB1

/-! ## CREDIT Part B, Theorem 2.11 (pB:smooth): smoothing a weighting -/

/-- `u` is bi-Lipschitz on `I` with constants `0 < m ≤ M` (H8-note assumption (B)). -/
def BiLip (a b m M : ℝ) (u : ℝ → ℝ) : Prop :=
  0 < m ∧ m ≤ M ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, y < x →
    m * (x - y) ≤ u x - u y ∧ u x - u y ≤ M * (x - y)

lemma BiLip.le_of_le {a b m M : ℝ} {u : ℝ → ℝ} (hB : BiLip a b m M u) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hyx : y ≤ x) :
    m * (x - y) ≤ u x - u y ∧ u x - u y ≤ M * (x - y) := by
  rcases eq_or_lt_of_le hyx with h | h
  · subst h; simp
  · exact hB.2.2 x hx y hy h

lemma BiLip.mono {a b m M : ℝ} {u : ℝ → ℝ} (hB : BiLip a b m M u) :
    MonotoneOn u (Set.Icc a b) := by
  intro y hy x hx hyx
  have := (hB.le_of_le hx hy hyx).1
  nlinarith [hB.1]

/-- `V` only depends on the values of `h` at the levels of `X`. -/
lemma V_congr_levels (u h h' : ℝ → ℝ) (X : Lottery)
    (hl : ∀ y ∈ X.supp, h (X.S y) = h' (X.S y) ∧ h (X.Sgt y) = h' (X.Sgt y)) :
    V u h X = V u h' X := by
  unfold V
  apply Finset.sum_congr rfl
  intro y hy
  rw [(hl y hy).1, (hl y hy).2]

namespace Lottery
variable (X : Lottery)

lemma mean_ge_bot : X.bot ≤ X.mean := by
  unfold mean
  calc X.bot = ∑ x ∈ X.supp, X.p x * X.bot := by rw [← Finset.sum_mul, X.total, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (X.bot_le hx) (X.p_nonneg hx))

lemma mean_le_top : X.mean ≤ X.top := by
  unfold mean
  calc ∑ x ∈ X.supp, X.p x * x ≤ ∑ x ∈ X.supp, X.p x * X.top :=
        Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (X.le_top hx) (X.p_nonneg hx))
    _ = X.top := by rw [← Finset.sum_mul, X.total, one_mul]

lemma mean_mem {a b : ℝ} (hX : X.InI a b) : X.mean ∈ Set.Icc a b :=
  ⟨le_trans (hX _ X.bot_mem).1 X.mean_ge_bot, le_trans X.mean_le_top (hX _ X.top_mem).2⟩

/-- The largest value whose level `P(X ≥ x)` exceeds `θ`. -/
lemma exists_xl (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ xl ∈ X.supp, θ < X.S xl ∧ (∀ x ∈ X.supp, θ < X.S x → x ≤ xl) ∧ X.Sgt xl ≤ θ := by
  classical
  set F := X.supp.filter (fun x => θ < X.S x)
  have hbotF : X.bot ∈ F := Finset.mem_filter.2 ⟨X.bot_mem, by
    rw [X.S_eq_one_of_le (fun x hx => X.bot_le hx)]; exact hθ1⟩
  have hFne : F.Nonempty := ⟨_, hbotF⟩
  set xl := F.max' hFne
  have hxlF : xl ∈ F := Finset.max'_mem F hFne
  have hmax : ∀ x ∈ X.supp, θ < X.S x → x ≤ xl := fun x hx h =>
    Finset.le_max' F x (Finset.mem_filter.2 ⟨hx, h⟩)
  refine ⟨xl, (Finset.mem_filter.1 hxlF).1, (Finset.mem_filter.1 hxlF).2, hmax, ?_⟩
  by_cases hne : (X.supp.filter (fun x => xl < x)).Nonempty
  · set z := (X.supp.filter (fun x => xl < x)).min' hne
    have hzm := Finset.min'_mem _ hne
    have hz : z ∈ X.supp := (Finset.mem_filter.1 hzm).1
    have hxlz : xl < z := (Finset.mem_filter.1 hzm).2
    rw [X.Sgt_eq_S_of_gap hxlz (fun w hw h => Finset.min'_le _ w (Finset.mem_filter.2 ⟨hw, h⟩))]
    by_contra hc
    push Not at hc
    exact absurd (hmax z hz hc) (not_le.2 hxlz)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : X.Sgt xl = 0 := by unfold Sgt; rw [hne, Finset.sum_empty]
    rw [this]; exact hθ0

end Lottery

/-- **Lifting estimate** (proofs of H8-note Lemmas lem:S1, lem:S3).  If `H` is affine with
slope `K ≥ 0` on `(θ, 1]` and `x_l` is the largest value with level `> θ`, then lifting the mass
below `x_l` up to `x_l` (`Y = max(X, x_l)`) raises `V_H` by at least `K m (E Y - E X)`. -/
lemma lift_bound (a b m M θ K : ℝ) (u H : ℝ → ℝ) (hB : BiLip a b m M u) (hK : 0 ≤ K)
    (hH : ∀ s ∈ Set.Ioc θ 1, ∀ s' ∈ Set.Ioc θ 1, H s - H s' = K * (s - s'))
    (X : Lottery) (hX : X.InI a b) (xl : ℝ) (hxl : xl ∈ X.supp) (hSxl : θ < X.S xl) :
    V u H X + K * m * ((X.map (fun x => max x xl)).mean - X.mean) ≤
      V u H (X.map (fun x => max x xl)) := by
  have hmono : MonotoneOn (fun x => max x xl) X.supp := fun x _ y _ h => max_le_max_right xl h
  rw [X.V_map u H _ hmono, X.map_mean]
  unfold V Lottery.mean
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  rcases le_or_gt xl x with h | h
  · rw [max_eq_left h]; ring_nf; exact le_rfl
  · rw [max_eq_right h.le]
    have hS1 : θ < X.Sgt x := lt_of_lt_of_le hSxl (X.S_le_Sgt_of_lt h)
    have hS2 : θ < X.S x := lt_of_lt_of_le hS1 (X.Sgt_le_S x)
    have hπ : H (X.S x) - H (X.Sgt x) = K * X.p x := by
      rw [hH _ ⟨hS2, X.S_le_one x⟩ _ ⟨hS1, X.Sgt_le_one x⟩, X.S_sub_Sgt hx]
    have hu := (hB.le_of_le (hX xl hxl) (hX x hx) h.le).1
    have hp := X.p_nonneg hx
    rw [hπ]
    have : K * m * (X.p x * (xl - x)) ≤ K * X.p x * (u xl - u x) := by
      have := mul_le_mul_of_nonneg_left hu (mul_nonneg hK hp)
      nlinarith
    nlinarith

/-- Levels of the lifted lottery `Y = max(X, x_l)`: `1` at `x_l`, and `≤ θ` above. -/
lemma lift_levels (θ : ℝ) (X : Lottery) (xl : ℝ) (hSgt : X.Sgt xl ≤ θ) (y : ℝ)
    (hy : y ∈ (X.map (fun x => max x xl)).supp) :
    ((X.map (fun x => max x xl)).S y = 1 ∨ (X.map (fun x => max x xl)).S y ≤ θ) ∧
      (X.map (fun x => max x xl)).Sgt y ≤ θ := by
  rw [Lottery.map_supp, Finset.mem_image] at hy
  obtain ⟨x, _, rfl⟩ := hy
  have hge : xl ≤ max x xl := le_max_right _ _
  have hup : ∀ x' : ℝ, xl < max x' xl → xl < x' := by
    intro x' h
    rcases lt_max_iff.1 h with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hge with h | h
    · left
      rw [← h, Lottery.map_S]
      rw [Finset.filter_true_of_mem (fun x' _ => le_max_right x' xl)]
      exact X.total
    · right
      rw [Lottery.map_S]
      refine le_trans ?_ hSgt
      exact X.sum_filter_mono (fun x' _ hx' => hup x' (lt_of_lt_of_le h hx'))
  · rw [Lottery.map_Sgt]
    refine le_trans ?_ hSgt
    exact X.sum_filter_mono (fun x' _ hx' => hup x' (lt_of_le_of_lt hge hx'))


lemma lift_mean_ge (X : Lottery) (xl : ℝ) : X.mean ≤ (X.map (fun x => max x xl)).mean := by
  rw [X.map_mean]
  unfold Lottery.mean
  exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (le_max_left _ _) (X.p_nonneg hx))

lemma lift_InI {a b : ℝ} (X : Lottery) (hX : X.InI a b) {xl : ℝ} (hxl : xl ∈ X.supp) :
    (X.map (fun x => max x xl)).InI a b :=
  X.map_InI _ (fun x hx => ⟨le_trans (hX x hx).1 (le_max_left _ _),
    max_le (hX x hx).2 (hX xl hxl).2⟩)

/-- **Lemma S1 (a ramp into 1)**, H8-note Lemma lem:S1: replacing `h` on `(θ, 1]` by the line
`1 - L(1-s)` with `L m ≥ M` keeps `k`-WRA. -/
lemma ramp_kWRA (a b m M : ℝ) (u h : ℝ → ℝ) (hB : BiLip a b m M u) (hw : IsWeighting h)
    (k : ℕ) (hk : kWRA k a b u h) (θ L : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hL0 : 0 ≤ L)
    (hL : M ≤ L * m) :
    kWRA k a b u (fun s => if s ≤ θ then h s else 1 - L * (1 - s)) := by
  intro X hX hcard
  set H : ℝ → ℝ := fun s => if s ≤ θ then h s else 1 - L * (1 - s) with hHdef
  obtain ⟨xl, hxl, hSxl, -, hSgt⟩ := X.exists_xl θ hθ0 hθ1
  set Y := X.map (fun x => max x xl) with hY
  have hHaff : ∀ s ∈ Set.Ioc θ 1, ∀ s' ∈ Set.Ioc θ 1, H s - H s' = L * (s - s') := by
    intro s hs s' hs'
    simp only [hHdef, if_neg (not_le.2 hs.1), if_neg (not_le.2 hs'.1)]
    ring
  have hlift := lift_bound a b m M θ L u H hB hL0 hHaff X hX xl hxl hSxl
  have hVY : V u H Y = V u h Y := by
    apply V_congr_levels
    intro y hy
    obtain ⟨h1, h2⟩ := lift_levels θ X xl hSgt y hy
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | h1
      · rw [h1]; simp only [hHdef, if_neg (not_le.2 hθ1)]; rw [hw.2.2.1]; ring
      · simp only [hHdef]; rw [if_pos h1]
    · simp only [hHdef]; rw [if_pos h2]
  have hYI : Y.InI a b := lift_InI X hX hxl
  have hgY : gap u h Y ≤ 0 := hk Y hYI (le_trans (X.map_card_le _) hcard)
  have hD : X.mean ≤ Y.mean := lift_mean_ge X xl
  have hMD := (hB.le_of_le (Y.mean_mem hYI) (X.mean_mem hX) hD).2
  unfold gap at hgY ⊢
  have hm := hB.1
  have : 0 ≤ (L * m - M) * (Y.mean - X.mean) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Layer bound used for Lemma S3: if `H ≤ λ·id` at the levels above the bottom, then
`V_H(Z) ≤ u(x_1) + λ M (E Z - x_1)`. -/
lemma V_le_of_low_levels (a b m M lam : ℝ) (u H : ℝ → ℝ) (hB : BiLip a b m M u)
    (H0 : H 0 = 0) (H1 : H 1 = 1) (hlam : 0 ≤ lam)
    (Z : Lottery) (hZ : Z.InI a b) (hlow : ∀ y ∈ Z.supp, Z.bot < y → H (Z.S y) ≤ lam * Z.S y) :
    V u H Z ≤ u Z.bot + lam * M * (Z.mean - Z.bot) := by
  rw [V_layer u H Z H0 H1]
  have hmean : Z.mean = Z.bot + ∑ x ∈ Z.supp.filter (fun x => Z.bot < x), Z.S x * (x - Z.prev x) := by
    have := Z.layer id id
    simp only [id] at this
    have e : ∑ x ∈ Z.supp, (Z.S x - Z.Sgt x) * x = Z.mean := by
      unfold Lottery.mean
      apply Finset.sum_congr rfl
      intro x hx; rw [Z.S_sub_Sgt hx]
    rw [← e, this]; ring
  rw [hmean, add_sub_cancel_left, Finset.mul_sum]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro x hx
  have hx' := Finset.mem_filter.1 hx
  have hpm := Z.prev_mem_of_bot_lt hx'.2
  have hle := Z.prev_le x
  have hinc := hB.le_of_le (hZ x hx'.1) (hZ _ hpm) hle
  have hS := Z.S_nonneg x
  have h1 : H (Z.S x) * (u x - u (Z.prev x)) ≤ lam * Z.S x * (u x - u (Z.prev x)) :=
    mul_le_mul_of_nonneg_right (hlow x hx'.1 hx'.2)
      (le_trans (mul_nonneg hB.1.le (sub_nonneg.2 hle)) hinc.1)
  have h2 : lam * Z.S x * (u x - u (Z.prev x)) ≤ lam * Z.S x * (M * (x - Z.prev x)) :=
    mul_le_mul_of_nonneg_left hinc.2 (mul_nonneg hlam hS)
  nlinarith

/-- The convex weighting `h_c(s) = max(λ s, 1 - (1-s)/λ)` of Lemma S3, `λ = m/M`. -/
noncomputable def hc (lam : ℝ) : ℝ → ℝ := fun s => max (lam * s) (1 - (1 - s) / lam)

lemma hc_eq_low {lam s : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hs : s ≤ 1 / (1 + lam)) :
    hc lam s = lam * s := by
  unfold hc
  apply max_eq_left
  have hs' : s * (1 + lam) ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at hs
  have key : (1 - lam * s) * lam ≤ 1 - s := by
    nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hs')]
  have := (le_div_iff₀ hl0).2 key
  linarith

lemma hc_eq_high {lam s : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hs : 1 / (1 + lam) ≤ s) :
    hc lam s = 1 - (1 - s) / lam := by
  unfold hc
  apply max_eq_right
  have hs' : 1 ≤ s * (1 + lam) := by rwa [div_le_iff₀ (by linarith)] at hs
  have key : 1 - s ≤ (1 - lam * s) * lam := by
    nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hs')]
  have := (div_le_iff₀ hl0).2 key
  linarith

/-- **Lemma S3**, H8-note Lemma lem:S3: `(u, h_c)` is WRA for `λ = m/M`. -/
lemma hc_WRA (a b m M : ℝ) (u : ℝ → ℝ) (hB : BiLip a b m M u) : WRA a b u (hc (m / M)) := by
  intro X hX
  have hm := hB.1
  have hM : 0 < M := lt_of_lt_of_le hB.1 hB.2.1
  set lam := m / M with hlam
  have hl0 : 0 < lam := div_pos hm hM
  have hl1 : lam ≤ 1 := (div_le_one hM).2 hB.2.1
  set θ := 1 / (1 + lam) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  obtain ⟨xl, hxl, hSxl, -, hSgt⟩ := X.exists_xl θ hθ0 hθ1
  set Y := X.map (fun x => max x xl) with hY
  have hHaff : ∀ s ∈ Set.Ioc θ 1, ∀ s' ∈ Set.Ioc θ 1,
      hc lam s - hc lam s' = (1 / lam) * (s - s') := by
    intro s hs s' hs'
    rw [hc_eq_high hl0 hl1 hs.1.le, hc_eq_high hl0 hl1 hs'.1.le]
    field_simp; ring
  have hlift := lift_bound a b m M θ (1 / lam) u (hc lam) hB (by positivity) hHaff X hX xl hxl hSxl
  have hYI : Y.InI a b := lift_InI X hX hxl
  have hc0 : hc lam 0 = 0 := by rw [hc_eq_low hl0 hl1 hθ0]; ring
  have hc1 : hc lam 1 = 1 := by rw [hc_eq_high hl0 hl1 hθ1.le]; ring
  have hlow : ∀ y ∈ Y.supp, Y.bot < y → hc lam (Y.S y) ≤ lam * Y.S y := by
    intro y hy hby
    have h1 : Y.S y ≤ Y.Sgt Y.bot := Y.S_le_Sgt_of_lt hby
    have h2 := (lift_levels θ X xl hSgt Y.bot Y.bot_mem).2
    rw [hc_eq_low hl0 hl1 (le_trans h1 h2)]
  have hVY := V_le_of_low_levels a b m M lam u (hc lam) hB hc0 hc1 hl0.le Y hYI hlow
  have hlamM : lam * M = m := by rw [hlam]; field_simp
  have h1m : 1 / lam * m = M := by rw [hlam]; field_simp
  rw [hlamM] at hVY
  rw [h1m] at hlift
  have hD : X.mean ≤ Y.mean := lift_mean_ge X xl
  have hbotY : Y.bot ≤ Y.mean := Y.mean_ge_bot
  have hu1 := (hB.le_of_le (Y.mean_mem hYI) (hYI _ Y.bot_mem) hbotY).1
  have hu2 := (hB.le_of_le (Y.mean_mem hYI) (X.mean_mem hX) hD).2
  unfold gap
  linarith


/-! ### Averaging (replaces the ramps of H8-note Lemma lem:S2) -/

/-- Moving average `A(s) = (1/η) ∫_{s-η}^{s} f`. -/
noncomputable def avg (f : ℝ → ℝ) (η : ℝ) : ℝ → ℝ := fun s => (1 / η) * ∫ r in (s - η)..s, f r

lemma avg_continuous (f : ℝ → ℝ) (hf : Monotone f) (η : ℝ) : Continuous (avg f η) := by
  have hint : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hf.intervalIntegrable
  have e : ∀ s, ∫ r in (s - η)..s, f r = (∫ r in (0:ℝ)..s, f r) - ∫ r in (0:ℝ)..(s - η), f r :=
    fun s => (intervalIntegral.integral_interval_sub_left (hint 0 s) (hint 0 (s - η))).symm
  unfold avg
  simp_rw [e]
  exact continuous_const.mul ((intervalIntegral.continuous_primitive hint 0).sub
    ((intervalIntegral.continuous_primitive hint 0).comp (continuous_id.sub continuous_const)))

lemma avg_le (f : ℝ → ℝ) (hf : Monotone f) {η : ℝ} (hη : 0 < η) (s : ℝ) : avg f η s ≤ f s := by
  unfold avg
  have h1 : ∫ r in (s - η)..s, f r ≤ ∫ r in (s - η)..s, f s :=
    intervalIntegral.integral_mono_on (by linarith) hf.intervalIntegrable
      intervalIntegrable_const (fun r hr => hf hr.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, show s - (s - η) = η by ring] at h1
  calc 1 / η * ∫ r in (s - η)..s, f r ≤ 1 / η * (η * f s) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = f s := by field_simp

lemma le_avg (f : ℝ → ℝ) (hf : Monotone f) {η : ℝ} (hη : 0 < η) (s : ℝ) :
    f (s - η) ≤ avg f η s := by
  unfold avg
  have h1 : ∫ r in (s - η)..s, f (s - η) ≤ ∫ r in (s - η)..s, f r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      hf.intervalIntegrable (fun r hr => hf hr.1)
  rw [intervalIntegral.integral_const, smul_eq_mul, show s - (s - η) = η by ring] at h1
  calc f (s - η) = 1 / η * (η * f (s - η)) := by field_simp
    _ ≤ 1 / η * ∫ r in (s - η)..s, f r := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma avg_mono (f : ℝ → ℝ) (hf : Monotone f) {η : ℝ} (hη : 0 < η) : Monotone (avg f η) := by
  intro s s' hss
  unfold avg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e := intervalIntegral.integral_comp_add_right f (s' - s) (a := s - η) (b := s)
  rw [show s - η + (s' - s) = s' - η by ring, show s + (s' - s) = s' by ring] at e
  rw [← e]
  apply intervalIntegral.integral_mono_on (by linarith) hf.intervalIntegrable
  · exact (hf.comp (monotone_id.add_const (s' - s))).intervalIntegrable
  · intro r _; exact hf (by linarith)

/-- Extension of a weighting to `ℝ`: `0` below `0`, `1` above `1`. -/
noncomputable def ext01 (h : ℝ → ℝ) : ℝ → ℝ := fun r => if r < 0 then 0 else if r ≤ 1 then h r else 1

lemma ext01_mono {h : ℝ → ℝ} (hw : IsWeighting h) : Monotone (ext01 h) := by
  intro r r' hrr
  unfold ext01
  have hmaps := hw.2.2.2
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  all_goals first
    | exact le_rfl
    | linarith
    | exact (hmaps ⟨by linarith, by assumption⟩).1
    | exact (hmaps ⟨by linarith, by assumption⟩).2
    | exact hw.1 ⟨by linarith, by assumption⟩ ⟨by linarith, by assumption⟩ hrr
    | norm_num

lemma ext01_eq {h : ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) : ext01 h r = h r := by
  unfold ext01; rw [if_neg (not_lt.2 hr.1), if_pos hr.2]

/-! ### Moving mass `η` from the bottom value to the top value -/

/-- `X` with mass `η` moved from `x_1` to `x_n` (levels `S_i ↦ S_i + η`, `i ≥ 2`). -/
noncomputable def shiftMass (X : Lottery) (η : ℝ) (hη : 0 ≤ η) (hη' : η < X.p X.bot) : Lottery where
  supp := X.supp
  p := fun x => X.p x - (if x = X.bot then η else 0) + (if x = X.top then η else 0)
  pos := by
    intro x hx
    have hp := X.pos x hx
    split_ifs with h1 h2 h2
    · rw [h1]; linarith
    · rw [h1]; linarith
    · linarith
    · linarith
  total := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos X.bot_mem, if_pos X.top_mem, X.total]
    ring

lemma shiftMass_S (X : Lottery) (η : ℝ) (hη : 0 ≤ η) (hη' : η < X.p X.bot) {x : ℝ}
    (hx : X.bot < x) (hxs : x ∈ X.supp) : (shiftMass X η hη hη').S x = X.S x + η := by
  unfold Lottery.S
  show ∑ y ∈ X.supp.filter (fun y => x ≤ y),
      (X.p y - (if y = X.bot then η else 0) + (if y = X.top then η else 0)) = _
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  rw [if_neg (fun h => absurd (Finset.mem_filter.1 h).2 (not_le.2 hx)),
    if_pos (Finset.mem_filter.2 ⟨X.top_mem, X.le_top hxs⟩)]
  ring

lemma shiftMass_mean (X : Lottery) (η : ℝ) (hη : 0 ≤ η) (hη' : η < X.p X.bot) :
    (shiftMass X η hη hη').mean = X.mean + η * (X.top - X.bot) := by
  unfold Lottery.mean
  show ∑ y ∈ X.supp,
      (X.p y - (if y = X.bot then η else 0) + (if y = X.top then η else 0)) * y = _
  simp only [add_mul, sub_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos X.bot_mem, if_pos X.top_mem]
  ring

lemma V_affine (u h₁ h₂ : ℝ → ℝ) (X : Lottery) (δ : ℝ) :
    V u (fun s => (1 - δ) * h₁ s + δ * h₂ s) X = (1 - δ) * V u h₁ X + δ * V u h₂ X := by
  have := gap_affine u h₁ h₂ X δ
  unfold gap at this
  linarith

/-! ### The smoothing theorem -/

/-- **Theorem 2.11 (smoothing), general form.**  `u` bi-Lipschitz on `I`; `h` a weighting that is
constant on `[τ, 1)` for some `τ ∈ [0,1)`.  If `(u,h)` is `k`-WRA and not WRA, there is a
continuous, strictly increasing weighting `h'` such that `(u,h')` is `k`-WRA and not WRA.
(Right-continuity and finiteness of the discontinuities of `h` are not needed.) -/
theorem smoothing_general (a b m M : ℝ) (u : ℝ → ℝ) (hB : BiLip a b m M u)
    (h : ℝ → ℝ) (hw : IsWeighting h) (τ : ℝ) (hτ : τ ∈ Set.Ico (0:ℝ) 1)
    (hconst : ∀ s ∈ Set.Ico τ 1, h s = h τ) (k : ℕ) (hk : kWRA k a b u h)
    (hnot : ¬ WRA a b u h) :
    ∃ h' : ℝ → ℝ, ContinuousOn h' (Set.Icc 0 1) ∧ StrictMonoOn h' (Set.Icc 0 1) ∧
      IsWeighting h' ∧ kWRA k a b u h' ∧ ¬ WRA a b u h' := by
  classical
  -- the violating lottery
  unfold WRA at hnot
  push Not at hnot
  obtain ⟨X₀, hX₀, hgap₀⟩ := hnot
  set Δ := gap u h X₀ with hΔ
  set D := X₀.top - X₀.bot with hD
  have hD0 : 0 ≤ D := by have := X₀.bot_le X₀.top_mem; linarith
  set S₂ := X₀.Sgt X₀.bot with hS₂
  have hpb : X₀.p X₀.bot = 1 - S₂ := by
    have := X₀.S_sub_Sgt X₀.bot_mem
    rw [X₀.S_eq_one_of_le (fun x hx => X₀.bot_le hx)] at this
    linarith
  have hpb0 : 0 < X₀.p X₀.bot := X₀.pos _ X₀.bot_mem
  -- constants
  have hm := hB.1
  have hM : 0 < M := lt_of_lt_of_le hB.1 hB.2.1
  set lam := m / M with hlam
  have hl0 : 0 < lam := div_pos hm hM
  set c₀ := h τ with hc₀
  have hc₀mem : c₀ ∈ Set.Icc (0:ℝ) 1 := hw.2.2.2 ⟨hτ.1, hτ.2.le⟩
  set γ := 1 - c₀ with hγ
  have hγ0 : 0 ≤ γ := by linarith [hc₀mem.2]
  set η₁ := if γ = 0 then (1 - τ) / 2 else min (lam * γ) ((1 - τ) / 2) with hη₁
  have hτ1 : 0 < 1 - τ := by linarith [hτ.2]
  have hη₁pos : 0 < η₁ := by
    simp only [hη₁]; split_ifs with hg
    · linarith
    · exact lt_min (mul_pos hl0 (lt_of_le_of_ne hγ0 (Ne.symm hg))) (by linarith)
  have hη₁le : η₁ ≤ (1 - τ) / 2 := by
    simp only [hη₁]; split_ifs
    · exact le_rfl
    · exact min_le_right _ _
  set θ := 1 - η₁ with hθ
  have hθτ : τ < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hθ0 : 0 ≤ θ := by linarith [hτ.1]
  set L := γ / η₁ with hL
  have hL0 : 0 ≤ L := div_nonneg hγ0 hη₁pos.le
  have hLη : L * η₁ = γ := by rw [hL]; field_simp
  have hhθ : h θ = c₀ := hconst θ ⟨hθτ.le, hθ1⟩
  -- parameters η, δ
  set ε := Δ / (4 * M * (D + 1)) with hε
  have hε0 : 0 < ε := div_pos hgap₀ (by positivity)
  set η := min (θ - τ) (min ((1 - S₂) / 2) ε) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (lt_min (by linarith) hε0)
  have hηθ : η ≤ θ - τ := min_le_left _ _
  have hηS : η ≤ (1 - S₂) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hηε : η ≤ ε := le_trans (min_le_right _ _) (min_le_right _ _)
  set δ := min (1 / 2) ε with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) hε0
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδε : δ ≤ ε := min_le_right _ _
  -- the weightings
  set R : ℝ → ℝ := fun s => 1 - L * (1 - s) with hR
  set A : ℝ → ℝ := avg (ext01 h) η with hA
  set hη : ℝ → ℝ := fun s => A (min s θ) + (R (max s θ) - c₀) with hηfun
  set ht : ℝ → ℝ := fun s => if s ≤ θ then h s else 1 - L * (1 - s) with hht
  set h' : ℝ → ℝ := fun s => (1 - δ) * hη s + δ * hc lam s with hh'
  have hEmono := ext01_mono hw
  have hRθ : R θ = c₀ := by simp only [hR, hθ]; rw [show 1 - (1 - η₁) = η₁ by ring, hLη, hγ]; ring
  have hR1 : R 1 = 1 := by simp only [hR]; ring
  have hRmono : Monotone R := fun x y hxy => by simp only [hR]; nlinarith
  have hAθ : A θ = c₀ := by
    apply le_antisymm
    · calc A θ ≤ ext01 h θ := avg_le _ hEmono hη0 θ
        _ = c₀ := by rw [ext01_eq ⟨hθ0, hθ1.le⟩, hhθ]
    · calc c₀ = ext01 h (θ - η) := by
            rw [ext01_eq ⟨by linarith [hτ.1], by linarith⟩, hconst _ ⟨by linarith, by linarith⟩]
        _ ≤ A θ := le_avg _ hEmono hη0 θ
  have hηlow : ∀ s, s ≤ θ → hη s = A s := by
    intro s hs; simp only [hηfun]; rw [min_eq_left hs, max_eq_right hs, hRθ]; ring
  have hηhigh : ∀ s, θ ≤ s → hη s = R s := by
    intro s hs; simp only [hηfun]; rw [min_eq_right hs, max_eq_left hs, hAθ]; ring
  have hηcont : Continuous hη := by
    have hAc : Continuous A := avg_continuous _ hEmono η
    have hRc : Continuous R := by simp only [hR]; fun_prop
    exact (hAc.comp (continuous_id.min continuous_const)).add
      ((hRc.comp (continuous_id.max continuous_const)).sub continuous_const)
  have hηmono : Monotone hη := by
    intro x y hxy
    simp only [hηfun]
    have h1 := avg_mono _ hEmono hη0 (min_le_min_right θ hxy)
    have h2 := hRmono (max_le_max_right θ hxy)
    linarith
  have hη0' : hη 0 = 0 := by
    rw [hηlow 0 hθ0]
    apply le_antisymm
    · calc A 0 ≤ ext01 h 0 := avg_le _ hEmono hη0 0
        _ = 0 := by rw [ext01_eq ⟨le_rfl, zero_le_one⟩, hw.2.1]
    · calc (0:ℝ) = ext01 h (0 - η) := by simp only [ext01]; rw [if_pos (by linarith)]
        _ ≤ A 0 := le_avg _ hEmono hη0 0
  have hη1' : hη 1 = 1 := by rw [hηhigh 1 hθ1.le, hR1]
  -- h_η ≤ h̃ on [0,1]
  have hηle : ∀ s ∈ Set.Icc (0:ℝ) 1, hη s ≤ ht s := by
    intro s hs
    by_cases hsθ : s ≤ θ
    · rw [hηlow s hsθ]; simp only [hht]; rw [if_pos hsθ]
      calc A s ≤ ext01 h s := avg_le _ hEmono hη0 s
        _ = h s := ext01_eq hs
    · push Not at hsθ
      rw [hηhigh s hsθ.le]; simp only [hht]; rw [if_neg (not_le.2 hsθ)]
  -- shift property
  have hshift : ∀ s ∈ Set.Icc (0:ℝ) (1 - η), h s ≤ hη (s + η) := by
    intro s hs
    by_cases hsη : s + η ≤ θ
    · rw [hηlow _ hsη]
      calc h s = ext01 h (s + η - η) := by rw [add_sub_cancel_right, ext01_eq ⟨hs.1, by linarith [hs.2]⟩]
        _ ≤ A (s + η) := le_avg _ hEmono hη0 _
    · push Not at hsη
      rw [hηhigh _ hsη.le]
      have : h s ≤ c₀ := by
        by_cases hsθ : s ≤ θ
        · rw [← hhθ]; exact hw.1 ⟨hs.1, by linarith [hs.2]⟩ ⟨hθ0, hθ1.le⟩ hsθ
        · push Not at hsθ
          rw [hconst s ⟨by linarith, by linarith [hs.2]⟩]
      linarith [hRmono hsη.le, hRθ]
  -- k-WRA of h̃
  have hktilde : kWRA k a b u ht := by
    by_cases hg : γ = 0
    · have hL0' : L = 0 := by rw [hL, hg, zero_div]
      have hc1 : c₀ = 1 := by linarith
      intro X hX hcard
      have := hk X hX hcard
      have hV : V u ht X = V u h X := by
        apply V_congr_levels
        have key : ∀ s ∈ Set.Icc (0:ℝ) 1, ht s = h s := by
          intro s hs
          simp only [hht]
          split_ifs with h1
          · rfl
          · push Not at h1
            rw [hL0']
            rcases eq_or_lt_of_le hs.2 with h2 | h2
            · rw [h2, hw.2.2.1]; ring
            · rw [hconst s ⟨by linarith, h2⟩, hc1]; ring
        intro y _
        exact ⟨key _ (X.S_mem y), key _ (X.Sgt_mem y)⟩
      unfold gap at this ⊢
      rw [hV]; exact this
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hg)
      have hη₁' : η₁ ≤ lam * γ := by simp only [hη₁, if_neg hg]; exact min_le_left _ _
      apply ramp_kWRA a b m M u h hB hw k hk θ L hθ0 hθ1 hL0
      rw [hL, div_mul_eq_mul_div, le_div_iff₀ hη₁pos]
      calc M * η₁ ≤ M * (lam * γ) := mul_le_mul_of_nonneg_left hη₁' hM.le
        _ = γ * m := by rw [hlam]; field_simp
  -- basic facts on h_c
  have hl1 : lam ≤ 1 := (div_le_one hM).2 hB.2.1
  have hcmono : StrictMono (hc lam) := by
    intro x y hxy
    unfold hc
    apply max_lt
    · exact lt_max_of_lt_left (by nlinarith)
    · apply lt_max_of_lt_right
      have : (1 - y) / lam < (1 - x) / lam := div_lt_div_of_pos_right (by linarith) hl0
      linarith
  have hccont : Continuous (hc lam) := by unfold hc; fun_prop
  have hc0 : hc lam 0 = 0 := by
    rw [hc_eq_low hl0 hl1 (by positivity)]; ring
  have hc1 : hc lam 1 = 1 := by
    rw [hc_eq_high hl0 hl1 (by rw [div_le_one (by linarith)]; linarith)]; ring
  have hcnn : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ hc lam s := fun s hs =>
    le_trans (mul_nonneg hl0.le hs.1) (le_max_left _ _)
  -- h'
  have hh'0 : h' 0 = 0 := by simp only [hh']; rw [hη0', hc0]; ring
  have hh'1 : h' 1 = 1 := by simp only [hh']; rw [hη1', hc1]; ring
  have hh'strict : StrictMono h' := by
    intro x y hxy
    simp only [hh']
    have h1 := mul_le_mul_of_nonneg_left (hηmono hxy.le) (by linarith : (0:ℝ) ≤ 1 - δ)
    have h2 := mul_lt_mul_of_pos_left (hcmono hxy) hδ0
    linarith
  have hh'w : IsWeighting h' := by
    refine ⟨hh'strict.monotone.monotoneOn _, hh'0, hh'1, ?_⟩
    intro s hs
    exact ⟨hh'0 ▸ hh'strict.monotone hs.1, hh'1 ▸ hh'strict.monotone hs.2⟩
  refine ⟨h', ?_, hh'strict.strictMonoOn _, hh'w, ?_, ?_⟩
  · exact ((continuous_const.mul hηcont).add (continuous_const.mul hccont)).continuousOn
  · -- k-WRA of h'
    intro X hX hcard
    have hht0 : ht 0 = 0 := by simp only [hht]; rw [if_pos hθ0, hw.2.1]
    have hht1 : ht 1 = 1 := by simp only [hht]; rw [if_neg (not_le.2 hθ1)]; ring
    have h1 : gap u hη X ≤ 0 := by
      have hV := V_mono_h a b u hη ht X hX hB.mono hη0' hη1' hht0 hht1 hηle
      have := hktilde X hX hcard
      unfold gap at this ⊢; linarith
    have h2 : gap u (hc lam) X ≤ 0 := hc_WRA a b m M u hB X hX
    have := gap_affine u hη (hc lam) X δ
    rw [show (fun s => (1 - δ) * hη s + δ * hc lam s) = h' from rfl] at this
    rw [this]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) h1)
      (mul_nonpos_of_nonneg_of_nonpos hδ0.le h2)
  · -- not WRA
    intro hW
    have hηp : η < X₀.p X₀.bot := by rw [hpb]; linarith [X₀.Sgt_le_one X₀.bot]
    set Xη := shiftMass X₀ η hη0.le hηp with hXη
    have hXηI : Xη.InI a b := hX₀
    have hg := hW Xη hXηI
    -- V_{hη}(Xη) ≥ V_h(X₀)
    have hbot : Xη.bot = X₀.bot := rfl
    have hV1 : V u h X₀ ≤ V u hη Xη := by
      rw [V_layer u h X₀ hw.2.1 hw.2.2.1, V_layer u hη Xη hη0' hη1']
      show u X₀.bot + _ ≤ u X₀.bot + ∑ x ∈ X₀.supp.filter (fun x => X₀.bot < x),
        hη (Xη.S x) * (u x - u (X₀.prev x))
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro x hx
      have hx' := Finset.mem_filter.1 hx
      rw [shiftMass_S X₀ η hη0.le hηp hx'.2 hx'.1]
      have hpm := X₀.prev_mem_of_bot_lt hx'.2
      have hinc : 0 ≤ u x - u (X₀.prev x) :=
        sub_nonneg.2 (hB.mono (hX₀ _ hpm) (hX₀ _ hx'.1) (X₀.prev_le x))
      have hSx : X₀.S x ≤ S₂ := X₀.S_le_Sgt_of_lt hx'.2
      apply mul_le_mul_of_nonneg_right _ hinc
      exact hshift _ ⟨X₀.S_nonneg x, by linarith⟩
    have hV2 : u X₀.bot ≤ V u (hc lam) Xη := by
      rw [V_layer u (hc lam) Xη hc0 hc1]
      apply le_add_of_nonneg_right
      apply Finset.sum_nonneg
      intro x hx
      have hx' := Finset.mem_filter.1 hx
      have hpm := Xη.prev_mem_of_bot_lt hx'.2
      exact mul_nonneg (hcnn _ (Xη.S_mem x))
        (sub_nonneg.2 (hB.mono (hXηI _ hpm) (hXηI _ hx'.1) (Xη.prev_le x)))
    have hV3 : V u h X₀ ≤ u X₀.top := by
      rw [V_layer u h X₀ hw.2.1 hw.2.2.1]
      have := X₀.sum_increments u
      have hle : ∑ x ∈ X₀.supp.filter (fun x => X₀.bot < x), h (X₀.S x) * (u x - u (X₀.prev x)) ≤
          ∑ x ∈ X₀.supp.filter (fun x => X₀.bot < x), (u x - u (X₀.prev x)) := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' := Finset.mem_filter.1 hx
        have hpm := X₀.prev_mem_of_bot_lt hx'.2
        have hinc : 0 ≤ u x - u (X₀.prev x) :=
          sub_nonneg.2 (hB.mono (hX₀ _ hpm) (hX₀ _ hx'.1) (X₀.prev_le x))
        have := (hw.2.2.2 (X₀.S_mem x)).2
        exact mul_le_of_le_one_left hinc this
      linarith
    have hmeanη : Xη.mean = X₀.mean + η * D := shiftMass_mean X₀ η hη0.le hηp
    have hu1 := (hB.le_of_le (Xη.mean_mem hXηI) (X₀.mean_mem hX₀)
      (by rw [hmeanη]; linarith [mul_nonneg hη0.le hD0])).2
    have hu2 := (hB.le_of_le (hX₀ _ X₀.top_mem) (hX₀ _ X₀.bot_mem) (X₀.bot_le X₀.top_mem)).2
    have hVh' := V_affine u hη (hc lam) Xη δ
    rw [show (fun s => (1 - δ) * hη s + δ * hc lam s) = h' from rfl] at hVh'
    unfold gap at hg hΔ
    rw [hVh', hmeanη] at hg
    rw [hmeanη] at hu1
    -- final estimate
    have hMD : M * D * (δ + η) ≤ M * D * (2 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM.le hD0)
    have hεD : M * D * (2 * ε) < Δ := by
      rw [hε]
      have : M * D * (2 * (Δ / (4 * M * (D + 1)))) = Δ * (D / (2 * (D + 1))) := by
        field_simp; ring
      rw [this]
      have : D / (2 * (D + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      exact mul_lt_of_lt_one_right hgap₀ this
    have k1 : (1 - δ) * V u h X₀ ≤ (1 - δ) * V u hη Xη :=
      mul_le_mul_of_nonneg_left hV1 (by linarith)
    have k2 : δ * u X₀.bot ≤ δ * V u (hc lam) Xη := mul_le_mul_of_nonneg_left hV2 hδ0.le
    have k3 : δ * (V u h X₀ - u X₀.bot) ≤ δ * (M * D) :=
      mul_le_mul_of_nonneg_left (by rw [hD]; linarith) hδ0.le
    linarith

end LPB1

namespace LPB1

/-- **Theorem 2.11 (smoothing)** (CREDIT Part B, pB:smooth; H8-note Thm thm:S), with the CREDIT
hypotheses: `u` bi-Lipschitz on `I`; `h` a weighting, right-continuous, with finitely many
discontinuities, and constant on `[τ, 1)` for some `τ < 1`.  If `(u,h)` is `k`-WRA and not WRA,
there is a continuous strictly increasing weighting `h'` with `(u,h')` `k`-WRA and not WRA.
(Right-continuity and the finiteness of the discontinuity set are not used by the proof.) -/
theorem smoothing (a b : ℝ) (u : ℝ → ℝ) (hB : ∃ m M, BiLip a b m M u)
    (h : ℝ → ℝ) (hw : IsWeighting h)
    (_hrc : ∀ s ∈ Set.Ico (0:ℝ) 1, ContinuousWithinAt h (Set.Ici s) s)
    (_hfin : {s ∈ Set.Icc (0:ℝ) 1 | ¬ ContinuousWithinAt h (Set.Icc 0 1) s}.Finite)
    (τ : ℝ) (hτ : τ < 1) (hconst : ∀ s ∈ Set.Ico τ 1, ∀ s' ∈ Set.Ico τ 1, h s = h s')
    (k : ℕ) (hk : kWRA k a b u h) (hnot : ¬ WRA a b u h) :
    ∃ h' : ℝ → ℝ, ContinuousOn h' (Set.Icc 0 1) ∧ StrictMonoOn h' (Set.Icc 0 1) ∧
      IsWeighting h' ∧ kWRA k a b u h' ∧ ¬ WRA a b u h' := by
  obtain ⟨m, M, hB⟩ := hB
  have hτ' : max τ 0 ∈ Set.Ico (0:ℝ) 1 := ⟨le_max_right _ _, max_lt hτ zero_lt_one⟩
  refine smoothing_general a b m M u hB h hw (max τ 0) hτ' ?_ k hk hnot
  intro s hs
  exact hconst s ⟨le_trans (le_max_left _ _) hs.1, hs.2⟩ (max τ 0)
    ⟨le_max_left _ _, hτ'.2⟩

end LPB1

#print axioms LPB1.V_eq_credit
#print axioms LPB1.V_ofCredit
#print axioms LPB1.cut_lemma
#print axioms LPB1.cut_lemma_gap
#print axioms LPB1.merge_lemma
#print axioms LPB1.split_lemma
#print axioms LPB1.thmA_a
#print axioms LPB1.thmA_b
#print axioms LPB1.thmA_WRA_iff
#print axioms LPB1.thmB
#print axioms LPB1.thmB_3WRA
#print axioms LPB1.thmB_S
#print axioms LPB1.thmB_RS
#print axioms LPB1.smoothing_general
#print axioms LPB1.smoothing
