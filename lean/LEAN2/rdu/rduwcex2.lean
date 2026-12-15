/-
rdu wave 2.  CLAIM rdu:wcex2 (Proposition, two further exact instances), full statement:
(a) I=[0,8] gap 5092/211225, (b) I=[0,60] gap 669/730; u convex PL, h <= phi_u a right-continuous
step weighting, gap_h(X) > 0.  Also proved: the four values of phi_u as infima.
Main theorems: `LPB1.wcex2` (instance (a)), `LPB1.wcex3` (instance (b)).
Definitions against the document: as in rduwcex.lean (`phi I u p` = infimum of R(y,x,p) over y<x in I,
0 at 0, 1 at 1; `step3`, `max3`, `StrongForm`; V of LP-B1).  `u2,h2,X2` are instance (a), `u3,h3,X3`
instance (b).
Differences from the document: none.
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

/-! ## Lotteries given by a weakly ordered vector (proofs.tex, Lemma "layer form on a weakly
ordered list") -/

/-- `sig p n i = p_i + ... + p_{n-1}`, the level of the `i`-th point (0-indexed). -/
noncomputable def sig (p : ℕ → ℝ) (n i : ℕ) : ℝ := ∑ j ∈ Finset.Ico i n, p j

/-- A weakly ordered list `x 0 ≤ ... ≤ x (n-1)` with masses `p i ≥ 0` of total mass one. -/
structure IsVec (n : ℕ) (x p : ℕ → ℝ) : Prop where
  mono : ∀ i j, i ≤ j → j < n → x i ≤ x j
  nonneg : ∀ i < n, 0 ≤ p i
  total : ∑ i ∈ Finset.range n, p i = 1

/-- The law of the vector: equal points are added, points of mass zero are dropped. -/
noncomputable def ofVec (n : ℕ) (x p : ℕ → ℝ) (h : IsVec n x p) : Lottery where
  supp := ((Finset.range n).filter (fun i => 0 < p i)).image x
  p := fun y => ∑ i ∈ (Finset.range n).filter (fun i => x i = y), p i
  pos := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    refine lt_of_lt_of_le hi2 (Finset.single_le_sum (f := p) ?_ (Finset.mem_filter.2 ⟨hi1, rfl⟩))
    intro j hj
    exact h.nonneg j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
  total := by
    have key : ∀ y ∈ ((Finset.range n).filter (fun i => 0 < p i)).image x,
        ∑ i ∈ (Finset.range n).filter (fun i => x i = y), p i
          = ∑ i ∈ ((Finset.range n).filter (fun i => 0 < p i)).filter (fun i => x i = y), p i := by
      intro y _
      rw [Finset.filter_comm]
      refine (Finset.sum_filter_of_ne ?_).symm
      intro i hi hne
      exact lt_of_le_of_ne (h.nonneg i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)) (Ne.symm hne)
    rw [Finset.sum_congr rfl key,
      Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem x hi),
      Finset.sum_filter_of_ne, h.total]
    intro i hi hne
    exact lt_of_le_of_ne (h.nonneg i (Finset.mem_range.1 hi)) (Ne.symm hne)

variable {n : ℕ} {x p : ℕ → ℝ}

/-- Sums over the support of the law, pulled back to indices. -/
lemma ofVec_sum (h : IsVec n x p) (P : ℝ → Prop) [DecidablePred P] (g : ℝ → ℝ) :
    ∑ y ∈ (ofVec n x p h).supp.filter P, (ofVec n x p h).p y * g y
      = ∑ i ∈ (Finset.range n).filter (fun i => P (x i)), p i * g (x i) := by
  have hsupp : (ofVec n x p h).supp = ((Finset.range n).filter (fun i => 0 < p i)).image x := rfl
  have hp : ∀ y, (ofVec n x p h).p y = ∑ i ∈ (Finset.range n).filter (fun i => x i = y), p i :=
    fun _ => rfl
  set A := (Finset.range n).filter (fun i => 0 < p i ∧ P (x i)) with hA
  have h1 : (ofVec n x p h).supp.filter P = A.image x := by
    rw [hsupp, Finset.filter_image, Finset.filter_filter]
  have hnz : ∀ i ∈ Finset.range n, p i ≠ 0 → 0 < p i := fun i hi hne =>
    lt_of_le_of_ne (h.nonneg i (Finset.mem_range.1 hi)) (Ne.symm hne)
  have h2 : ∀ y ∈ A.image x, (ofVec n x p h).p y * g y
      = ∑ i ∈ A.filter (fun i => x i = y), p i * g (x i) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    have hPk : P (x k) := (Finset.mem_filter.1 hk).2.2
    rw [hp, Finset.sum_mul]
    have : ∑ i ∈ (Finset.range n).filter (fun i => x i = x k), p i * g (x k)
        = ∑ i ∈ A.filter (fun i => x i = x k), p i * g (x k) := by
      symm
      apply Finset.sum_subset
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨(Finset.mem_filter.1 hi.1).1, hi.2⟩
      · intro i hi hni
        rw [Finset.mem_filter] at hi
        by_contra hc
        apply hni
        have : p i ≠ 0 := fun h0 => hc (by rw [h0, zero_mul])
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hi.1, hnz i hi.1 this, by rw [hi.2]; exact hPk⟩, hi.2⟩
    rw [this]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [(Finset.mem_filter.1 hi).2]
  rw [h1, Finset.sum_congr rfl h2,
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem x hi)]
  apply Finset.sum_subset
  · intro i hi
    rw [Finset.mem_filter]
    exact ⟨(Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2.2⟩
  · intro i hi hni
    rw [Finset.mem_filter] at hi
    by_contra hc
    apply hni
    have : p i ≠ 0 := fun h0 => hc (by rw [h0, zero_mul])
    exact Finset.mem_filter.2 ⟨hi.1, hnz i hi.1 this, hi.2⟩

lemma ofVec_mean (h : IsVec n x p) : (ofVec n x p h).mean = ∑ i ∈ Finset.range n, p i * x i := by
  have := ofVec_sum h (fun _ => True) id
  simpa [Lottery.mean] using this

lemma ofVec_S (h : IsVec n x p) (t : ℝ) :
    (ofVec n x p h).S t = ∑ i ∈ (Finset.range n).filter (fun i => t ≤ x i), p i := by
  have := ofVec_sum h (fun y => t ≤ y) (fun _ => 1)
  simpa [Lottery.S] using this

lemma ofVec_Sgt (h : IsVec n x p) (t : ℝ) :
    (ofVec n x p h).Sgt t = ∑ i ∈ (Finset.range n).filter (fun i => t < x i), p i := by
  have := ofVec_sum h (fun y => t < y) (fun _ => 1)
  simpa [Lottery.Sgt] using this

/-- Telescoping over an upper set of indices. -/
lemma upper_tele (H : ℝ → ℝ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ i j, i ≤ j → j < n → P i → P j) :
    ∑ i ∈ (Finset.range n).filter P, (H (sig p n i) - H (sig p n (i+1)))
      = H (∑ i ∈ (Finset.range n).filter P, p i) - H 0 := by
  by_cases hne : ((Finset.range n).filter P).Nonempty
  · set k := ((Finset.range n).filter P).min' hne with hk
    have hkm := Finset.min'_mem _ hne
    rw [← hk, Finset.mem_filter, Finset.mem_range] at hkm
    have hset : (Finset.range n).filter P = Finset.Ico k n := by
      ext i
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hi, hPi⟩
        exact ⟨Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hPi⟩), hi⟩
      · rintro ⟨hki, hi⟩
        exact ⟨hi, hP k i hki hi hkm.2⟩
    rw [hset]
    have tele : ∀ m, k ≤ m →
        ∑ i ∈ Finset.Ico k m, (H (sig p n i) - H (sig p n (i+1))) = H (sig p n k) - H (sig p n m) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
    rw [tele n hkm.1.le]
    simp [sig]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- **Layer form on a weakly ordered list.**  `V_h` of the law of the vector is
`Σ_i [h(σ_i) - h(σ_{i+1})] u(x_i)`. -/
lemma ofVec_V (h : IsVec n x p) (u H : ℝ → ℝ) :
    V u H (ofVec n x p h)
      = ∑ i ∈ Finset.range n, (H (sig p n i) - H (sig p n (i+1))) * u (x i) := by
  have hw0 : ∀ i < n, p i = 0 → H (sig p n i) - H (sig p n (i+1)) = 0 := by
    intro i hi h0
    have : sig p n i = sig p n (i+1) := by
      unfold sig
      rw [Finset.sum_eq_sum_Ico_succ_bot hi, h0, zero_add]
    rw [this, sub_self]
  have hfib : ∀ y, H ((ofVec n x p h).S y) - H ((ofVec n x p h).Sgt y)
      = ∑ i ∈ (Finset.range n).filter (fun i => x i = y), (H (sig p n i) - H (sig p n (i+1))) := by
    intro y
    have e1 := upper_tele (n := n) (p := p) H (fun i => y ≤ x i)
      (fun i j hij hj hy => le_trans hy (h.mono i j hij hj))
    have e2 := upper_tele (n := n) (p := p) H (fun i => y < x i)
      (fun i j hij hj hy => lt_of_lt_of_le hy (h.mono i j hij hj))
    have hsplit : (Finset.range n).filter (fun i => y ≤ x i)
        = (Finset.range n).filter (fun i => x i = y) ∪ (Finset.range n).filter (fun i => y < x i) := by
      rw [← Finset.filter_or]
      refine Finset.filter_congr (fun i _ => ?_)
      rw [le_iff_eq_or_lt, eq_comm]
    have hdisj : Disjoint ((Finset.range n).filter (fun i => x i = y))
        ((Finset.range n).filter (fun i => y < x i)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; exact lt_irrefl _ h2
    have e3 : ∑ i ∈ (Finset.range n).filter (fun i => y ≤ x i), (H (sig p n i) - H (sig p n (i+1)))
        = ∑ i ∈ (Finset.range n).filter (fun i => x i = y), (H (sig p n i) - H (sig p n (i+1)))
          + ∑ i ∈ (Finset.range n).filter (fun i => y < x i), (H (sig p n i) - H (sig p n (i+1))) := by
      rw [hsplit, Finset.sum_union hdisj]
    rw [ofVec_S, ofVec_Sgt]
    linarith
  unfold V
  have hsupp : (ofVec n x p h).supp = ((Finset.range n).filter (fun i => 0 < p i)).image x := rfl
  set A := (Finset.range n).filter (fun i => x i ∈ (ofVec n x p h).supp) with hA
  have step : ∀ y ∈ (ofVec n x p h).supp,
      (H ((ofVec n x p h).S y) - H ((ofVec n x p h).Sgt y)) * u y
        = ∑ i ∈ A.filter (fun i => x i = y), (H (sig p n i) - H (sig p n (i+1))) * u (x i) := by
    intro y hy
    rw [hfib y, Finset.sum_mul]
    have : (Finset.range n).filter (fun i => x i = y) = A.filter (fun i => x i = y) := by
      rw [hA, Finset.filter_filter]
      refine Finset.filter_congr (fun i _ => ?_)
      constructor
      · intro e; exact ⟨e ▸ hy, e⟩
      · intro e; exact e.2
    rw [this]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [(Finset.mem_filter.1 hi).2]
  rw [Finset.sum_congr rfl step,
    Finset.sum_fiberwise_of_maps_to (fun i hi => (Finset.mem_filter.1 hi).2)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hni
  have hp0 : p i = 0 := by
    by_contra hc
    apply hni
    refine Finset.mem_filter.2 ⟨hi, ?_⟩
    rw [hsupp]
    exact Finset.mem_image_of_mem x (Finset.mem_filter.2
      ⟨hi, lt_of_le_of_ne (h.nonneg i (Finset.mem_range.1 hi)) (Ne.symm hc)⟩)
  rw [hw0 i (Finset.mem_range.1 hi) hp0, zero_mul]

lemma ofVec_supp_mem (h : IsVec n x p) {y : ℝ} (hy : y ∈ (ofVec n x p h).supp) :
    ∃ i < n, x i = y := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨i, Finset.mem_range.1 (Finset.mem_filter.1 hi).1, rfl⟩

lemma ofVec_InI (h : IsVec n x p) {a b : ℝ} (hx : ∀ i < n, x i ∈ Set.Icc a b) :
    (ofVec n x p h).InI a b := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := ofVec_supp_mem h hy
  exact hx i hi

lemma ofVec_card (h : IsVec n x p) : (ofVec n x p h).supp.card ≤ ((Finset.range n).image x).card :=
  Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))

/-- Every lottery with at most `k` values is the law of a weakly ordered list of length `k`. -/
lemma exists_vec (X : Lottery) (k : ℕ) (hk : X.supp.card ≤ k) :
    ∃ (x p : ℕ → ℝ), IsVec k x p ∧ (∀ i < k, x i ∈ X.supp) ∧
      X.mean = ∑ i ∈ Finset.range k, p i * x i ∧
      ∀ u H : ℝ → ℝ, V u H X
        = ∑ i ∈ Finset.range k, (H (sig p k i) - H (sig p k (i+1))) * u (x i) := by
  classical
  set m := X.supp.card with hm
  have hm0 : 0 < m := Finset.card_pos.2 X.supp_nonempty
  set e := X.supp.orderEmbOfFin hm.symm with he
  set x : ℕ → ℝ := fun i => e ⟨min i (m-1), by omega⟩ with hx
  set p : ℕ → ℝ := fun i => if i < m then X.p (x i) else 0 with hp
  have hmem : ∀ i, x i ∈ X.supp := fun i => Finset.orderEmbOfFin_mem _ _ _
  have himg : (Finset.range m).image x = X.supp := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
      exact hmem i
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      have hi' : i < m := by simpa using hi
      have hj' : j < m := by simpa using hj
      have := e.injective hij
      rw [Fin.mk.injEq] at this
      omega
  have hinj : Set.InjOn x (Finset.range m) :=
    Finset.injOn_of_card_image_eq (by rw [himg, Finset.card_range])
  have hsum : ∀ g : ℝ → ℝ, ∑ i ∈ Finset.range k, p i * g (x i) = ∑ y ∈ X.supp, X.p y * g y := by
    intro g
    have : ∑ i ∈ Finset.range k, p i * g (x i) = ∑ i ∈ Finset.range m, X.p (x i) * g (x i) := by
      rw [← Finset.sum_subset (Finset.range_mono hk)]
      · refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [hp, if_pos (Finset.mem_range.1 hi)]
      · intro i _ hi
        simp only [hp, if_neg (show ¬ i < m by simpa using hi), zero_mul]
    rw [this, ← himg, Finset.sum_image hinj]
  have hvec : IsVec k x p := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij _
      apply e.monotone
      show min i (m-1) ≤ min j (m-1)
      omega
    · intro i _
      simp only [hp]
      split
      · exact (X.pos _ (hmem i)).le
      · exact le_rfl
    · have := hsum (fun _ => 1)
      simpa [X.total] using this
  have hX : ∀ y ∈ (ofVec k x p hvec).supp, y ∈ X.supp := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := ofVec_supp_mem hvec hy
    exact hmem i
  have hpeq : ∀ y ∈ X.supp, (ofVec k x p hvec).p y = X.p y := by
    intro y hy
    have h1 := hsum (fun z => if z = y then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h1
    rw [← Finset.sum_filter, Finset.sum_ite_eq' X.supp y, if_pos hy] at h1
    exact h1
  have hsupp : (ofVec k x p hvec).supp = X.supp := by
    apply Finset.Subset.antisymm hX
    intro y hy
    have h0 : 0 < (ofVec k x p hvec).p y := by rw [hpeq y hy]; exact X.pos y hy
    have : ∃ i ∈ (Finset.range k).filter (fun i => x i = y), 0 < p i := by
      by_contra hc
      push Not at hc
      exact absurd (Finset.sum_nonpos hc) (not_le.2 h0)
    obtain ⟨i, hi, hpi⟩ := this
    obtain ⟨hik, rfl⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_image_of_mem x (Finset.mem_filter.2 ⟨hik, hpi⟩)
  have hS : ∀ t, (ofVec k x p hvec).S t = X.S t := by
    intro t
    unfold Lottery.S
    rw [hsupp]
    exact Finset.sum_congr rfl (fun y hy => hpeq y (Finset.mem_filter.1 hy).1)
  have hSgt : ∀ t, (ofVec k x p hvec).Sgt t = X.Sgt t := by
    intro t
    unfold Lottery.Sgt
    rw [hsupp]
    exact Finset.sum_congr rfl (fun y hy => hpeq y (Finset.mem_filter.1 hy).1)
  refine ⟨x, p, hvec, fun i _ => hmem i, ?_, ?_⟩
  · have := hsum id
    simpa [Lottery.mean] using this.symm
  · intro u H
    rw [← ofVec_V hvec]
    unfold V
    rw [hsupp]
    exact Finset.sum_congr rfl (fun y _ => by rw [hS, hSgt])

end LPB1

namespace LPB1

/-! ## `φ_u`, WRA on a general interval, two-point lotteries -/

/-- WRA on a set `I` of outcomes: every finite lottery with values in `I` has gap `≤ 0`. -/
def WRAon (I : Set ℝ) (u h : ℝ → ℝ) : Prop :=
  ∀ X : Lottery, (∀ x ∈ X.supp, x ∈ I) → gap u h X ≤ 0

/-- `k`-WRA on a set `I`. -/
def kWRAon (k : ℕ) (I : Set ℝ) (u h : ℝ → ℝ) : Prop :=
  ∀ X : Lottery, (∀ x ∈ X.supp, x ∈ I) → X.supp.card ≤ k → gap u h X ≤ 0

lemma WRAon_Icc (a b : ℝ) (u h : ℝ → ℝ) : WRAon (Set.Icc a b) u h ↔ WRA a b u h := Iff.rfl

lemma kWRAon_Icc (k : ℕ) (a b : ℝ) (u h : ℝ → ℝ) :
    kWRAon k (Set.Icc a b) u h ↔ kWRA k a b u h := Iff.rfl

/-- `R(y,x,p) = (u(y+p(x-y)) - u y) / (u x - u y)`. -/
noncomputable def Rr (u : ℝ → ℝ) (y x p : ℝ) : ℝ := (u (y + p * (x - y)) - u y) / (u x - u y)

/-- The set whose infimum is `φ_u(p)`. -/
def Rset (I : Set ℝ) (u : ℝ → ℝ) (p : ℝ) : Set ℝ :=
  {r | ∃ y ∈ I, ∃ x ∈ I, y < x ∧ r = Rr u y x p}

/-- `φ_u`: `0` at `0`, `1` at `1`, the infimum of `R(·,·,p)` inside.  (Outside `[0,1]` it is
continued by `0` and `1`.) -/
noncomputable def phi (I : Set ℝ) (u : ℝ → ℝ) (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else if 1 ≤ p then 1 else sInf (Rset I u p)

/-- `I` is an interval with non-empty interior. -/
def IsInterval (I : Set ℝ) : Prop := I.OrdConnected ∧ ∃ y ∈ I, ∃ x ∈ I, y < x

lemma IsInterval.Icc {a b : ℝ} (h : a < b) : IsInterval (Set.Icc a b) :=
  ⟨Set.ordConnected_Icc, a, ⟨le_rfl, h.le⟩, b, ⟨h.le, le_rfl⟩, h⟩

lemma mid_mem {I : Set ℝ} (hI : I.OrdConnected) {y x p : ℝ} (hy : y ∈ I) (hx : x ∈ I) (hyx : y ≤ x)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : y + p * (x - y) ∈ I :=
  hI.out hy hx ⟨by nlinarith, by nlinarith⟩

lemma Rr_nonneg {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {y x p : ℝ}
    (hy : y ∈ I) (hx : x ∈ I) (hyx : y < x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ Rr u y x p := by
  have hm := mid_mem hI hy hx hyx.le hp0 hp1
  refine div_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 (hu hy hx hyx).le)
  exact hu.monotoneOn hy hm (by nlinarith)

lemma Rr_le_one {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {y x p : ℝ}
    (hy : y ∈ I) (hx : x ∈ I) (hyx : y < x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Rr u y x p ≤ 1 := by
  have hm := mid_mem hI hy hx hyx.le hp0 hp1
  unfold Rr
  rw [div_le_one (sub_pos.2 (hu hy hx hyx))]
  have := hu.monotoneOn hm hx (by nlinarith)
  linarith

lemma Rr_mono {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {y x p q : ℝ}
    (hy : y ∈ I) (hx : x ∈ I) (hyx : y < x) (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    Rr u y x p ≤ Rr u y x q := by
  have hm := mid_mem hI hy hx hyx.le hp0 (le_trans hpq hq1)
  have hm' := mid_mem hI hy hx hyx.le (le_trans hp0 hpq) hq1
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.2 (hu hy hx hyx).le)
  have := hu.monotoneOn hm hm' (by nlinarith)
  linarith

lemma Rset_nonempty {I : Set ℝ} (hI : IsInterval I) (u : ℝ → ℝ) (p : ℝ) : (Rset I u p).Nonempty := by
  obtain ⟨y, hy, x, hx, h⟩ := hI.2
  exact ⟨_, y, hy, x, hx, h, rfl⟩

lemma Rset_bdd {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : BddBelow (Rset I u p) := by
  refine ⟨0, ?_⟩
  rintro r ⟨y, hy, x, hx, h, rfl⟩
  exact Rr_nonneg hI hu hy hx h hp0 hp1

lemma phi_inner {I : Set ℝ} {u : ℝ → ℝ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    phi I u p = sInf (Rset I u p) := by
  unfold phi
  rw [if_neg (not_le.2 hp0), if_neg (not_le.2 hp1)]

@[simp] lemma phi_zero (I : Set ℝ) (u : ℝ → ℝ) : phi I u 0 = 0 := by simp [phi]

@[simp] lemma phi_one (I : Set ℝ) (u : ℝ → ℝ) : phi I u 1 = 1 := by simp [phi]

lemma phi_le_Rr {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {y x p : ℝ}
    (hy : y ∈ I) (hx : x ∈ I) (hyx : y < x) (hp0 : 0 < p) (hp1 : p < 1) :
    phi I u p ≤ Rr u y x p := by
  rw [phi_inner hp0 hp1]
  exact csInf_le (Rset_bdd hI hu hp0.le hp1.le) ⟨y, hy, x, hx, hyx, rfl⟩

lemma le_phi {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (h : ∀ y ∈ I, ∀ x ∈ I, y < x → c ≤ Rr u y x p) : c ≤ phi I u p := by
  rw [phi_inner hp0 hp1]
  refine le_csInf (Rset_nonempty hI u p) ?_
  rintro r ⟨y, hy, x, hx, hyx, rfl⟩
  exact h y hy x hx hyx

lemma phi_nonneg {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ phi I u p := by
  rcases eq_or_lt_of_le hp0 with h | h
  · simp [← h]
  rcases eq_or_lt_of_le hp1 with h' | h'
  · simp [h']
  exact le_phi hI h h' (fun y hy x hx hyx => Rr_nonneg hI.1 hu hy hx hyx hp0 hp1)

lemma phi_le_one {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : phi I u p ≤ 1 := by
  rcases eq_or_lt_of_le hp0 with h | h
  · simp [← h]
  rcases eq_or_lt_of_le hp1 with h' | h'
  · simp [h']
  obtain ⟨y, hy, x, hx, hyx⟩ := hI.2
  exact le_trans (phi_le_Rr hI.1 hu hy hx hyx h h') (Rr_le_one hI.1 hu hy hx hyx hp0 hp1)

/-- (F2) `φ_u` is a weighting. -/
lemma phi_isWeighting {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I) :
    IsWeighting (phi I u) := by
  refine ⟨?_, phi_zero I u, phi_one I u,
    fun p hp => ⟨phi_nonneg hI hu hp.1 hp.2, phi_le_one hI hu hp.1 hp.2⟩⟩
  intro p hp q hq hpq
  rcases eq_or_lt_of_le hp.1 with h | h
  · rw [← h, phi_zero]; exact phi_nonneg hI hu hq.1 hq.2
  rcases eq_or_lt_of_le hq.2 with h' | h'
  · rw [h', phi_one]; exact phi_le_one hI hu hp.1 hp.2
  have hp1 : p < 1 := lt_of_le_of_lt hpq h'
  have hq0 : 0 < q := lt_of_lt_of_le h hpq
  refine le_phi hI hq0 h' (fun y hy x hx hyx => ?_)
  exact le_trans (phi_le_Rr hI.1 hu hy hx hyx h hp1) (Rr_mono hI.1 hu hy hx hyx hp.1 hpq hq.2)

/-! ### Two-point lotteries -/

/-- The lottery with values `y < x` and `P(x) = p ∈ (0,1)`. -/
noncomputable def two (y x p : ℝ) (hyx : y < x) (hp0 : 0 < p) (hp1 : p < 1) : Lottery where
  supp := {y, x}
  p := fun t => if t = x then p else 1 - p
  pos := by
    intro t _
    split_ifs
    · exact hp0
    · linarith
  total := by
    rw [Finset.sum_pair hyx.ne, if_neg hyx.ne, if_pos rfl]; ring

lemma two_mean (y x p : ℝ) (hyx : y < x) (hp0 : 0 < p) (hp1 : p < 1) :
    (two y x p hyx hp0 hp1).mean = y + p * (x - y) := by
  unfold Lottery.mean two
  simp only []
  rw [Finset.sum_pair hyx.ne, if_neg hyx.ne, if_pos rfl]; ring

lemma two_V (y x p : ℝ) (hyx : y < x) (hp0 : 0 < p) (hp1 : p < 1) (u h : ℝ → ℝ)
    (h0 : h 0 = 0) (h1 : h 1 = 1) : V u h (two y x p hyx hp0 hp1) = u y + h p * (u x - u y) := by
  set X := two y x p hyx hp0 hp1 with hX
  have e1 : X.S y = 1 := by
    refine X.S_eq_one_of_le (fun t ht => ?_)
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact le_rfl
    · rw [Finset.mem_singleton.1 ht]; exact hyx.le
  have e2 : X.Sgt x = 0 := by
    refine X.Sgt_eq_zero_of_ge (fun t ht => ?_)
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hyx.le
    · rw [Finset.mem_singleton.1 ht]
  have hxm : x ∈ X.supp := Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
  have e3 : X.S x = p := by
    have h' := X.S_sub_Sgt hxm
    rw [e2, sub_zero] at h'
    rw [h']
    show (if x = x then p else 1 - p) = p
    rw [if_pos rfl]
  have e4 : X.Sgt y = p := by
    rw [X.Sgt_eq_S_of_gap hyx, e3]
    intro w hw hyw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact absurd hyw (lt_irrefl _)
    · rw [Finset.mem_singleton.1 hw]
  unfold V
  have hs : X.supp = {y, x} := rfl
  rw [hs, Finset.sum_pair hyx.ne, e1, e2, e3, e4, h0, h1]
  ring

/-- Every lottery with at most two values is a point or a two-point lottery (as far as `V`, `E`
are concerned). -/
lemma card_le_two (X : Lottery) (hX : X.supp.card ≤ 2) (u h : ℝ → ℝ) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    gap u h X = 0 ∨ ∃ y ∈ X.supp, ∃ x ∈ X.supp, ∃ p, ∃ (hyx : y < x) (hp0 : 0 < p) (hp1 : p < 1),
      gap u h X = gap u h (two y x p hyx hp0 hp1) := by
  have hne := X.supp_nonempty
  have hc : X.supp.card = 1 ∨ X.supp.card = 2 := by
    have := Finset.card_pos.2 hne; omega
  rcases hc with hc | hc
  · left
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
    have hpa : X.p a = 1 := by
      have := X.total; rwa [ha, Finset.sum_singleton] at this
    have e1 : X.S a = 1 := X.S_eq_one_of_le (fun t ht => by
      rw [ha, Finset.mem_singleton] at ht; rw [ht])
    have e2 : X.Sgt a = 0 := X.Sgt_eq_zero_of_ge (fun t ht => by
      rw [ha, Finset.mem_singleton] at ht; rw [ht])
    unfold gap V Lottery.mean
    rw [ha, Finset.sum_singleton, Finset.sum_singleton, e1, e2, h0, h1, hpa]
    simp
  · right
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 hc
    obtain ⟨y, x, hyx, hs⟩ : ∃ y x, y < x ∧ X.supp = {y, x} := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, h, hs⟩
      · exact ⟨b, a, h, by rw [hs, Finset.pair_comm]⟩
    have hym : y ∈ X.supp := by rw [hs]; exact Finset.mem_insert_self _ _
    have hxm : x ∈ X.supp := by rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
    have htot : X.p y + X.p x = 1 := by
      have := X.total; rwa [hs, Finset.sum_pair hyx.ne] at this
    have hpx : 0 < X.p x := X.pos x hxm
    have hpx1 : X.p x < 1 := by linarith [X.pos y hym]
    refine ⟨y, hym, x, hxm, X.p x, hyx, hpx, hpx1, ?_⟩
    have em : X.mean = (two y x (X.p x) hyx hpx hpx1).mean := by
      rw [two_mean]
      unfold Lottery.mean
      rw [hs, Finset.sum_pair hyx.ne]
      have : X.p y = 1 - X.p x := by linarith
      rw [this]; ring
    have eV : V u h X = V u h (two y x (X.p x) hyx hpx hpx1) := by
      unfold V
      have hs' : (two y x (X.p x) hyx hpx hpx1).supp = X.supp := hs.symm
      rw [hs']
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have hp : ∀ s ∈ X.supp, (two y x (X.p x) hyx hpx hpx1).p s = X.p s := by
        intro s hsm
        show (if s = x then X.p x else 1 - X.p x) = X.p s
        rw [hs] at hsm
        rcases Finset.mem_insert.1 hsm with rfl | hsm
        · rw [if_neg hyx.ne]; linarith
        · rw [Finset.mem_singleton.1 hsm, if_pos rfl]
      have eS : ∀ s, (two y x (X.p x) hyx hpx hpx1).S s = X.S s := by
        intro s
        unfold Lottery.S
        rw [hs']
        exact Finset.sum_congr rfl (fun r hr => hp r (Finset.mem_filter.1 hr).1)
      have eG : ∀ s, (two y x (X.p x) hyx hpx hpx1).Sgt s = X.Sgt s := by
        intro s
        unfold Lottery.Sgt
        rw [hs']
        exact Finset.sum_congr rfl (fun r hr => hp r (Finset.mem_filter.1 hr).1)
      rw [eS, eG]
    unfold gap
    rw [em, eV]

/-- (F4), product form: `2`-WRA iff `h p · (u x - u y) ≤ u(y+p(x-y)) - u y` on all pairs. -/
lemma two_WRA_iff_pairs {I : Set ℝ} (u h : ℝ → ℝ) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    kWRAon 2 I u h ↔ ∀ y ∈ I, ∀ x ∈ I, y < x → ∀ p, 0 < p → p < 1 →
      u y + h p * (u x - u y) ≤ u (y + p * (x - y)) := by
  constructor
  · intro H y hy x hx hyx p hp0 hp1
    have := H (two y x p hyx hp0 hp1) (fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hy
      · rw [Finset.mem_singleton.1 ht]; exact hx) (by
        show ({y, x} : Finset ℝ).card ≤ 2
        exact Finset.card_le_two)
    unfold gap at this
    rw [two_V y x p hyx hp0 hp1 u h h0 h1, two_mean] at this
    linarith
  · intro H X hX hc
    rcases card_le_two X hc u h h0 h1 with e | ⟨y, hy, x, hx, p, hyx, hp0, hp1, e⟩
    · rw [e]
    · rw [e]
      unfold gap
      rw [two_V y x p hyx hp0 hp1 u h h0 h1, two_mean]
      have := H y (hX y hy) x (hX x hx) hyx p hp0 hp1
      linarith

/-- (F4): `2`-WRA holds iff `h ≤ φ_u` on `[0,1]`. -/
lemma two_WRA_iff {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {h : ℝ → ℝ}
    (hw : IsWeighting h) : kWRAon 2 I u h ↔ ∀ p ∈ Set.Icc (0:ℝ) 1, h p ≤ phi I u p := by
  rw [two_WRA_iff_pairs u h hw.2.1 hw.2.2.1]
  constructor
  · intro H p hp
    rcases eq_or_lt_of_le hp.1 with e | hp0
    · rw [← e, phi_zero, hw.2.1]
    rcases eq_or_lt_of_le hp.2 with e | hp1
    · rw [e, phi_one, hw.2.2.1]
    refine le_phi hI hp0 hp1 (fun y hy x hx hyx => ?_)
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (hu hy hx hyx))]
    have := H y hy x hx hyx p hp0 hp1
    linarith
  · intro H y hy x hx hyx p hp0 hp1
    have h2 := le_trans (H p ⟨hp0.le, hp1.le⟩) (phi_le_Rr hI.1 hu hy hx hyx hp0 hp1)
    unfold Rr at h2
    rw [le_div_iff₀ (sub_pos.2 (hu hy hx hyx))] at h2
    linarith

lemma WRAon.kWRAon {I : Set ℝ} {u h : ℝ → ℝ} (H : WRAon I u h) (k : ℕ) : kWRAon k I u h :=
  fun X hX _ => H X hX

/-- The strong form holds for `u`: `W_u = {h weighting : h ≤ φ_u}`. -/
def StrongForm (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ h, IsWeighting h → (WRAon I u h ↔ ∀ p ∈ Set.Icc (0:ℝ) 1, h p ≤ phi I u p)

lemma V_mono_on {I : Set ℝ} (hI : I.OrdConnected) {u : ℝ → ℝ} (hu : MonotoneOn u I) {h₁ h₂ : ℝ → ℝ}
    (hw1 : IsWeighting h₁) (hw2 : IsWeighting h₂) (hle : ∀ s ∈ Set.Icc (0:ℝ) 1, h₁ s ≤ h₂ s)
    (X : Lottery) (hX : ∀ x ∈ X.supp, x ∈ I) : V u h₁ X ≤ V u h₂ X := by
  refine V_mono_h X.bot X.top u h₁ h₂ X (fun x hx => ⟨X.bot_le hx, X.le_top hx⟩)
    (hu.mono ?_) hw1.2.1 hw1.2.2.1 hw2.2.1 hw2.2.2.1 hle
  exact hI.out (hX _ X.bot_mem) (hX _ X.top_mem)

/-- The strong form holds iff `(u, φ_u)` is WRA. -/
lemma strongForm_iff {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I) :
    StrongForm I u ↔ WRAon I u (phi I u) := by
  have hf := phi_isWeighting hI hu
  constructor
  · intro H
    exact (H _ hf).2 (fun p _ => le_rfl)
  · intro H h hw
    constructor
    · intro G
      exact (two_WRA_iff hI hu hw).1 (G.kWRAon 2)
    · intro hle X hX
      have := V_mono_on hI.1 hu.monotoneOn hw hf hle X hX
      have h' := H X hX
      unfold gap at h' ⊢
      linarith

end LPB1

namespace LPB1

/-! ## Step weightings with two jumps below `1` -/

noncomputable def step3 (a b α β : ℝ) : ℝ → ℝ :=
  fun p => if p < a then 0 else if p < b then α else if p < 1 then β else 1

section
variable {a b α β : ℝ}

lemma step3_isWeighting (ha : 0 < a) (hab : a < b) (hb : b < 1) (h0 : 0 ≤ α) (h1 : α ≤ β)
    (h2 : β ≤ 1) : IsWeighting (step3 a b α β) := by
  have hmono : Monotone (step3 a b α β) := by
    intro s t hst
    unfold step3
    split_ifs <;> linarith
  refine ⟨hmono.monotoneOn _, ?_, ?_, fun s _ => ?_⟩
  · unfold step3; rw [if_pos ha]
  · unfold step3
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
  · unfold step3
    constructor <;> split_ifs <;> linarith

lemma step3_rightCont (s : ℝ) : ContinuousWithinAt (step3 a b α β) (Set.Ici s) s := by
  have : ∀ᶠ t in nhdsWithin s (Set.Ici s), step3 a b α β t = step3 a b α β s := by
    have key : ∀ c : ℝ, ∀ᶠ t in nhdsWithin s (Set.Ici s), (t < c ↔ s < c) := by
      intro c
      by_cases h : s < c
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with t ht
        exact ⟨fun _ => h, fun _ => ht⟩
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact ⟨fun h' => absurd (lt_of_le_of_lt (Set.mem_Ici.1 ht) h') h, fun h' => absurd h' h⟩
    filter_upwards [key a, key b, key 1] with t h1 h2 h3
    unfold step3
    simp only [h1, h2, h3]
  exact tendsto_nhds_of_eventually_eq this

lemma step3_le_phi {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (ea : phi I u a = α) (eb : phi I u b = β) :
    ∀ p ∈ Set.Icc (0:ℝ) 1, step3 a b α β p ≤ phi I u p := by
  intro p hp
  have W := phi_isWeighting hI hu
  unfold step3
  split_ifs with h1 h2 h3
  · exact phi_nonneg hI hu hp.1 hp.2
  · rw [← ea]; exact W.1 ⟨ha.le, by linarith⟩ hp (not_lt.1 h1)
  · rw [← eb]; exact W.1 ⟨by linarith, hb.le⟩ hp (not_lt.1 h2)
  · have : p = 1 := le_antisymm hp.2 (not_lt.1 h3)
    rw [this, phi_one]

end

/-! ## Three-piece convex utilities `max(t, s t - c, s' t - c')` -/

noncomputable def max3 (s₂ c₂ s₃ c₃ : ℝ) : ℝ → ℝ := fun t => max t (max (s₂ * t - c₂) (s₃ * t - c₃))

lemma max3_ge (s₂ c₂ s₃ c₃ t : ℝ) :
    t ≤ max3 s₂ c₂ s₃ c₃ t ∧ s₂ * t - c₂ ≤ max3 s₂ c₂ s₃ c₃ t ∧
      s₃ * t - c₃ ≤ max3 s₂ c₂ s₃ c₃ t :=
  ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

lemma max3_cases (s₂ c₂ s₃ c₃ t : ℝ) :
    max3 s₂ c₂ s₃ c₃ t = t ∨ max3 s₂ c₂ s₃ c₃ t = s₂ * t - c₂ ∨
      max3 s₂ c₂ s₃ c₃ t = s₃ * t - c₃ := by
  unfold max3
  rcases max_choice (s₂ * t - c₂) (s₃ * t - c₃) with h | h <;> rw [h]
  · rcases max_choice t (s₂ * t - c₂) with h' | h' <;> rw [h'] <;> tauto
  · rcases max_choice t (s₃ * t - c₃) with h' | h' <;> rw [h'] <;> tauto

lemma max3_strictMono {s₂ c₂ s₃ c₃ : ℝ} (h2 : 0 < s₂) (h3 : 0 < s₃) :
    StrictMono (max3 s₂ c₂ s₃ c₃) := by
  intro s t hst
  have G := max3_ge s₂ c₂ s₃ c₃ t
  rcases max3_cases s₂ c₂ s₃ c₃ s with h | h | h <;> rw [h]
  · linarith [G.1]
  · nlinarith [G.2.1]
  · nlinarith [G.2.2]

lemma max3_continuous (s₂ c₂ s₃ c₃ : ℝ) : Continuous (max3 s₂ c₂ s₃ c₃) := by
  unfold max3; fun_prop

lemma max3_convex (s₂ c₂ s₃ c₃ : ℝ) : ConvexOn ℝ Set.univ (max3 s₂ c₂ s₃ c₃) := by
  have aff : ∀ s c : ℝ, ConvexOn ℝ Set.univ (fun t : ℝ => s * t - c) := by
    intro s c
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    have : b = 1 - a := by linarith
    subst this
    simp only [smul_eq_mul]; ring
  exact (convexOn_id convex_univ).sup ((aff s₂ c₂).sup (aff s₃ c₃))

/-! ## The three-value lottery -/

noncomputable def v3 (x y z : ℝ) : ℕ → ℝ := fun i => if i = 0 then x else if i = 1 then y else z

lemma v3_isVec {x y z p q r : ℝ} (h1 : x ≤ y) (h2 : y ≤ z) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : p + q + r = 1) : IsVec 3 (v3 x y z) (v3 p q r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · have : i = 0 := by omega
      subst this; exact le_rfl
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> simp [v3] <;> linarith
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [v3] <;> linarith
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [v3] <;> assumption
  · simp [Finset.sum_range_succ, v3]; linarith

lemma v3_V {x y z p q r : ℝ} (H : IsVec 3 (v3 x y z) (v3 p q r)) (u h : ℝ → ℝ) (e : p + q + r = 1) :
    V u h (ofVec 3 (v3 x y z) (v3 p q r) H) =
      (h 1 - h (q + r)) * u x + (h (q + r) - h r) * u y + (h r - h 0) * u z := by
  rw [ofVec_V]
  have s0 : sig (v3 p q r) 3 0 = 1 := by
    unfold sig
    rw [← e]
    simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, v3]
  have s1 : sig (v3 p q r) 3 1 = q + r := by
    unfold sig
    simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, v3]
  have s2 : sig (v3 p q r) 3 2 = r := by
    unfold sig
    simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, v3]
  have s3 : sig (v3 p q r) 3 3 = 0 := by simp [sig]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, s0, s1, s2, s3]
  simp [v3]

lemma v3_mean {x y z p q r : ℝ} (H : IsVec 3 (v3 x y z) (v3 p q r)) :
    (ofVec 3 (v3 x y z) (v3 p q r) H).mean = p * x + q * y + r * z := by
  rw [ofVec_mean]
  simp [Finset.sum_range_succ, v3]

lemma v3_in {x y z p q r a b : ℝ} (H : IsVec 3 (v3 x y z) (v3 p q r)) (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) :
    (ofVec 3 (v3 x y z) (v3 p q r) H).InI a b := by
  refine ofVec_InI H (fun i hi => ?_)
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simpa [v3]

lemma v3_card {x y z p q r : ℝ} (H : IsVec 3 (v3 x y z) (v3 p q r)) :
    (ofVec 3 (v3 x y z) (v3 p q r) H).supp.card ≤ 3 :=
  le_trans (ofVec_card H) (le_trans Finset.card_image_le (by simp))

end LPB1

namespace LPB1

noncomputable def u2 : ℝ → ℝ := max3 2 1 4 15
noncomputable def h2 : ℝ → ℝ := step3 (6/7) (23/25) (89/119) (299/355)

lemma u2_mono : StrictMono u2 := max3_strictMono (by norm_num) (by norm_num)

lemma u2_pieces : (∀ t ∈ Set.Icc (0:ℝ) 1, u2 t = t) ∧
    (∀ t ∈ Set.Icc (1:ℝ) 7, u2 t = 2 * t - 1) ∧
    (∀ t ∈ Set.Icc (7:ℝ) 8, u2 t = 4 * t - 15) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩ <;> obtain ⟨a, b⟩ := ht <;>
    have G := max3_ge 2 1 4 15 t <;>
    rcases max3_cases 2 1 4 15 t with e | e | e <;> unfold u2 <;>
    linarith [G.1, G.2.1, G.2.2]

lemma u2_bound_a (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 8) :
    u2 y + (89/119) * (u2 x - u2 y) ≤ u2 (y + (6/7) * (x - y)) := by
  unfold u2
  have Z := max3_ge 2 1 4 15 (y + (6/7) * (x - y))
  have Y := max3_ge 2 1 4 15 y
  have X := max3_ge 2 1 4 15 x
  obtain ⟨z1, z2, z3⟩ := Z
  obtain ⟨y1, y2, y3⟩ := Y
  obtain ⟨x1, x2, x3⟩ := X
  rcases max3_cases 2 1 4 15 y with ey | ey | ey <;>
  rcases max3_cases 2 1 4 15 x with ex | ex | ex <;>
  rw [ey] at y1 y2 y3 ⊢ <;> rw [ex] at x1 x2 x3 ⊢ <;> linarith

lemma u2_phi_a : phi (Set.Icc 0 8) u2 (6/7) = (89/119) := by
  have hI : IsInterval (Set.Icc 0 8) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u2 (Set.Icc 0 8) := u2_mono.strictMonoOn _
  apply le_antisymm
  · refine le_trans (phi_le_Rr hI.1 hu (y := 0) (x := 8)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num))
      (le_of_eq ?_)
    unfold Rr u2 max3
    norm_num [max_def]
  · refine le_phi hI (by norm_num) (by norm_num) (fun y hy x hx hyx => ?_)
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (u2_mono hyx))]
    have := u2_bound_a y x hy.1 hyx hx.2
    linarith

lemma u2_bound_b (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 8) :
    u2 y + (299/355) * (u2 x - u2 y) ≤ u2 (y + (23/25) * (x - y)) := by
  unfold u2
  have Z := max3_ge 2 1 4 15 (y + (23/25) * (x - y))
  have Y := max3_ge 2 1 4 15 y
  have X := max3_ge 2 1 4 15 x
  obtain ⟨z1, z2, z3⟩ := Z
  obtain ⟨y1, y2, y3⟩ := Y
  obtain ⟨x1, x2, x3⟩ := X
  rcases max3_cases 2 1 4 15 y with ey | ey | ey <;>
  rcases max3_cases 2 1 4 15 x with ex | ex | ex <;>
  rw [ey] at y1 y2 y3 ⊢ <;> rw [ex] at x1 x2 x3 ⊢ <;> linarith

lemma u2_phi_b : phi (Set.Icc 0 8) u2 (23/25) = (299/355) := by
  have hI : IsInterval (Set.Icc 0 8) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u2 (Set.Icc 0 8) := u2_mono.strictMonoOn _
  apply le_antisymm
  · refine le_trans (phi_le_Rr hI.1 hu (y := 0) (x := (175/23))
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num))
      (le_of_eq ?_)
    unfold Rr u2 max3
    norm_num [max_def]
  · refine le_phi hI (by norm_num) (by norm_num) (fun y hy x hx hyx => ?_)
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (u2_mono hyx))]
    have := u2_bound_b y x hy.1 hyx hx.2
    linarith

lemma X2_vec : IsVec 3 (v3 0 (8/3) 8) (v3 (2/25) (11/175) (6/7)) :=
  v3_isVec (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The lottery of the statement: values `0, (8/3), 8` with probabilities `(2/25), (11/175), (6/7)`. -/
noncomputable def X2 : Lottery := ofVec 3 (v3 0 (8/3) 8) (v3 (2/25) (11/175) (6/7)) X2_vec

theorem wcex2 :
    -- the utility: continuous, strictly increasing, convex, piecewise linear with the stated knots
    IsUtility 0 8 u2 ∧ ConvexOn ℝ Set.univ u2 ∧
    (u2 0 = 0 ∧ u2 1 = 1 ∧ u2 7 = 13 ∧ u2 8 = 17) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, u2 t = t) ∧
    (∀ t ∈ Set.Icc (1:ℝ) 7, u2 t = 2 * t - 1) ∧
    (∀ t ∈ Set.Icc (7:ℝ) 8, u2 t = 4 * t - 15) ∧
    -- the weighting
    IsWeighting h2 ∧ (∀ s, ContinuousWithinAt h2 (Set.Ici s) s) ∧
    -- the binary bound
    phi (Set.Icc 0 8) u2 (6/7) = (89/119) ∧ phi (Set.Icc 0 8) u2 (23/25) = (299/355) ∧
    (∀ p ∈ Set.Icc (0:ℝ) 1, h2 p ≤ phi (Set.Icc 0 8) u2 p) ∧ kWRA 2 0 8 u2 h2 ∧
    -- the lottery
    X2.InI 0 8 ∧ X2.supp.card ≤ 3 ∧ X2.mean = (3688/525) ∧ V u2 h2 X2 = (1663163/126735) ∧
    gap u2 h2 X2 = (5092/211225) ∧ gap u2 (phi (Set.Icc 0 8) u2) X2 = (5092/211225) ∧ 0 < gap u2 h2 X2 ∧
    -- conclusions
    ¬ WRA 0 8 u2 h2 ∧ ¬ StrongForm (Set.Icc 0 8) u2 := by
  have hI : IsInterval (Set.Icc 0 8) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u2 (Set.Icc 0 8) := u2_mono.strictMonoOn _
  have hw : IsWeighting h2 :=
    step3_isWeighting (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ea := u2_phi_a
  have eb := u2_phi_b
  have hle : ∀ p ∈ Set.Icc (0:ℝ) 1, h2 p ≤ phi (Set.Icc 0 8) u2 p :=
    step3_le_phi hI hu (by norm_num) (by norm_num) (by norm_num) ea eb
  have hbin : kWRA 2 0 8 u2 h2 := (two_WRA_iff hI hu hw).2 hle
  have hin : X2.InI 0 8 := v3_in X2_vec ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hmean : X2.mean = (3688/525) := by
    unfold X2; rw [v3_mean]; norm_num
  have hVg : ∀ g : ℝ → ℝ, g 0 = 0 → g 1 = 1 → g (6/7) = (89/119) → g (23/25) = (299/355) →
      V u2 g X2 = (1663163/126735) := by
    intro g g0 g1 ga gb
    unfold X2
    rw [v3_V X2_vec _ _ (by norm_num)]
    have e1 : ((11/175):ℝ) + (6/7) = (23/25) := by norm_num
    have e2 : ((6/7):ℝ) = (6/7) := by norm_num
    rw [e1, show g (6/7) = (89/119) by rw [e2]; exact ga, g0, g1, gb]
    unfold u2 max3
    norm_num [max_def]
  have ha : h2 (6/7) = (89/119) := by unfold h2 step3; norm_num
  have hb : h2 (23/25) = (299/355) := by unfold h2 step3; norm_num
  have hV : V u2 h2 X2 = (1663163/126735) := hVg _ hw.2.1 hw.2.2.1 ha hb
  have hum : u2 (3688/525) = (6877/525) := by unfold u2 max3; norm_num [max_def]
  have hgap : gap u2 h2 X2 = (5092/211225) := by
    unfold gap; rw [hV, hmean, hum]; norm_num
  have hgphi : gap u2 (phi (Set.Icc 0 8) u2) X2 = (5092/211225) := by
    unfold gap
    rw [hVg _ (phi_zero _ _) (phi_one _ _) ea eb, hmean, hum]; norm_num
  have hpos : 0 < gap u2 h2 X2 := by rw [hgap]; norm_num
  have hnot : ¬ WRA 0 8 u2 h2 := fun H => absurd (H X2 hin) (not_le.2 hpos)
  refine ⟨⟨(max3_continuous _ _ _ _).continuousOn, hu⟩, max3_convex _ _ _ _, ?_,
    u2_pieces.1, u2_pieces.2.1, u2_pieces.2.2, hw, step3_rightCont, ea, eb, hle, hbin, hin,
    v3_card X2_vec, hmean, hV, hgap, hgphi, hpos, hnot, fun H => ?_⟩
  · unfold u2 max3
    norm_num [max_def]
  · exact hnot ((H _ hw).2 hle)

noncomputable def u3 : ℝ → ℝ := max3 3 36 11 460
noncomputable def h3 : ℝ → ℝ := step3 (33/40) (19/20) (9/16) (2337/2920)

lemma u3_mono : StrictMono u3 := max3_strictMono (by norm_num) (by norm_num)

lemma u3_pieces : (∀ t ∈ Set.Icc (0:ℝ) 18, u3 t = t) ∧
    (∀ t ∈ Set.Icc (18:ℝ) 53, u3 t = 3 * t - 36) ∧
    (∀ t ∈ Set.Icc (53:ℝ) 60, u3 t = 11 * t - 460) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩ <;> obtain ⟨a, b⟩ := ht <;>
    have G := max3_ge 3 36 11 460 t <;>
    rcases max3_cases 3 36 11 460 t with e | e | e <;> unfold u3 <;>
    linarith [G.1, G.2.1, G.2.2]

lemma u3_bound_a (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 60) :
    u3 y + (9/16) * (u3 x - u3 y) ≤ u3 (y + (33/40) * (x - y)) := by
  unfold u3
  have Z := max3_ge 3 36 11 460 (y + (33/40) * (x - y))
  have Y := max3_ge 3 36 11 460 y
  have X := max3_ge 3 36 11 460 x
  obtain ⟨z1, z2, z3⟩ := Z
  obtain ⟨y1, y2, y3⟩ := Y
  obtain ⟨x1, x2, x3⟩ := X
  rcases max3_cases 3 36 11 460 y with ey | ey | ey <;>
  rcases max3_cases 3 36 11 460 x with ex | ex | ex <;>
  rw [ey] at y1 y2 y3 ⊢ <;> rw [ex] at x1 x2 x3 ⊢ <;> linarith

lemma u3_phi_a : phi (Set.Icc 0 60) u3 (33/40) = (9/16) := by
  have hI : IsInterval (Set.Icc 0 60) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u3 (Set.Icc 0 60) := u3_mono.strictMonoOn _
  apply le_antisymm
  · refine le_trans (phi_le_Rr hI.1 hu (y := 0) (x := 60)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num))
      (le_of_eq ?_)
    unfold Rr u3 max3
    norm_num [max_def]
  · refine le_phi hI (by norm_num) (by norm_num) (fun y hy x hx hyx => ?_)
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (u3_mono hyx))]
    have := u3_bound_a y x hy.1 hyx hx.2
    linarith

lemma u3_bound_b (y x : ℝ) (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 60) :
    u3 y + (2337/2920) * (u3 x - u3 y) ≤ u3 (y + (19/20) * (x - y)) := by
  unfold u3
  have Z := max3_ge 3 36 11 460 (y + (19/20) * (x - y))
  have Y := max3_ge 3 36 11 460 y
  have X := max3_ge 3 36 11 460 x
  obtain ⟨z1, z2, z3⟩ := Z
  obtain ⟨y1, y2, y3⟩ := Y
  obtain ⟨x1, x2, x3⟩ := X
  rcases max3_cases 3 36 11 460 y with ey | ey | ey <;>
  rcases max3_cases 3 36 11 460 x with ex | ex | ex <;>
  rw [ey] at y1 y2 y3 ⊢ <;> rw [ex] at x1 x2 x3 ⊢ <;> linarith

lemma u3_phi_b : phi (Set.Icc 0 60) u3 (19/20) = (2337/2920) := by
  have hI : IsInterval (Set.Icc 0 60) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u3 (Set.Icc 0 60) := u3_mono.strictMonoOn _
  apply le_antisymm
  · refine le_trans (phi_le_Rr hI.1 hu (y := 0) (x := (1060/19))
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num))
      (le_of_eq ?_)
    unfold Rr u3 max3
    norm_num [max_def]
  · refine le_phi hI (by norm_num) (by norm_num) (fun y hy x hx hyx => ?_)
    unfold Rr
    rw [le_div_iff₀ (sub_pos.2 (u3_mono hyx))]
    have := u3_bound_b y x hy.1 hyx hx.2
    linarith

lemma X3_vec : IsVec 3 (v3 0 28 60) (v3 (1/20) (1/8) (33/40)) :=
  v3_isVec (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The lottery of the statement: values `0, 28, 60` with probabilities `(1/20), (1/8), (33/40)`. -/
noncomputable def X3 : Lottery := ofVec 3 (v3 0 28 60) (v3 (1/20) (1/8) (33/40)) X3_vec

theorem wcex3 :
    -- the utility: continuous, strictly increasing, convex, piecewise linear with the stated knots
    IsUtility 0 60 u3 ∧ ConvexOn ℝ Set.univ u3 ∧
    (u3 0 = 0 ∧ u3 18 = 18 ∧ u3 53 = 123 ∧ u3 60 = 200) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 18, u3 t = t) ∧
    (∀ t ∈ Set.Icc (18:ℝ) 53, u3 t = 3 * t - 36) ∧
    (∀ t ∈ Set.Icc (53:ℝ) 60, u3 t = 11 * t - 460) ∧
    -- the weighting
    IsWeighting h3 ∧ (∀ s, ContinuousWithinAt h3 (Set.Ici s) s) ∧
    -- the binary bound
    phi (Set.Icc 0 60) u3 (33/40) = (9/16) ∧ phi (Set.Icc 0 60) u3 (19/20) = (2337/2920) ∧
    (∀ p ∈ Set.Icc (0:ℝ) 1, h3 p ≤ phi (Set.Icc 0 60) u3 p) ∧ kWRA 2 0 60 u3 h3 ∧
    -- the lottery
    X3.InI 0 60 ∧ X3.supp.card ≤ 3 ∧ X3.mean = 53 ∧ V u3 h3 X3 = (90459/730) ∧
    gap u3 h3 X3 = (669/730) ∧ gap u3 (phi (Set.Icc 0 60) u3) X3 = (669/730) ∧ 0 < gap u3 h3 X3 ∧
    -- conclusions
    ¬ WRA 0 60 u3 h3 ∧ ¬ StrongForm (Set.Icc 0 60) u3 := by
  have hI : IsInterval (Set.Icc 0 60) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u3 (Set.Icc 0 60) := u3_mono.strictMonoOn _
  have hw : IsWeighting h3 :=
    step3_isWeighting (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ea := u3_phi_a
  have eb := u3_phi_b
  have hle : ∀ p ∈ Set.Icc (0:ℝ) 1, h3 p ≤ phi (Set.Icc 0 60) u3 p :=
    step3_le_phi hI hu (by norm_num) (by norm_num) (by norm_num) ea eb
  have hbin : kWRA 2 0 60 u3 h3 := (two_WRA_iff hI hu hw).2 hle
  have hin : X3.InI 0 60 := v3_in X3_vec ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hmean : X3.mean = 53 := by
    unfold X3; rw [v3_mean]; norm_num
  have hVg : ∀ g : ℝ → ℝ, g 0 = 0 → g 1 = 1 → g (33/40) = (9/16) → g (19/20) = (2337/2920) →
      V u3 g X3 = (90459/730) := by
    intro g g0 g1 ga gb
    unfold X3
    rw [v3_V X3_vec _ _ (by norm_num)]
    have e1 : ((1/8):ℝ) + (33/40) = (19/20) := by norm_num
    have e2 : ((33/40):ℝ) = (33/40) := by norm_num
    rw [e1, show g (33/40) = (9/16) by rw [e2]; exact ga, g0, g1, gb]
    unfold u3 max3
    norm_num [max_def]
  have ha : h3 (33/40) = (9/16) := by unfold h3 step3; norm_num
  have hb : h3 (19/20) = (2337/2920) := by unfold h3 step3; norm_num
  have hV : V u3 h3 X3 = (90459/730) := hVg _ hw.2.1 hw.2.2.1 ha hb
  have hum : u3 53 = 123 := by unfold u3 max3; norm_num [max_def]
  have hgap : gap u3 h3 X3 = (669/730) := by
    unfold gap; rw [hV, hmean, hum]; norm_num
  have hgphi : gap u3 (phi (Set.Icc 0 60) u3) X3 = (669/730) := by
    unfold gap
    rw [hVg _ (phi_zero _ _) (phi_one _ _) ea eb, hmean, hum]; norm_num
  have hpos : 0 < gap u3 h3 X3 := by rw [hgap]; norm_num
  have hnot : ¬ WRA 0 60 u3 h3 := fun H => absurd (H X3 hin) (not_le.2 hpos)
  refine ⟨⟨(max3_continuous _ _ _ _).continuousOn, hu⟩, max3_convex _ _ _ _, ?_,
    u3_pieces.1, u3_pieces.2.1, u3_pieces.2.2, hw, step3_rightCont, ea, eb, hle, hbin, hin,
    v3_card X3_vec, hmean, hV, hgap, hgphi, hpos, hnot, fun H => ?_⟩
  · unfold u3 max3
    norm_num [max_def]
  · exact hnot ((H _ hw).2 hle)

end LPB1

#print axioms LPB1.wcex2
#print axioms LPB1.wcex3
