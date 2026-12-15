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

/-! ## An extremal maximiser (replaces the vertex arguments) -/

/-- A continuous function on a nonempty compact set of vectors has a maximiser `x` which, in any
direction `v` along which both `x+v` and `x-v` stay in the set and `f x` is at most their average,
has `v = 0`.  (Take the maximiser of largest Euclidean norm.) -/
lemma exists_extremal_max {ι : Type*} [Fintype ι] (K : Set (ι → ℝ)) (hK : IsCompact K)
    (hne : K.Nonempty) (f : (ι → ℝ) → ℝ) (hf : ContinuousOn f K) :
    ∃ x ∈ K, (∀ y ∈ K, f y ≤ f x) ∧
      ∀ v : ι → ℝ, x + v ∈ K → x - v ∈ K → 2 * f x ≤ f (x + v) + f (x - v) → v = 0 := by
  obtain ⟨x0, hx0, hmax⟩ := hK.exists_isMaxOn hne hf
  set M := K ∩ f ⁻¹' {f x0} with hM
  have hMc : IsCompact M := by
    have : IsClosed (K ∩ f ⁻¹' {f x0}) :=
      hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
    exact hK.of_isClosed_subset this Set.inter_subset_left
  have hMne : M.Nonempty := ⟨x0, hx0, rfl⟩
  have hn : Continuous (fun y : ι → ℝ => ∑ i, y i ^ 2) := by fun_prop
  obtain ⟨x, hx, hxmax⟩ := hMc.exists_isMaxOn hMne hn.continuousOn
  have hfx : f x = f x0 := hx.2
  refine ⟨x, hx.1, fun y hy => hfx ▸ hmax hy, ?_⟩
  intro v hp hm havg
  have h1 : f (x+v) ≤ f x0 := hmax hp
  have h2 : f (x-v) ≤ f x0 := hmax hm
  have e1 : x + v ∈ M := ⟨hp, by show f (x+v) = f x0; linarith⟩
  have e2 : x - v ∈ M := ⟨hm, by show f (x-v) = f x0; linarith⟩
  have n1 : ∑ i, (x+v) i ^ 2 ≤ ∑ i, x i ^ 2 := hxmax e1
  have n2 : ∑ i, (x-v) i ^ 2 ≤ ∑ i, x i ^ 2 := hxmax e2
  have hid : ∑ i, (x+v) i ^ 2 + ∑ i, (x-v) i ^ 2 = 2 * ∑ i, x i ^ 2 + 2 * ∑ i, v i ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hv0 : ∑ i, v i ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).1 hv0 i (Finset.mem_univ i)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

/-- The compact set of weakly increasing vectors of `[a,b]^n`. -/
def MonoBox (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) := {x | Monotone x ∧ ∀ i, x i ∈ Set.Icc a b}

lemma isCompact_monoBox (n : ℕ) (a b : ℝ) : IsCompact (MonoBox n a b) := by
  have h1 : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc a b)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have h2 : IsClosed {x : Fin n → ℝ | Monotone x} := isClosed_monotone
  have : MonoBox n a b = Set.pi Set.univ (fun _ : Fin n => Set.Icc a b) ∩ {x | Monotone x} := by
    ext x
    simp [MonoBox, and_comm, Pi.le_def, forall_and]
  rw [this]
  exact h1.inter_right h2

/-- Moving the blocks of equal coordinates with interior values by small amounts keeps the vector
in the box. -/
lemma blocks_move {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} (hx : x ∈ MonoBox n a b) (Z : Finset ℝ)
    (hZ : ∀ z ∈ Z, z ∈ Set.Ioo a b) :
    ∃ δ > 0, ∀ τ : ℝ → ℝ, (∀ y, y ∉ Z → τ y = 0) → (∀ y, |τ y| < δ) →
      (fun i => x i + τ (x i)) ∈ MonoBox n a b := by
  classical
  set T : Finset ℝ := insert 1 (Z.image (fun z => z - a) ∪ Z.image (fun z => b - z) ∪
    ((Finset.univ ×ˢ Finset.univ).filter (fun q : Fin n × Fin n => x q.1 < x q.2)).image
      (fun q => (x q.2 - x q.1) / 2)) with hT
  have hTne : T.Nonempty := Finset.insert_nonempty _ _
  have hTpos : ∀ d ∈ T, 0 < d := by
    intro d hd
    rw [hT, Finset.mem_insert, Finset.mem_union, Finset.mem_union, Finset.mem_image,
      Finset.mem_image, Finset.mem_image] at hd
    rcases hd with rfl | (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨q, hq, rfl⟩
    · exact one_pos
    · linarith [(hZ z hz).1]
    · linarith [(hZ z hz).2]
    · linarith [(Finset.mem_filter.1 hq).2]
  refine ⟨T.min' hTne, hTpos _ (Finset.min'_mem _ _), fun τ h0 hsmall => ⟨?_, ?_⟩⟩
  · intro i j hij
    have hm := hx.1 hij
    rcases eq_or_lt_of_le hm with he | hlt
    · simp only [he, le_refl]
    · have hd : T.min' hTne ≤ (x j - x i) / 2 := by
        refine Finset.min'_le _ _ ?_
        rw [hT]
        refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i,j), ?_, rfl⟩))
        simpa using hlt
      have h1 := abs_lt.1 (lt_of_lt_of_le (hsmall (x i)) hd)
      have h2 := abs_lt.1 (lt_of_lt_of_le (hsmall (x j)) hd)
      dsimp only; linarith [h1.2, h2.1]
  · intro i
    dsimp only
    by_cases hi : x i ∈ Z
    · have d1 : T.min' hTne ≤ x i - a := by
        refine Finset.min'_le _ _ ?_
        rw [hT]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨_, hi, rfl⟩)))
      have d2 : T.min' hTne ≤ b - x i := by
        refine Finset.min'_le _ _ ?_
        rw [hT]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨_, hi, rfl⟩)))
      have h1 := abs_lt.1 (lt_of_lt_of_le (hsmall (x i)) d1)
      have h2 := abs_lt.1 (lt_of_lt_of_le (hsmall (x i)) d2)
      exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
    · rw [h0 _ hi, add_zero]; exact hx.2 i

end LPB1

namespace LPB1
namespace Cert

/-! ## A verified exact certificate for `Σ γ_i u(w_i) ≤ u(Σ p_i w_i)` over weakly increasing `w`

`u` is piecewise linear with knots `(C/Dc, U/Du)`, `γ_i = g_i/Dg`, `p_i = p_i/Dp`; all data are
natural numbers, so that the check runs in the kernel. -/

abbrev Pt := ℕ × ℕ

/-- Find the piece `[a,b]` containing `num/den` and apply `f` to it. -/
def onPiece : List Pt → ℕ → ℕ → (Pt → Pt → Bool) → Bool
  | a :: b :: t, num, den, f =>
      if num ≤ b.1 * den then f a b else onPiece (b :: t) num den f
  | _, _, _, _ => false

/-- All values knots: `V/(Dg Du) ≤ u(M/(Dp Dc))`. -/
def final1 (K : List Pt) (Dg Dp V M : ℕ) : Bool :=
  onPiece K M Dp (fun a b =>
    V * (b.1 - a.1) * Dp ≤ Dg * (a.2 * (b.1 - a.1) * Dp + (M - a.1 * Dp) * (b.2 - a.2)))

/-- One free block of rank weight `G`, mass `P`, value in `[lo,hi]`, mean at the knot `q`. -/
def finQ (K : List Pt) (Dg Dp V M G P lo hi : ℕ) (q : Pt) : Bool :=
  if M ≤ q.1 * Dp ∧ lo * P ≤ q.1 * Dp - M ∧ q.1 * Dp - M ≤ hi * P ∧ 0 < P then
    onPiece K (q.1 * Dp - M) P (fun a b =>
      V * P * (b.1 - a.1) + G * (a.2 * P * (b.1 - a.1) + (q.1 * Dp - M - a.1 * P) * (b.2 - a.2))
        ≤ Dg * q.2 * P * (b.1 - a.1))
  else true

/-- The convex kinks. -/
def convs : List Pt → List Pt
  | a :: b :: c :: t =>
      (if (b.2 - a.2) * (c.1 - b.1) < (c.2 - b.2) * (b.1 - a.1) then [b] else []) ++
        convs (b :: c :: t)
  | _ => []

def finish (K Q : List Pt) (Dg Dp V M G P lo hi : ℕ) : Bool :=
  Q.all (finQ K Dg Dp V M G P lo hi)

def forTails : List Pt → (Pt → List Pt → Bool) → Bool
  | [], _ => true
  | a :: t, f => f a (a :: t) && forTails t f

variable (K Q : List Pt) (Dg Dp top : ℕ)

/-- after the free block -/
def dfsC (G P lo hi : ℕ) : List Pt → List Pt → ℕ → ℕ → Bool
  | [], _, V, M => finish K Q Dg Dp V M G P lo hi
  | gp :: rest, ks, V, M =>
      forTails ks (fun a ks' => dfsC G P lo hi rest ks' (V + gp.1 * a.2) (M + gp.2 * a.1))

/-- inside the free block -/
def dfsB (lo : ℕ) : List Pt → List Pt → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, V, M, G, P => finish K Q Dg Dp V M G P lo top
  | gp :: rest, ks, V, M, G, P =>
      dfsB lo rest ks V M (G + gp.1) (P + gp.2) &&
      forTails ks (fun a ks' =>
        dfsC K Q Dg Dp G P lo a.1 rest ks' (V + gp.1 * a.2) (M + gp.2 * a.1))

/-- before the free block -/
def dfsA : List Pt → List Pt → ℕ → ℕ → Bool
  | [], _, V, M => final1 K Dg Dp V M
  | gp :: rest, ks, V, M =>
      forTails ks (fun a ks' => dfsA rest ks' (V + gp.1 * a.2) (M + gp.2 * a.1)) &&
      dfsB K Q Dg Dp top (ks.headD (0,0)).1 rest ks V M gp.1 gp.2

/-! ### Soundness of the search -/

abbrev SortedK (l : List Pt) : Prop := l.Pairwise (fun a b => a.1 < b.1)

/-- `Σ g_i U(a_i)` -/
def sV : List Pt → List Pt → ℕ
  | gp :: r, a :: as => gp.1 * a.2 + sV r as
  | _, _ => 0

def sM : List Pt → List Pt → ℕ
  | gp :: r, a :: as => gp.2 * a.1 + sM r as
  | _, _ => 0

def sG (l : List Pt) : ℕ := (l.map Prod.fst).sum
def sP (l : List Pt) : ℕ := (l.map Prod.snd).sum

lemma forTails_sound (f : Pt → List Pt → Bool) :
    ∀ ks : List Pt, forTails ks f = true → SortedK ks → ∀ a ∈ ks,
      ∃ s : List Pt, f a s = true ∧ SortedK s ∧ s.head? = some a ∧
        (∀ b ∈ ks, a.1 ≤ b.1 → b ∈ s) ∧ (∀ b ∈ s, b ∈ ks) := by
  intro ks
  induction ks with
  | nil => intro _ _ a ha; cases ha
  | cons c t ih =>
    intro h hs a ha
    rw [forTails, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | hat
    · exact ⟨a :: t, h.1, hs, rfl, fun b hb _ => hb, fun b hb => hb⟩
    · obtain ⟨s, h1, h2, h3, h4, h5⟩ := ih h.2 (List.pairwise_cons.1 hs).2 a hat
      refine ⟨s, h1, h2, h3, ?_, fun b hb => List.mem_cons_of_mem _ (h5 b hb)⟩
      intro b hb hab
      rcases List.mem_cons.1 hb with rfl | hbt
      · exact absurd ((List.pairwise_cons.1 hs).1 a hat) (not_lt.2 hab)
      · exact h4 b hbt hab

abbrev Chosen (as ks : List Pt) : Prop :=
  as.Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ a ∈ as, a ∈ ks

lemma chosen_cons {a : Pt} {as ks : List Pt} (h : Chosen (a :: as) ks) {s : List Pt}
    (hs : ∀ b ∈ ks, a.1 ≤ b.1 → b ∈ s) : Chosen as s := by
  obtain ⟨h1, h2⟩ := h
  rw [List.pairwise_cons] at h1
  exact ⟨h1.2, fun b hb => hs b (h2 b (List.mem_cons_of_mem _ hb)) (h1.1 b hb)⟩

lemma dfsC_sound (G P lo hi : ℕ) :
    ∀ (rem ks : List Pt) (V M : ℕ), dfsC K Q Dg Dp G P lo hi rem ks V M = true → SortedK ks →
      ∀ as : List Pt, as.length = rem.length → Chosen as ks →
        finish K Q Dg Dp (V + sV rem as) (M + sM rem as) G P lo hi = true := by
  intro rem
  induction rem with
  | nil =>
    intro ks V M h _ as hl _
    rw [dfsC] at h
    simpa [sV, sM] using h
  | cons gp rest ih =>
    intro ks V M h hs as hl hc
    cases as with
    | nil => simp at hl
    | cons a as =>
      rw [dfsC] at h
      obtain ⟨s, h1, h2, _, h4, _⟩ := forTails_sound _ ks h hs a (hc.2 a (List.mem_cons_self ..))
      have := ih s _ _ h1 h2 as (by simpa using hl) (chosen_cons hc h4)
      simpa [sV, sM, Nat.add_assoc] using this

lemma dfsB_sound (lo : ℕ) :
    ∀ (rem ks : List Pt) (V M G P : ℕ), dfsB K Q Dg Dp top lo rem ks V M G P = true → SortedK ks →
      ∀ n ≤ rem.length, ∀ as : List Pt, as.length = (rem.drop n).length → Chosen as ks →
        ∃ hi, (hi = top ∨ ∃ a ∈ as.head?, hi = a.1) ∧ (as = [] → hi = top) ∧
          (∀ a ∈ as.head?, hi = a.1) ∧
          finish K Q Dg Dp (V + sV (rem.drop n) as) (M + sM (rem.drop n) as)
            (G + sG (rem.take n)) (P + sP (rem.take n)) lo hi = true := by
  intro rem
  induction rem with
  | nil =>
    intro ks V M G P h _ n hn as hl _
    have : n = 0 := by simpa using hn
    subst this
    have : as = [] := by simpa using hl
    subst this
    rw [dfsB] at h
    exact ⟨top, Or.inl rfl, fun _ => rfl, by simp, by simpa [sV, sM, sG, sP] using h⟩
  | cons gp rest ih =>
    intro ks V M G P h hs n hn as hl hc
    rw [dfsB, Bool.and_eq_true] at h
    cases n with
    | zero =>
      cases as with
      | nil => simp at hl
      | cons a as =>
        obtain ⟨s, h1, h2, _, h4, _⟩ := forTails_sound _ ks h.2 hs a (hc.2 a (List.mem_cons_self ..))
        have := dfsC_sound K Q Dg Dp G P lo a.1 rest s _ _ h1 h2 as (by simpa using hl)
          (chosen_cons hc h4)
        refine ⟨a.1, Or.inr ⟨a, rfl, rfl⟩, by simp, by simp, ?_⟩
        simpa [sV, sM, sG, sP, Nat.add_assoc] using this
    | succ n =>
      have hn' : n ≤ rest.length := by simpa using hn
      obtain ⟨hi, k1, k2, k3, k4⟩ := ih ks V M _ _ h.1 hs n hn' as (by simpa using hl) hc
      refine ⟨hi, k1, k2, k3, ?_⟩
      simpa [sG, sP, Nat.add_assoc] using k4

lemma dfsA_knots :
    ∀ (rem ks : List Pt) (V M : ℕ), dfsA K Q Dg Dp top rem ks V M = true → SortedK ks →
      ∀ as : List Pt, as.length = rem.length → Chosen as ks →
        final1 K Dg Dp (V + sV rem as) (M + sM rem as) = true := by
  intro rem
  induction rem with
  | nil =>
    intro ks V M h _ as hl _
    rw [dfsA] at h
    simpa [sV, sM] using h
  | cons gp rest ih =>
    intro ks V M h hs as hl hc
    cases as with
    | nil => simp at hl
    | cons a as =>
      rw [dfsA, Bool.and_eq_true] at h
      obtain ⟨s, h1, h2, _, h4, _⟩ := forTails_sound _ ks h.1 hs a (hc.2 a (List.mem_cons_self ..))
      have := ih s _ _ h1 h2 as (by simpa using hl) (chosen_cons hc h4)
      simpa [sV, sM, Nat.add_assoc] using this

lemma dfsA_block :
    ∀ (r1 : List Pt) (g : Pt) (r2 r3 ks : List Pt) (V M : ℕ),
      dfsA K Q Dg Dp top (r1 ++ g :: (r2 ++ r3)) ks V M = true → SortedK ks →
      ∀ as1 as3 : List Pt, as1.length = r1.length → as3.length = r3.length →
        Chosen (as1 ++ as3) ks →
        ∃ lo hi,
          ((lo = (ks.headD (0,0)).1 ∨ ∃ a ∈ as1, lo = a.1)) ∧
          (hi = top ∨ ∃ a ∈ as3, hi = a.1) ∧
          finish K Q Dg Dp (V + sV r1 as1 + sV r3 as3) (M + sM r1 as1 + sM r3 as3)
            (g.1 + sG r2) (g.2 + sP r2) lo hi = true := by
  intro r1
  induction r1 with
  | nil =>
    intro g r2 r3 ks V M h hs as1 as3 h1 h3 hc
    have : as1 = [] := by simpa using h1
    subst this
    rw [List.nil_append, dfsA, Bool.and_eq_true] at h
    obtain ⟨hi, k1, k2, k3, k4⟩ := dfsB_sound K Q Dg Dp top _ _ ks V M _ _ h.2 hs r2.length
      (by simp) as3 (by simpa using h3) (by simpa using hc)
    refine ⟨_, hi, Or.inl rfl, ?_, ?_⟩
    · rcases k1 with k | ⟨a, ha, k⟩
      · exact Or.inl k
      · exact Or.inr ⟨a, List.mem_of_mem_head? ha, k⟩
    · simpa [sV, sM] using k4
  | cons gp r1 ih =>
    intro g r2 r3 ks V M h hs as1 as3 h1 h3 hc
    cases as1 with
    | nil => simp at h1
    | cons a as1 =>
      rw [List.cons_append, dfsA, Bool.and_eq_true] at h
      rw [List.cons_append] at hc
      obtain ⟨s, k1, k2, k3, k4, _⟩ := forTails_sound _ ks h.1 hs a (hc.2 a (List.mem_cons_self ..))
      obtain ⟨lo, hi, m1, m2, m3⟩ := ih g r2 r3 s _ _ k1 k2 as1 as3 (by simpa using h1) h3
        (chosen_cons hc k4)
      refine ⟨lo, hi, ?_, m2, ?_⟩
      · rcases m1 with m | ⟨b, hb, m⟩
        · right
          refine ⟨a, List.mem_cons_self .., ?_⟩
          rw [m, List.headD_eq_head?_getD, k3]
          rfl
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, m⟩
      · simpa [sV, sM, Nat.add_assoc] using m3

/-! ### The piecewise linear function -/

variable (u : ℝ → ℝ) (Dc Du : ℕ)

noncomputable def rc (a : Pt) : ℝ := (a.1 : ℝ) / Dc
noncomputable def rv (a : Pt) : ℝ := (a.2 : ℝ) / Du
noncomputable def slope (a b : Pt) : ℝ := (rv Du b - rv Du a) / (rc Dc b - rc Dc a)

/-- `u` interpolates the knots affinely. -/
def PLon : List Pt → Prop
  | a :: b :: t =>
      a.1 < b.1 ∧ a.2 ≤ b.2 ∧
        (∀ x ∈ Set.Icc (rc Dc a) (rc Dc b), u x = rv Du a + slope Dc Du a b * (x - rc Dc a)) ∧
        PLon (b :: t)
  | [a] => u (rc Dc a) = rv Du a
  | [] => False

def lastC : List Pt → ℕ
  | [] => 0
  | [a] => a.1
  | _ :: b :: t => lastC (b :: t)

variable {u Dc Du}

lemma rc_lt (hDc : 0 < Dc) {a b : Pt} (h : a.1 < b.1) : rc Dc a < rc Dc b := by
  unfold rc
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast hDc)

lemma rc_le {a b : Pt} (h : a.1 ≤ b.1) : rc Dc a ≤ rc Dc b := by
  unfold rc
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma PLon_head : ∀ (a : Pt) (t : List Pt), PLon u Dc Du (a :: t) → u (rc Dc a) = rv Du a := by
  intro a t h
  cases t with
  | nil => exact h
  | cons b t =>
    have := h.2.2.1 (rc Dc a) ⟨le_rfl, rc_le h.1.le⟩
    simpa using this

lemma PLon_sorted : ∀ l : List Pt, PLon u Dc Du l → SortedK l := by
  intro l
  induction l with
  | nil => intro h; exact h.elim
  | cons a t ih =>
    intro h
    cases t with
    | nil => exact List.pairwise_singleton _ _
    | cons b t =>
      have hs := ih h.2.2.2
      refine List.pairwise_cons.2 ⟨fun c hc => ?_, hs⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.1 hs).1 c hc)

lemma PLon_mem : ∀ l : List Pt, PLon u Dc Du l → ∀ a ∈ l, u (rc Dc a) = rv Du a ∧
    a.1 ≤ lastC l := by
  intro l
  induction l with
  | nil => intro h; exact h.elim
  | cons a t ih =>
    intro h c hc
    cases t with
    | nil =>
      rw [List.mem_singleton] at hc
      subst hc
      exact ⟨h, le_rfl⟩
    | cons b t =>
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨PLon_head _ _ h, le_trans h.1.le (ih h.2.2.2 b (List.mem_cons_self ..)).2⟩
      · exact ih h.2.2.2 c hc

lemma lastC_ge (a : Pt) (t : List Pt) (h : PLon u Dc Du (a :: t)) : a.1 ≤ lastC (a :: t) :=
  (PLon_mem _ h a (List.mem_cons_self ..)).2

lemma PLon_cont (hDc : 0 < Dc) : ∀ (t : List Pt) (a : Pt), PLon u Dc Du (a :: t) →
    ContinuousOn u (Set.Icc (rc Dc a) ((lastC (a :: t) : ℝ) / Dc)) := by
  intro t
  induction t with
  | nil =>
    intro a _
    have : ((lastC [a] : ℕ) : ℝ) / Dc = rc Dc a := rfl
    rw [this, Set.Icc_self]
    exact continuousOn_singleton _ _
  | cons b t ih =>
    intro a h
    have hb := ih b h.2.2.2
    have hab : rc Dc a ≤ rc Dc b := rc_le h.1.le
    have hbl : rc Dc b ≤ ((lastC (b :: t) : ℕ) : ℝ) / Dc :=
      rc_le (a := b) (b := (lastC (b :: t), 0)) (lastC_ge b t h.2.2.2)
    have h1 : ContinuousOn u (Set.Icc (rc Dc a) (rc Dc b)) := by
      refine ContinuousOn.congr (f := fun x => rv Du a + slope Dc Du a b * (x - rc Dc a)) ?_
        (fun x hx => h.2.2.1 x hx)
      fun_prop
    have := h1.union_of_isClosed hb isClosed_Icc isClosed_Icc
    rwa [Set.Icc_union_Icc_eq_Icc hab hbl] at this

/-- Local shape of `u` at an interior point: one-sided slopes. -/
lemma PLon_local (hDc : 0 < Dc) : ∀ (t : List Pt) (a : Pt), PLon u Dc Du (a :: t) →
    ∀ z : ℝ, rc Dc a < z → z < ((lastC (a :: t) : ℕ) : ℝ) / Dc →
      ∃ δ > 0, ∃ sL sR : ℝ,
        (∀ s, 0 ≤ s → s < δ → u (z + s) = u z + sR * s ∧ u (z - s) = u z - sL * s) ∧
        (sL = sR ∨ ∃ p b q : Pt, b ∈ a :: t ∧ z = rc Dc b ∧ sL = slope Dc Du p b ∧
          sR = slope Dc Du b q ∧ p.1 < b.1 ∧ b.1 < q.1 ∧ p.2 ≤ b.2 ∧ b.2 ≤ q.2 ∧
          ((b.2 - p.2) * (q.1 - b.1) < (q.2 - b.2) * (b.1 - p.1) → b ∈ convs (a :: t))) := by
  intro t
  induction t with
  | nil =>
    intro a _ z h1 h2
    have : ((lastC [a] : ℕ) : ℝ) / Dc = rc Dc a := rfl
    rw [this] at h2
    exact absurd h2 (not_lt.2 h1.le)
  | cons b t ih =>
    intro a h z h1 h2
    have hab := h.1
    have habr : rc Dc a < rc Dc b := rc_lt hDc hab
    have haff := h.2.2.1
    rcases lt_trichotomy z (rc Dc b) with hz | hz | hz
    · -- inside the first piece
      refine ⟨min (z - rc Dc a) (rc Dc b - z), lt_min (by linarith) (by linarith),
        slope Dc Du a b, slope Dc Du a b, ?_, Or.inl rfl⟩
      intro s hs0 hs
      have s1 : s < z - rc Dc a := lt_of_lt_of_le hs (min_le_left _ _)
      have s2 : s < rc Dc b - z := lt_of_lt_of_le hs (min_le_right _ _)
      rw [haff z ⟨h1.le, hz.le⟩, haff (z+s) ⟨by linarith, by linarith⟩,
        haff (z-s) ⟨by linarith, by linarith⟩]
      constructor <;> ring
    · -- at the knot b
      cases t with
      | nil =>
        have : ((lastC [a, b] : ℕ) : ℝ) / Dc = rc Dc b := rfl
        rw [this, hz] at h2
        exact absurd h2 (lt_irrefl _)
      | cons c t =>
        have htail := h.2.2.2
        have hbc := htail.1
        have hbcr : rc Dc b < rc Dc c := rc_lt hDc hbc
        have haff2 := htail.2.2.1
        refine ⟨min (rc Dc b - rc Dc a) (rc Dc c - rc Dc b), lt_min (by linarith) (by linarith),
          slope Dc Du a b, slope Dc Du b c, ?_, Or.inr ⟨a, b, c, ?_, hz, rfl, rfl, hab, hbc,
            h.2.1, htail.2.1, ?_⟩⟩
        · intro s hs0 hs
          have s1 : s < rc Dc b - rc Dc a := lt_of_lt_of_le hs (min_le_left _ _)
          have s2 : s < rc Dc c - rc Dc b := lt_of_lt_of_le hs (min_le_right _ _)
          have ub : u (rc Dc b) = rv Du b := PLon_head _ _ htail
          subst hz
          constructor
          · rw [haff2 _ ⟨by linarith, by linarith⟩, ub]; ring
          · rw [haff _ ⟨by linarith, by linarith⟩, ub]
            have : rv Du b = rv Du a + slope Dc Du a b * (rc Dc b - rc Dc a) := by
              unfold slope
              have : rc Dc b - rc Dc a ≠ 0 := by linarith
              field_simp
              ring
            rw [this]; ring
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · intro hc
          show b ∈ convs (a :: b :: c :: t)
          rw [convs, if_pos hc]
          exact List.mem_append_left _ (List.mem_singleton_self _)
    · -- beyond b
      have : ((lastC (a :: b :: t) : ℕ) : ℝ) = ((lastC (b :: t) : ℕ) : ℝ) := rfl
      rw [this] at h2
      obtain ⟨δ, hδ, sL, sR, k1, k2⟩ := ih b h.2.2.2 z hz h2
      refine ⟨δ, hδ, sL, sR, k1, ?_⟩
      rcases k2 with k | ⟨p, b', q, m1, m2, m3, m4, m5, m6, m7, m8, m9⟩
      · exact Or.inl k
      · refine Or.inr ⟨p, b', q, List.mem_cons_of_mem _ m1, m2, m3, m4, m5, m6, m7, m8, ?_⟩
        intro hc
        have := m9 hc
        cases t with
        | nil => simp [convs] at this
        | cons c t =>
          show b' ∈ convs (a :: b :: c :: t)
          rw [convs]
          exact List.mem_append_right _ this

lemma slope_cross (hDc : 0 < Dc) (hDu : 0 < Du) {p b q : Pt} (h1 : p.1 < b.1) (h2 : b.1 < q.1)
    (h3 : p.2 ≤ b.2) (h4 : b.2 ≤ q.2) (h : slope Dc Du p b < slope Dc Du b q) :
    (b.2 - p.2) * (q.1 - b.1) < (q.2 - b.2) * (b.1 - p.1) := by
  have c1 : (0:ℝ) < rc Dc b - rc Dc p := sub_pos.2 (rc_lt hDc h1)
  have c2 : (0:ℝ) < rc Dc q - rc Dc b := sub_pos.2 (rc_lt hDc h2)
  unfold slope at h
  rw [div_lt_div_iff₀ c1 c2] at h
  have hDcr : (0:ℝ) < Dc := by exact_mod_cast hDc
  have hDur : (0:ℝ) < Du := by exact_mod_cast hDu
  unfold rc rv at h
  have key : ((b.2:ℝ) - p.2) * ((q.1:ℝ) - b.1) < ((q.2:ℝ) - b.2) * ((b.1:ℝ) - p.1) := by
    have e : ∀ x y z w : ℝ, (x / (Du:ℝ) - y / Du) * (z / (Dc:ℝ) - w / Dc)
        = (x - y) * (z - w) / (Du * Dc) := by
      intros; field_simp
    rw [e, e] at h
    exact (div_lt_div_iff_of_pos_right (mul_pos hDur hDcr)).1 h
  have : (((b.2 - p.2) * (q.1 - b.1) : ℕ) : ℝ) < (((q.2 - b.2) * (b.1 - p.1) : ℕ) : ℝ) := by
    push_cast [h3, h2.le, h4, h1.le]
    exact key
  exact_mod_cast this

/-! ### From the integer checks to real inequalities -/

lemma onPiece_sound (num den : ℕ) (f : Pt → Pt → Bool) :
    ∀ (t : List Pt) (a : Pt), PLon u Dc Du (a :: t) → a.1 * den ≤ num →
      onPiece (a :: t) num den f = true →
      ∃ p q : Pt, f p q = true ∧ p.1 < q.1 ∧ p.2 ≤ q.2 ∧ p.1 * den ≤ num ∧ num ≤ q.1 * den ∧
        (∀ x ∈ Set.Icc (rc Dc p) (rc Dc q), u x = rv Du p + slope Dc Du p q * (x - rc Dc p)) := by
  intro t
  induction t with
  | nil => intro a _ _ h; simp [onPiece] at h
  | cons b t ih =>
    intro a hP hlo h
    rw [onPiece] at h
    split at h
    · next hle => exact ⟨a, b, h, hP.1, hP.2.1, hlo, hle, hP.2.2.1⟩
    · next hgt => exact ih b hP.2.2.2 (by omega) h

/-- Value of `u` at `num/(den*Dc)` on the piece found. -/
lemma piece_value (hDc : 0 < Dc) (hDu : 0 < Du) {p q : Pt} {num den : ℕ} (hden : 0 < den)
    (h1 : p.1 < q.1) (h2 : p.2 ≤ q.2) (h3 : p.1 * den ≤ num) (h4 : num ≤ q.1 * den)
    (haff : ∀ x ∈ Set.Icc (rc Dc p) (rc Dc q), u x = rv Du p + slope Dc Du p q * (x - rc Dc p)) :
    u ((num:ℝ) / den / Dc)
      = (((p.2 * den * (q.1 - p.1) + (num - p.1 * den) * (q.2 - p.2) : ℕ)) : ℝ)
          / (den * (q.1 - p.1 : ℕ) * Du) := by
  have hDcr : (0:ℝ) < Dc := by exact_mod_cast hDc
  have hDur : (0:ℝ) < Du := by exact_mod_cast hDu
  have hdr : (0:ℝ) < den := by exact_mod_cast hden
  have hpq : (0:ℝ) < (q.1:ℝ) - p.1 := sub_pos.2 (by exact_mod_cast h1)
  have hx : (num:ℝ) / den / Dc ∈ Set.Icc (rc Dc p) (rc Dc q) := by
    unfold rc
    constructor
    · apply div_le_div_of_nonneg_right _ hDcr.le
      rw [le_div_iff₀ hdr]; exact_mod_cast h3
    · apply div_le_div_of_nonneg_right _ hDcr.le
      rw [div_le_iff₀ hdr]; exact_mod_cast h4
  rw [haff _ hx]
  unfold slope rc rv
  push_cast [h1.le, h2, h3]
  have : (q.1:ℝ) - p.1 ≠ 0 := hpq.ne'
  have : (q.1:ℝ) / Dc - p.1 / Dc ≠ 0 := by
    rw [← sub_div]; exact (div_pos hpq hDcr).ne'
  field_simp

lemma final1_sound (hDc : 0 < Dc) (hDu : 0 < Du) (hDg : 0 < Dg) (hDp : 0 < Dp)
    (a : Pt) (t : List Pt) (hP : PLon u Dc Du (a :: t)) (V M : ℕ) (hM : a.1 * Dp ≤ M)
    (h : final1 (a :: t) Dg Dp V M = true) :
    (V:ℝ) / Dg / Du ≤ u ((M:ℝ) / Dp / Dc) := by
  obtain ⟨p, q, hf, h1, h2, h3, h4, haff⟩ := onPiece_sound (u := u) (Dc := Dc) (Du := Du)
    M Dp _ t a hP hM h
  rw [piece_value hDc hDu hDp h1 h2 h3 h4 haff]
  rw [decide_eq_true_eq] at hf
  have hDur : (0:ℝ) < Du := by exact_mod_cast hDu
  have hDgr : (0:ℝ) < Dg := by exact_mod_cast hDg
  have hDpr : (0:ℝ) < Dp := by exact_mod_cast hDp
  have hpq : (0:ℝ) < ((q.1 - p.1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt h1
  rw [div_div, div_le_div_iff₀ (mul_pos hDgr hDur) (mul_pos (mul_pos hDpr hpq) hDur)]
  have hc : ((V * (q.1 - p.1) * Dp : ℕ) : ℝ)
      ≤ ((Dg * (p.2 * (q.1 - p.1) * Dp + (M - p.1 * Dp) * (q.2 - p.2)) : ℕ) : ℝ) := by
    exact_mod_cast hf
  have := mul_le_mul_of_nonneg_right hc hDur.le
  have e1 : ((p.2 * Dp * (q.1 - p.1) + (M - p.1 * Dp) * (q.2 - p.2) : ℕ) : ℝ)
      = ((p.2 * (q.1 - p.1) * Dp + (M - p.1 * Dp) * (q.2 - p.2) : ℕ) : ℝ) := by
    congr 1; ring
  rw [e1]
  simp only [Nat.cast_mul] at this ⊢
  linarith

lemma finQ_sound (hDc : 0 < Dc) (hDu : 0 < Du) (hDg : 0 < Dg) (hDp : 0 < Dp)
    (a : Pt) (t : List Pt) (hP : PLon u Dc Du (a :: t)) (V M G P lo hi : ℕ) (q : Pt)
    (hMq : M ≤ q.1 * Dp) (hlo : lo * P ≤ q.1 * Dp - M) (hhi : q.1 * Dp - M ≤ hi * P)
    (hPpos : 0 < P) (halo : a.1 ≤ lo)
    (h : finQ (a :: t) Dg Dp V M G P lo hi q = true) :
    (V:ℝ) / Dg / Du + (G:ℝ) / Dg * u (((q.1 * Dp - M : ℕ) : ℝ) / P / Dc) ≤ (q.2:ℝ) / Du := by
  rw [finQ, if_pos ⟨hMq, hlo, hhi, hPpos⟩] at h
  have haN : a.1 * P ≤ q.1 * Dp - M := le_trans (Nat.mul_le_mul_right _ halo) hlo
  obtain ⟨p, r, hf, h1, h2, h3, h4, haff⟩ := onPiece_sound (u := u) (Dc := Dc) (Du := Du)
    (q.1 * Dp - M) P _ t a hP haN h
  rw [piece_value hDc hDu hPpos h1 h2 h3 h4 haff]
  rw [decide_eq_true_eq] at hf
  have hDur : (0:ℝ) < Du := by exact_mod_cast hDu
  have hDgr : (0:ℝ) < Dg := by exact_mod_cast hDg
  have hPr : (0:ℝ) < P := by exact_mod_cast hPpos
  have hpq : (0:ℝ) < ((r.1 - p.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h1
  set N0 := q.1 * Dp - M with hN0
  set W := ((p.2 * P * (r.1 - p.1) + (N0 - p.1 * P) * (r.2 - p.2) : ℕ) : ℝ) with hW
  set d := ((r.1 - p.1 : ℕ) : ℝ) with hd
  have hc : (V:ℝ) * P * d + G * W ≤ Dg * q.2 * P * d := by
    have : ((V * P * (r.1 - p.1) + G * (p.2 * P * (r.1 - p.1) + (N0 - p.1 * P) * (r.2 - p.2)) : ℕ) : ℝ)
        ≤ ((Dg * q.2 * P * (r.1 - p.1) : ℕ) : ℝ) := by exact_mod_cast hf
    rw [hW, hd]
    simp only [Nat.cast_add, Nat.cast_mul] at this ⊢
    exact this
  have e : (V:ℝ) / Dg / Du + (G:ℝ) / Dg * (W / (P * d * Du))
      = ((V:ℝ) * P * d + G * W) / (Dg * P * d * Du) := by
    field_simp
  rw [e, div_le_div_iff₀ (mul_pos (mul_pos (mul_pos hDgr hPr) hpq) hDur) hDur]
  have := mul_le_mul_of_nonneg_right hc hDur.le
  linarith

end Cert
end LPB1

namespace LPB1
namespace Cert

variable {u : ℝ → ℝ} {Dc Du Dg Dp : ℕ}

lemma sV_range (r a : ℕ → Pt) (s len : ℕ) :
    sV ((List.range' s len).map r) ((List.range' s len).map a)
      = ∑ j ∈ Finset.Ico s (s+len), (r j).1 * (a j).2 := by
  induction len generalizing s with
  | zero => simp [sV]
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons, sV, ih,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : s < s + (len+1))]
    congr 2
    rw [show s + 1 + len = s + (len + 1) by omega]

lemma sM_range (r a : ℕ → Pt) (s len : ℕ) :
    sM ((List.range' s len).map r) ((List.range' s len).map a)
      = ∑ j ∈ Finset.Ico s (s+len), (r j).2 * (a j).1 := by
  induction len generalizing s with
  | zero => simp [sM]
  | succ len ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons, sM, ih,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : s < s + (len+1))]
    congr 2
    rw [show s + 1 + len = s + (len + 1) by omega]

lemma sG_range (r : ℕ → Pt) (s len : ℕ) :
    sG ((List.range' s len).map r) = ∑ j ∈ Finset.Ico s (s+len), (r j).1 := by
  induction len generalizing s with
  | zero => simp [sG]
  | succ len ih =>
    rw [List.range'_succ, Finset.sum_eq_sum_Ico_succ_bot (by omega : s < s + (len+1))]
    show (r s).1 + sG ((List.range' (s+1) len).map r) = _
    rw [ih, show s + 1 + len = s + (len + 1) by omega]

lemma sP_range (r : ℕ → Pt) (s len : ℕ) :
    sP ((List.range' s len).map r) = ∑ j ∈ Finset.Ico s (s+len), (r j).2 := by
  induction len generalizing s with
  | zero => simp [sP]
  | succ len ih =>
    rw [List.range'_succ, Finset.sum_eq_sum_Ico_succ_bot (by omega : s < s + (len+1))]
    show (r s).2 + sP ((List.range' (s+1) len).map r) = _
    rw [ih, show s + 1 + len = s + (len + 1) by omega]

/-- The check of one instance. -/
def check (K : List Pt) (Dg Dp : ℕ) (rem : List Pt) : Bool :=
  dfsA K (convs K) Dg Dp (lastC K) rem K 0 0

/-- **Soundness of the certificate.** -/
theorem check_sound (hDc : 0 < Dc) (hDu : 0 < Du) (hDg : 0 < Dg) (hDp : 0 < Dp)
    (a0 : Pt) (t : List Pt) (hP : PLon u Dc Du (a0 :: t)) (r : ℕ → Pt) (n : ℕ)
    (hg : ∑ j ∈ Finset.range n, (r j).1 = Dg) (hp : ∑ j ∈ Finset.range n, (r j).2 = Dp)
    (hchk : check (a0 :: t) Dg Dp ((List.range' 0 n).map r) = true)
    (w : ℕ → ℝ) (hw : ∀ i j, i ≤ j → j < n → w i ≤ w j)
    (hwI : ∀ i < n, w i ∈ Set.Icc (rc Dc a0) ((lastC (a0 :: t) : ℝ) / Dc)) :
    ∑ j ∈ Finset.range n, ((r j).1 : ℝ) / Dg * u (w j)
      ≤ u (∑ j ∈ Finset.range n, ((r j).2 : ℝ) / Dp * w j) := by
  classical
  set K := a0 :: t with hK
  set c0 := rc Dc a0 with hc0
  set c1 := ((lastC K : ℕ) : ℝ) / Dc with hc1
  set γ : Fin n → ℝ := fun i => ((r i).1 : ℝ) / Dg with hγ
  set π : Fin n → ℝ := fun i => ((r i).2 : ℝ) / Dp with hπ
  have hDgr : (0:ℝ) < Dg := by exact_mod_cast hDg
  have hDpr : (0:ℝ) < Dp := by exact_mod_cast hDp
  have hDcr : (0:ℝ) < Dc := by exact_mod_cast hDc
  have hDur : (0:ℝ) < Du := by exact_mod_cast hDu
  have hπ0 : ∀ i, 0 ≤ π i := fun i => by simp only [hπ]; positivity
  have hπ1 : ∑ i, π i = 1 := by
    simp only [hπ]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((r i).2 : ℝ) / Dp), ← Finset.sum_div,
      ← Nat.cast_sum, hp, div_self hDpr.ne']
  have hmeanI : ∀ x : Fin n → ℝ, x ∈ MonoBox n c0 c1 → ∑ i, π i * x i ∈ Set.Icc c0 c1 := by
    intro x hx
    constructor
    · calc c0 = ∑ i, π i * c0 := by rw [← Finset.sum_mul, hπ1, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx.2 i).1 (hπ0 i))
    · calc ∑ i, π i * x i ≤ ∑ i, π i * c1 :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx.2 i).2 (hπ0 i))
        _ = c1 := by rw [← Finset.sum_mul, hπ1, one_mul]
  have hucont : ContinuousOn u (Set.Icc c0 c1) := PLon_cont hDc t a0 hP
  set f : (Fin n → ℝ) → ℝ := fun x => ∑ i, γ i * u (x i) - u (∑ i, π i * x i) with hf
  have hfc : ContinuousOn f (MonoBox n c0 c1) := by
    apply ContinuousOn.sub
    · refine continuousOn_finset_sum _ (fun i _ => continuousOn_const.mul ?_)
      exact hucont.comp (continuous_apply i).continuousOn (fun x hx => hx.2 i)
    · refine hucont.comp (Continuous.continuousOn (by fun_prop)) (fun x hx => hmeanI x hx)
  set wv : Fin n → ℝ := fun i => w i with hwv
  have hwv_mem : wv ∈ MonoBox n c0 c1 :=
    ⟨fun i j hij => hw i j hij j.2, fun i => hwI i i.2⟩
  have hgoal : f wv = ∑ j ∈ Finset.range n, ((r j).1 : ℝ) / Dg * u (w j)
      - u (∑ j ∈ Finset.range n, ((r j).2 : ℝ) / Dp * w j) := by
    simp only [hf, hγ, hπ, hwv]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((r i).1 : ℝ) / Dg * u (w i)),
      Fin.sum_univ_eq_sum_range (fun i => ((r i).2 : ℝ) / Dp * w i)]
  suffices h : f wv ≤ 0 by rw [hgoal] at h; linarith
  obtain ⟨x, hxK, hxmax, hxext⟩ := exists_extremal_max _ (isCompact_monoBox n c0 c1)
    ⟨wv, hwv_mem⟩ f hfc
  refine le_trans (hxmax wv hwv_mem) ?_
  set m := ∑ i, π i * x i with hm
  let IsKnot : ℝ → Prop := fun z => ∃ b ∈ K, z = rc Dc b
  have hc0K : IsKnot c0 := ⟨a0, List.mem_cons_self .., rfl⟩
  have hlast : ∀ (s : List Pt) (a : Pt), ∃ b ∈ a :: s, b.1 = lastC (a :: s) := by
    intro s
    induction s with
    | nil => intro a; exact ⟨a, List.mem_cons_self .., rfl⟩
    | cons b s ih =>
      intro a
      obtain ⟨c, hc, e⟩ := ih b
      exact ⟨c, List.mem_cons_of_mem _ hc, e⟩
  have hc1K : IsKnot c1 := by
    obtain ⟨b, hb, e⟩ := hlast t a0
    refine ⟨b, hb, ?_⟩
    rw [hc1, rc, e]
  have hint : ∀ i, ¬ IsKnot (x i) → x i ∈ Set.Ioo c0 c1 := by
    intro i hi
    refine ⟨lt_of_le_of_ne (hxK.2 i).1 ?_, lt_of_le_of_ne (hxK.2 i).2 ?_⟩
    · intro e; exact hi (e ▸ hc0K)
    · intro e; exact hi (e ▸ hc1K)
  -- affine shape at a non-knot value
  have haff : ∀ i, ¬ IsKnot (x i) → ∃ δ > 0, ∃ s : ℝ, ∀ e : ℝ, |e| < δ → u (x i + e) = u (x i) + s * e := by
    intro i hi
    obtain ⟨δ, hδ, sL, sR, k1, k2⟩ := PLon_local hDc t a0 hP (x i) (hint i hi).1 (hint i hi).2
    have hs : sL = sR := by
      rcases k2 with k | ⟨p, b, q, m1, m2, _⟩
      · exact k
      · exact absurd ⟨b, m1, m2⟩ hi
    refine ⟨δ, hδ, sR, fun e he => ?_⟩
    rcases le_total 0 e with h0 | h0
    · exact (k1 e h0 (by rwa [abs_of_nonneg h0] at he)).1
    · have := (k1 (-e) (by linarith) (by rwa [abs_of_nonpos h0] at he)).2
      rw [sub_neg_eq_add] at this
      rw [this, hs]; ring
  set B : ℝ → Finset (Fin n) := fun z => Finset.univ.filter (fun i => x i = z) with hB
  set PB : ℝ → ℝ := fun z => ∑ i ∈ B z, π i with hPB
  set GB : ℝ → ℝ := fun z => ∑ i ∈ B z, γ i with hGB
  have hPB0 : ∀ z, 0 ≤ PB z := fun z => Finset.sum_nonneg (fun i _ => hπ0 i)
  -- effect of moving blocks
  have hmoveV : ∀ (z : ℝ) (s e : ℝ), (u (z + e) = u z + s * e) →
      ∑ i, γ i * u (x i + if x i = z then e else 0) = ∑ i, γ i * u (x i) + GB z * (s * e) := by
    intro z s e he
    have : ∀ i, γ i * u (x i + if x i = z then e else 0)
        = γ i * u (x i) + (if x i = z then γ i * (s * e) else 0) := by
      intro i
      split
      · next h => rw [h, he]; ring
      · simp
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_mul]
  have hmoveM : ∀ (z e : ℝ), ∑ i, π i * (x i + if x i = z then e else 0) = m + PB z * e := by
    intro z e
    have : ∀ i, π i * (x i + if x i = z then e else 0) = π i * x i + (if x i = z then π i * e else 0) := by
      intro i
      split <;> ring
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_mul]
  -- (1) every non-knot block has positive mass and the mean is a convex kink
  have hcl : ∀ i0, ¬ IsKnot (x i0) → 0 < PB (x i0) ∧ ∃ q ∈ convs K, m = rc Dc q := by
    intro i0 hi0
    set z := x i0 with hz
    obtain ⟨δ1, hδ1, s, hs⟩ := haff i0 hi0
    obtain ⟨δ2, hδ2, hmv⟩ := blocks_move hxK {z} (fun y hy => by
      rw [Finset.mem_singleton] at hy; rw [hy]; exact hint i0 hi0)
    have hbox : ∀ e : ℝ, |e| < δ2 → (fun i => x i + if x i = z then e else 0) ∈ MonoBox n c0 c1 := by
      intro e he
      refine hmv (fun y => if y = z then e else 0) (fun y hy => ?_) (fun y => ?_)
      · rw [Finset.mem_singleton] at hy
        simp [hy]
      · by_cases h : y = z
        · simp [h, he]
        · simp [h, hδ2]
    -- the common contradiction
    have key : ∀ δ3 > 0, (∀ e, 0 < e → e < δ3 → u (m + PB z * e) + u (m - PB z * e) ≤ 2 * u m) → False := by
      intro δ3 hδ3 hconc
      set e := min δ1 (min δ2 δ3) / 2 with he
      have hmin : 0 < min δ1 (min δ2 δ3) := lt_min hδ1 (lt_min hδ2 hδ3)
      have he0 : 0 < e := by positivity
      have h1 : e < δ1 := lt_of_lt_of_le (half_lt_self hmin) (min_le_left _ _)
      have h2 : e < δ2 := lt_of_lt_of_le (half_lt_self hmin) (le_trans (min_le_right _ _) (min_le_left _ _))
      have h3 : e < δ3 := lt_of_lt_of_le (half_lt_self hmin) (le_trans (min_le_right _ _) (min_le_right _ _))
      set v : Fin n → ℝ := fun i => if x i = z then e else 0 with hv
      have ep : x + v = (fun i => x i + if x i = z then e else 0) := rfl
      have em : x - v = (fun i => x i + if x i = z then -e else 0) := by
        funext i
        simp only [Pi.sub_apply, hv]
        split <;> ring
      have b1 : x + v ∈ MonoBox n c0 c1 := by rw [ep]; exact hbox e (by rwa [abs_of_pos he0])
      have b2 : x - v ∈ MonoBox n c0 c1 := by
        rw [em]; exact hbox (-e) (by rwa [abs_neg, abs_of_pos he0])
      have f1 : f (x+v) = ∑ i, γ i * u (x i) + GB z * (s * e) - u (m + PB z * e) := by
        rw [ep]; simp only [hf]
        rw [hmoveV z s e (hs e (by rwa [abs_of_pos he0])), hmoveM]
      have f2 : f (x-v) = ∑ i, γ i * u (x i) + GB z * (s * -e) - u (m - PB z * e) := by
        rw [em]; simp only [hf]
        rw [hmoveV z s (-e) (hs (-e) (by rwa [abs_neg, abs_of_pos he0])), hmoveM]
        rw [mul_neg (PB z), ← sub_eq_add_neg]
      have fx : f x = ∑ i, γ i * u (x i) - u m := rfl
      have := hxext v b1 b2 (by rw [f1, f2, fx]; have := hconc e he0 h3; linarith)
      have h0 := congrFun this i0
      simp only [hv, Pi.zero_apply, ← hz, if_true] at h0
      exact he0.ne' h0
    have hPz : 0 < PB z := by
      rcases eq_or_lt_of_le (hPB0 z) with h | h
      · exact absurd (key 1 one_pos (fun e _ _ => by rw [← h]; simp [two_mul])) not_false
      · exact h
    refine ⟨hPz, ?_⟩
    by_contra hno
    -- the mean is interior
    have hmI := hmeanI x hxK
    have hπi : ∃ i ∈ B z, 0 < π i := by
      by_contra hc
      push Not at hc
      exact absurd (Finset.sum_nonpos hc) (not_le.2 hPz)
    obtain ⟨j, hj, hπj⟩ := hπi
    have hxj : x j = z := (Finset.mem_filter.1 hj).2
    have hzI := hint i0 hi0
    rw [← hz] at hzI
    have m1 : c0 < m := by
      have : ∑ i, π i * c0 < ∑ i, π i * x i :=
        Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hxK.2 i).1 (hπ0 i))
          ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hxj ▸ hzI.1) hπj⟩
      rwa [← Finset.sum_mul, hπ1, one_mul] at this
    have m2 : m < c1 := by
      have : ∑ i, π i * x i < ∑ i, π i * c1 :=
        Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hxK.2 i).2 (hπ0 i))
          ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hxj ▸ hzI.2) hπj⟩
      rwa [← Finset.sum_mul, hπ1, one_mul] at this
    obtain ⟨δ, hδ, sL, sR, k1, k2⟩ := PLon_local hDc t a0 hP m m1 m2
    have hle : sR ≤ sL := by
      rcases k2 with k | ⟨p, b, q, mem, mb, eL, eR, h1, h2, h3, h4, hcv⟩
      · exact le_of_eq k.symm
      · by_contra hlt
        push Not at hlt
        rw [eL, eR] at hlt
        exact hno ⟨b, hcv (slope_cross hDc hDu h1 h2 h3 h4 hlt), mb⟩
    refine key (δ / PB z) (div_pos hδ hPz) (fun e he0 he => ?_)
    have hs0 : 0 ≤ PB z * e := mul_nonneg hPz.le he0.le
    have hsδ : PB z * e < δ := by
      rw [lt_div_iff₀ hPz] at he; linarith
    obtain ⟨a1, a2⟩ := k1 _ hs0 hsδ
    rw [a1, a2]
    have := mul_le_mul_of_nonneg_right hle hs0
    linarith
  -- (2) only one non-knot value
  have huniq : ∀ i0 i1, ¬ IsKnot (x i0) → ¬ IsKnot (x i1) → x i0 = x i1 := by
    intro i0 i1 hi0 hi1
    by_contra hne
    set z := x i0 with hz
    set z' := x i1 with hz'
    obtain ⟨δ1, hδ1, s, hs⟩ := haff i0 hi0
    obtain ⟨δ1', hδ1', s', hs'⟩ := haff i1 hi1
    have hP1 := (hcl i0 hi0).1
    have hP2 := (hcl i1 hi1).1
    rw [← hz] at hP1
    rw [← hz'] at hP2
    obtain ⟨δ2, hδ2, hmv⟩ := blocks_move hxK {z, z'} (fun y hy => by
      rcases Finset.mem_insert.1 hy with h | h
      · rw [h]; exact hint i0 hi0
      · rw [Finset.mem_singleton] at h; rw [h]; exact hint i1 hi1)
    set M := PB z + PB z' with hM
    have hM0 : 0 < M := by positivity
    set e := min δ1 (min δ1' δ2) / (2 * M) with he
    have hmin : 0 < min δ1 (min δ1' δ2) := lt_min hδ1 (lt_min hδ1' hδ2)
    have he0 : 0 < e := by positivity
    have hbnd : ∀ P : ℝ, 0 ≤ P → P ≤ M → |e * P| < min δ1 (min δ1' δ2) := by
      intro P h0 h1
      rw [abs_of_nonneg (mul_nonneg he0.le h0)]
      have : e * M = min δ1 (min δ1' δ2) / 2 := by rw [he]; field_simp
      have := mul_le_mul_of_nonneg_left h1 he0.le
      linarith [half_lt_self hmin]
    have b1 := hbnd (PB z') hP2.le (by linarith)
    have b2 := hbnd (PB z) hP1.le (by linarith)
    set v : Fin n → ℝ := fun i => (if x i = z then e * PB z' else 0) + (if x i = z' then -(e * PB z) else 0)
      with hv
    have hbox : ∀ σ : ℝ, |σ| = 1 → x + σ • v ∈ MonoBox n c0 c1 := by
      intro σ hσ
      have := hmv (fun y => σ * ((if y = z then e * PB z' else 0) + (if y = z' then -(e * PB z) else 0)))
        (fun y hy => by
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          simp [hy.1, hy.2])
        (fun y => by
          rw [abs_mul, hσ, one_mul]
          have l1 : |e * PB z'| < δ2 := lt_of_lt_of_le b1 (le_trans (min_le_right _ _) (min_le_right _ _))
          have l2 : |e * PB z| < δ2 := lt_of_lt_of_le b2 (le_trans (min_le_right _ _) (min_le_right _ _))
          by_cases h1 : y = z
          · have h2 : y ≠ z' := h1 ▸ hne
            rwa [if_pos h1, if_neg h2, add_zero]
          · by_cases h2 : y = z'
            · rwa [if_neg h1, if_pos h2, zero_add, abs_neg]
            · simp [h1, h2, hδ2])
      exact this
    have hfv : ∀ σ : ℝ, |σ| = 1 →
        f (x + σ • v) = f x + σ * (GB z * s * (e * PB z') - GB z' * s' * (e * PB z)) := by
      intro σ hσ
      have c1' : |σ * (e * PB z')| < δ1 := by
        rw [abs_mul, hσ, one_mul]; exact lt_of_lt_of_le b1 (min_le_left _ _)
      have c2' : |σ * -(e * PB z)| < δ1' := by
        rw [abs_mul, hσ, one_mul, abs_neg]
        exact lt_of_lt_of_le b2 (le_trans (min_le_right _ _) (min_le_left _ _))
      have hV : ∑ i, γ i * u ((x + σ • v) i) = ∑ i, γ i * u (x i)
          + GB z * (s * (σ * (e * PB z'))) + GB z' * (s' * (σ * -(e * PB z))) := by
        have : ∀ i, γ i * u ((x + σ • v) i) = γ i * u (x i)
            + (if x i = z then γ i * (s * (σ * (e * PB z'))) else 0)
            + (if x i = z' then γ i * (s' * (σ * -(e * PB z))) else 0) := by
          intro i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv]
          by_cases h1 : x i = z
          · have h2 : x i ≠ z' := h1 ▸ hne
            rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, add_zero, add_zero, h1, hs _ c1']
            ring
          · by_cases h2 : x i = z'
            · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, zero_add, add_zero, h2, hs' _ c2']
              ring
            · simp [h1, h2]
        rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul]
      have hMn : ∑ i, π i * (x + σ • v) i = m := by
        have : ∀ i, π i * (x + σ • v) i = π i * x i
            + (if x i = z then π i * (σ * (e * PB z')) else 0)
            + (if x i = z' then π i * (σ * -(e * PB z)) else 0) := by
          intro i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv]
          split <;> split <;> ring
        rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul]
        show m + PB z * (σ * (e * PB z')) + PB z' * (σ * -(e * PB z)) = m
        ring
      simp only [hf]
      rw [hV, hMn]
      ring
    have e1 : x + v = x + (1:ℝ) • v := by rw [one_smul]
    have e2 : x - v = x + (-1:ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
    have := hxext v (e1 ▸ hbox 1 abs_one) (e2 ▸ hbox (-1) (by simp))
      (by rw [e1, e2, hfv 1 abs_one, hfv (-1) (by simp)]; linarith)
    have h0 := congrFun this i0
    have hne' : x i0 ≠ z' := hne
    simp only [hv, Pi.zero_apply, ← hz, if_true] at h0
    rw [if_neg hne, add_zero] at h0
    exact (mul_pos he0 hP2).ne' h0
  -- (3) the classification: choose knots
  set A : ℕ → Pt := fun j => if h : ∃ hj : j < n, IsKnot (x ⟨j, hj⟩) then
    Classical.choose h.2 else (0,0) with hA
  have hAspec : ∀ j (hj : j < n), IsKnot (x ⟨j, hj⟩) → A j ∈ K ∧ x ⟨j, hj⟩ = rc Dc (A j) := by
    intro j hj hk
    have h : ∃ hj : j < n, IsKnot (x ⟨j, hj⟩) := ⟨hj, hk⟩
    simp only [hA, dif_pos h]
    exact Classical.choose_spec h.2
  have hrcle : ∀ a b : Pt, rc Dc a ≤ rc Dc b → a.1 ≤ b.1 := by
    intro a b h
    unfold rc at h
    exact_mod_cast (div_le_div_iff_of_pos_right hDcr).1 h
  have hKsorted : SortedK K := PLon_sorted _ hP
  have hAsorted : ∀ i j (hi : i < n) (hj : j < n), i ≤ j → IsKnot (x ⟨i, hi⟩) →
      IsKnot (x ⟨j, hj⟩) → (A i).1 ≤ (A j).1 := by
    intro i j hi hj hij k1 k2
    apply hrcle
    rw [← (hAspec i hi k1).2, ← (hAspec j hj k2).2]
    exact hxK.1 (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
  -- sums over Fin n and over ranges
  set xn : ℕ → ℝ := fun j => if hj : j < n then x ⟨j, hj⟩ else 0 with hxn
  have hxn' : ∀ i : Fin n, xn i = x i := fun i => by simp [hxn, i.2]
  have hfx : f x = ∑ j ∈ Finset.range n, ((r j).1 : ℝ) / Dg * u (xn j) - u m := by
    simp only [hf, hγ]
    rw [← hm, ← Fin.sum_univ_eq_sum_range (fun j => ((r j).1 : ℝ) / Dg * u (xn j))]
    simp only [hxn']
  have hmr : m = ∑ j ∈ Finset.range n, ((r j).2 : ℝ) / Dp * xn j := by
    rw [hm, ← Fin.sum_univ_eq_sum_range (fun j => ((r j).2 : ℝ) / Dp * xn j)]
    simp only [hxn', hπ]
  have hVsum : ∀ I : Finset ℕ, (∀ j ∈ I, j < n ∧ xn j = rc Dc (A j) ∧ u (xn j) = rv Du (A j)) →
      ∑ j ∈ I, ((r j).1 : ℝ) / Dg * u (xn j)
        = ((∑ j ∈ I, (r j).1 * (A j).2 : ℕ) : ℝ) / Dg / Du := by
    intro I hI
    rw [Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(hI j hj).2.2, rv]
    push_cast; ring
  have hMsum : ∀ I : Finset ℕ, (∀ j ∈ I, j < n ∧ xn j = rc Dc (A j) ∧ u (xn j) = rv Du (A j)) →
      ∑ j ∈ I, ((r j).2 : ℝ) / Dp * xn j
        = ((∑ j ∈ I, (r j).2 * (A j).1 : ℕ) : ℝ) / Dp / Dc := by
    intro I hI
    rw [Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(hI j hj).2.1, rc]
    push_cast; ring
  have hgood : ∀ j (hj : j < n), IsKnot (x ⟨j, hj⟩) →
      j < n ∧ xn j = rc Dc (A j) ∧ u (xn j) = rv Du (A j) := by
    intro j hj hk
    have h1 := hAspec j hj hk
    have e : xn j = rc Dc (A j) := by rw [show xn j = x ⟨j, hj⟩ from hxn' ⟨j, hj⟩, h1.2]
    exact ⟨hj, e, by rw [e]; exact (PLon_mem _ hP _ h1.1).1⟩
  have hmI := hmeanI x hxK
  by_cases hall : ∀ i, IsKnot (x i)
  · -- all values are knots
    have hI : ∀ j ∈ Finset.range n, j < n ∧ xn j = rc Dc (A j) ∧ u (xn j) = rv Du (A j) :=
      fun j hj => hgood j (Finset.mem_range.1 hj) (hall _)
    have hch : Chosen ((List.range' 0 n).map A) K := by
      constructor
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 0) (n := n))
        intro i j hi hj hij
        simp only [List.mem_range'_1, Nat.zero_le, zero_add, true_and] at hi hj
        exact hAsorted i j hi hj hij.le (hall _) (hall _)
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
        simp only [List.mem_range'_1, Nat.zero_le, zero_add, true_and] at hj
        exact (hAspec j hj (hall _)).1
    have := dfsA_knots K (convs K) Dg Dp (lastC K) _ K 0 0 hchk hKsorted _ (by simp) hch
    rw [sV_range, sM_range, zero_add, zero_add, zero_add, ← Finset.range_eq_Ico] at this
    have hm' : m = ((∑ j ∈ Finset.range n, (r j).2 * (A j).1 : ℕ) : ℝ) / Dp / Dc := by
      rw [hmr, hMsum _ hI]
    have hMlo : a0.1 * Dp ≤ ∑ j ∈ Finset.range n, (r j).2 * (A j).1 := by
      have h : c0 ≤ m := hmI.1
      rw [hm', hc0, rc, div_le_div_iff_of_pos_right hDcr, le_div_iff₀ hDpr] at h
      exact_mod_cast h
    have := final1_sound Dg Dp hDc hDu hDg hDp a0 t hP _ _ hMlo this
    rw [hfx, hVsum _ hI, hm']
    linarith
  · -- one free block
    push Not at hall
    obtain ⟨iz, hiz⟩ := hall
    set z := x iz with hz
    have hBne : (B z).Nonempty := ⟨iz, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz.symm⟩⟩
    set i0 := (B z).min' hBne with hi0
    set i1 := (B z).max' hBne with hi1
    have hx0 : x i0 = z := (Finset.mem_filter.1 (Finset.min'_mem _ hBne)).2
    have hx1 : x i1 = z := (Finset.mem_filter.1 (Finset.max'_mem _ hBne)).2
    have h01 : i0.1 ≤ i1.1 := Finset.min'_le_max' _ hBne
    have hBlock : ∀ j (hj : j < n), (x ⟨j, hj⟩ = z ↔ i0.1 ≤ j ∧ j ≤ i1.1) := by
      intro j hj
      constructor
      · intro h
        have hmem : (⟨j, hj⟩ : Fin n) ∈ B z := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
        exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩
      · rintro ⟨a, b⟩
        have l1 := hxK.1 (show i0 ≤ ⟨j, hj⟩ from a)
        have l2 := hxK.1 (show (⟨j, hj⟩ : Fin n) ≤ i1 from b)
        rw [hx0] at l1; rw [hx1] at l2
        exact le_antisymm l2 l1
    have hknot_out : ∀ j (hj : j < n), ¬ (i0.1 ≤ j ∧ j ≤ i1.1) → IsKnot (x ⟨j, hj⟩) := by
      intro j hj hout
      by_contra hk
      have := huniq _ iz hk hiz
      exact hout ((hBlock j hj).1 this)
    have hi1n : i1.1 < n := i1.2
    set b0 := i0.1 with hb0
    set b1 := i1.1 with hb1
    have hsplit : List.range' 0 n = List.range' 0 b0 ++ b0 ::
        (List.range' (b0+1) (b1-b0) ++ List.range' (b1+1) (n-b1-1)) := by
      have e1 : List.range' (b0+1) (b1-b0) ++ List.range' (b1+1) (n-b1-1)
          = List.range' (b0+1) (n-b0-1) := by
        have := List.range'_append_1 (s := b0+1) (m := b1-b0) (n := n-b1-1)
        rwa [show b0+1+(b1-b0) = b1+1 by omega, show b1-b0 + (n-b1-1) = n-b0-1 by omega] at this
      have e2 : b0 :: List.range' (b0+1) (n-b0-1) = List.range' b0 (n-b0) := by
        rw [show n-b0 = (n-b0-1)+1 by omega, List.range'_succ]
        rfl
      rw [e1, e2]
      have := List.range'_append_1 (s := 0) (m := b0) (n := n-b0)
      rw [zero_add, show b0 + (n-b0) = n by omega] at this
      exact this.symm
    have hchk' : dfsA K (convs K) Dg Dp (lastC K)
        ((List.range' 0 b0).map r ++ r b0 :: ((List.range' (b0+1) (b1-b0)).map r ++
          (List.range' (b1+1) (n-b1-1)).map r)) K 0 0 = true := by
      have := hchk
      unfold check at this
      rw [hsplit] at this
      simpa using this
    have hI1 : ∀ j ∈ Finset.Ico 0 (0+b0), j < n ∧ xn j = rc Dc (A j) ∧ u (xn j) = rv Du (A j) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact hgood j (by omega) (hknot_out j (by omega) (by omega))
    have hI3 : ∀ j ∈ Finset.Ico (b1+1) (b1+1+(n-b1-1)),
        j < n ∧ xn j = rc Dc (A j) ∧ u (xn j) = rv Du (A j) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact hgood j (by omega) (hknot_out j (by omega) (by omega))
    have hch : Chosen ((List.range' 0 b0).map A ++ (List.range' (b1+1) (n-b1-1)).map A) K := by
      rw [← List.map_append]
      have hmem : ∀ j ∈ List.range' 0 b0 ++ List.range' (b1+1) (n-b1-1),
          j < n ∧ ¬ (b0 ≤ j ∧ j ≤ b1) := by
        intro j hj
        rw [List.mem_append, List.mem_range'_1, List.mem_range'_1] at hj
        omega
      constructor
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (R := fun a b => a < b) ?_ ?_
        · intro i j hi hj hij
          exact hAsorted i j (hmem i hi).1 (hmem j hj).1 hij.le
            (hknot_out i _ (hmem i hi).2) (hknot_out j _ (hmem j hj).2)
        · rw [List.pairwise_append]
          refine ⟨List.pairwise_lt_range', List.pairwise_lt_range', fun i hi j hj => ?_⟩
          rw [List.mem_range'_1] at hi hj
          omega
      · intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
        exact (hAspec j (hmem j hj).1 (hknot_out j _ (hmem j hj).2)).1
    obtain ⟨lo, hi, hlo, hhi, hfin⟩ := dfsA_block K (convs K) Dg Dp (lastC K) _ _ _ _ K 0 0 hchk'
      hKsorted _ _ (by simp) (by simp) hch
    obtain ⟨hPz, q, hq, hmq⟩ := hcl iz hiz
    rw [← hz] at hPz
    have hfq := List.all_eq_true.1 hfin q hq
    simp only [sV_range, sM_range, sG_range, sP_range, Nat.zero_add] at hfq
    set V := ∑ j ∈ Finset.Ico 0 b0, (r j).1 * (A j).2
      + ∑ j ∈ Finset.Ico (b1+1) (b1+1+(n-b1-1)), (r j).1 * (A j).2 with hV
    set M := ∑ j ∈ Finset.Ico 0 b0, (r j).2 * (A j).1
      + ∑ j ∈ Finset.Ico (b1+1) (b1+1+(n-b1-1)), (r j).2 * (A j).1 with hM
    set G := (r b0).1 + ∑ j ∈ Finset.Ico (b0+1) (b0+1+(b1-b0)), (r j).1 with hG
    set P := (r b0).2 + ∑ j ∈ Finset.Ico (b0+1) (b0+1+(b1-b0)), (r j).2 with hPdef
    have hfq' : finQ K Dg Dp V M G P lo hi q = true := by
      simpa only [Nat.zero_add] using hfq
    have hblk : ∀ g : ℕ → ℕ, g b0 + ∑ j ∈ Finset.Ico (b0+1) (b0+1+(b1-b0)), g j
        = ∑ j ∈ Finset.Ico b0 (b1+1), g j := by
      intro g
      rw [show b0+1+(b1-b0) = b1+1 by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega : b0 < b1+1)]
    have hdecomp : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.range n, g j
        = (∑ j ∈ Finset.Ico 0 (0+b0), g j) + (∑ j ∈ Finset.Ico b0 (b1+1), g j)
          + ∑ j ∈ Finset.Ico (b1+1) (b1+1+(n-b1-1)), g j := by
      intro g
      rw [zero_add, show b1+1+(n-b1-1) = n by omega, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega : b0 ≤ b1+1),
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega : b1+1 ≤ n)]
    have hxblk : ∀ j ∈ Finset.Ico b0 (b1+1), xn j = z := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hjn : j < n := by omega
      rw [show xn j = x ⟨j, hjn⟩ from hxn' ⟨j, hjn⟩]
      exact (hBlock j hjn).2 (by omega)
    have hVblk : ∑ j ∈ Finset.Ico b0 (b1+1), ((r j).1 : ℝ) / Dg * u (xn j) = (G:ℝ) / Dg * u z := by
      rw [hG, hblk (fun j => (r j).1), Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j hj => by rw [hxblk j hj])
    have hMblk : ∑ j ∈ Finset.Ico b0 (b1+1), ((r j).2 : ℝ) / Dp * xn j = (P:ℝ) / Dp * z := by
      rw [hPdef, hblk (fun j => (r j).2), Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j hj => by rw [hxblk j hj])
    have hPBP : PB z = (P:ℝ) / Dp := by
      have h1 : PB z = ∑ j ∈ Finset.range n, if i0.1 ≤ j ∧ j ≤ i1.1 then ((r j).2 : ℝ) / Dp else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => if i0.1 ≤ j ∧ j ≤ i1.1 then ((r j).2 : ℝ) / Dp else 0)]
        simp only [hPB, hB, Finset.sum_filter, hπ]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have := hBlock i.1 i.2
        simp only [Fin.eta] at this
        simp only [this, hb0, hb1]
      rw [h1, ← Finset.sum_filter, hPdef, hblk (fun j => (r j).2), Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, ← hb0, ← hb1]
      omega
    have hPpos : 0 < P := by
      rw [hPBP] at hPz
      have h2 : (0:ℝ) < P := (div_pos_iff_of_pos_right hDpr).1 hPz
      exact_mod_cast h2
    have hmeq : m = (M:ℝ) / Dp / Dc + (P:ℝ) / Dp * z := by
      rw [Nat.zero_add] at hI1
      rw [hmr, hdecomp, Nat.zero_add, hMsum _ hI1, hMsum _ hI3, hMblk, hM, Nat.cast_add]
      ring
    have hq1 : (q.1:ℝ) * Dp = M + P * z * Dc := by
      have : (q.1:ℝ) / Dc = (M:ℝ) / Dp / Dc + (P:ℝ) / Dp * z := by
        rw [← hmeq, hmq, rc]
      field_simp at this
      linear_combination this
    have hzI := hint iz hiz
    rw [← hz] at hzI
    have hz0 : 0 ≤ z := le_trans (by rw [hc0, rc]; positivity) hzI.1.le
    have hMq : M ≤ q.1 * Dp := by
      have h2 : (M:ℝ) ≤ (q.1:ℝ) * Dp := by
        rw [hq1]
        have : (0:ℝ) ≤ P * z * Dc := by positivity
        linarith
      exact_mod_cast h2
    have hN0 : ((q.1 * Dp - M : ℕ) : ℝ) = P * z * Dc := by
      rw [Nat.cast_sub hMq, Nat.cast_mul, hq1]; ring
    have hloz : (lo:ℝ) / Dc ≤ z ∧ a0.1 ≤ lo := by
      rcases hlo with h | ⟨a, ha, h⟩
      · have : lo = a0.1 := by rw [h]; rfl
        exact ⟨by rw [this]; exact hzI.1.le, this.ge⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
        rw [List.mem_range'_1] at hj
        have hjn : j < n := by omega
        have hk := hknot_out j hjn (by omega)
        have s1 := hAspec j hjn hk
        refine ⟨?_, ?_⟩
        · rw [h]
          show rc Dc (A j) ≤ z
          rw [← s1.2, ← hx0]
          exact hxK.1 (show (⟨j, hjn⟩ : Fin n) ≤ i0 from by
            show j ≤ i0.1
            omega)
        · rw [h]
          apply hrcle
          rw [← s1.2]
          exact (hxK.2 _).1
    have hhiz : z ≤ (hi:ℝ) / Dc := by
      rcases hhi with h | ⟨a, ha, h⟩
      · rw [h]; exact hzI.2.le
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
        rw [List.mem_range'_1] at hj
        have hjn : j < n := by omega
        have hk := hknot_out j hjn (by omega)
        have s1 := hAspec j hjn hk
        rw [h]
        show z ≤ rc Dc (A j)
        rw [← s1.2, ← hx1]
        exact hxK.1 (show i1 ≤ (⟨j, hjn⟩ : Fin n) from by
          show i1.1 ≤ j
          omega)
    have hlo' : lo * P ≤ q.1 * Dp - M := by
      have h2 : (lo:ℝ) * P ≤ ((q.1 * Dp - M : ℕ) : ℝ) := by
        rw [hN0]
        have := (div_le_iff₀ hDcr).1 hloz.1
        have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) P)
        linarith
      exact_mod_cast h2
    have hhi' : q.1 * Dp - M ≤ hi * P := by
      have h2 : ((q.1 * Dp - M : ℕ) : ℝ) ≤ (hi:ℝ) * P := by
        rw [hN0]
        have := (le_div_iff₀ hDcr).1 hhiz
        have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) P)
        linarith
      exact_mod_cast h2
    have := finQ_sound Dg Dp hDc hDu hDg hDp a0 t hP V M G P lo hi q hMq hlo' hhi' hPpos hloz.2 hfq'
    have hzval : ((q.1 * Dp - M : ℕ) : ℝ) / P / Dc = z := by
      rw [hN0]
      have : (P:ℝ) ≠ 0 := by exact_mod_cast hPpos.ne'
      field_simp
    rw [hzval] at this
    have hum : u m = (q.2:ℝ) / Du := by
      rw [hmq]
      have : q ∈ K := by
        have : ∀ (l : List Pt), ∀ b ∈ convs l, b ∈ l := by
          intro l
          induction l with
          | nil => intro b hb; simp [convs] at hb
          | cons a l ih =>
            intro b hb
            match l, ih, hb with
            | [], _, hb => simp [convs] at hb
            | [_], _, hb => simp [convs] at hb
            | c :: d :: l', ih, hb =>
              rw [convs, List.mem_append] at hb
              rcases hb with hb | hb
              · split at hb
                · rw [List.mem_singleton] at hb
                  rw [hb]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                · cases hb
              · exact List.mem_cons_of_mem _ (ih b hb)
        exact this K q hq
      exact (PLon_mem _ hP _ this).1
    have hsumV : ∑ j ∈ Finset.range n, ((r j).1 : ℝ) / Dg * u (xn j)
        = (V:ℝ) / Dg / Du + (G:ℝ) / Dg * u z := by
      rw [Nat.zero_add] at hI1
      rw [hdecomp, Nat.zero_add, hVsum _ hI1, hVsum _ hI3, hVblk, hV, Nat.cast_add]
      ring
    rw [hfx, hsumV, hum]
    linarith

end Cert
end LPB1
