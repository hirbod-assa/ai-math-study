/-
rdu wave 2.  CLAIM rdu:wjumps (Proposition, number of jumps).
For a right-continuous step weighting with jump points tau_1<...<tau_J: (u,h) is WRA iff (J+1)-WRA, and
iff J-WRA when tau_J=1; consequently k-WRA and not WRA force at least k jump points in (0,1).
Main theorems: `LPB1.wjumps` (all three statements), `LPB1.step_reduction` (Lemma rduP:wstep: the lottery
X' with masses Delta tau_j at the quantiles z_j and 1-tau_J at the minimum has the same V_h and smaller mean).
Definitions against the document: the step weighting is `h s = sum_{j<J} [τ j ≤ s] γ j` with
0<τ 0<...<τ (J-1)<=1, h 1 = 1 (so sum γ = 1), as in the text (0-indexed); `X.quant t` is the largest value x
with P(X>=x) >= t, i.e. z_j = x_{iota(j)}.  γ_j >= 0 is not needed.  "at least k jump points in (0,1)" is
`k ≤ card {j<J | τ j < 1}`.  `IsUtility a b u`, `WRA`, `kWRA`: as in LP-B1.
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

/-! ## Quantiles and step weightings (proofs.tex, Lemma "step reduction") -/

namespace Lottery
variable (X : Lottery)

lemma quant_nonempty {t : ℝ} (ht : t ≤ 1) : (X.supp.filter (fun x => t ≤ X.S x)).Nonempty := by
  refine ⟨X.bot, Finset.mem_filter.2 ⟨X.bot_mem, ?_⟩⟩
  rw [X.S_eq_one_of_le (fun x hx => X.bot_le hx)]; exact ht

/-- `q t` = the largest value `x` with `P(X ≥ x) ≥ t`. -/
noncomputable def quant (t : ℝ) : ℝ :=
  if h : (X.supp.filter (fun x => t ≤ X.S x)).Nonempty then
    (X.supp.filter (fun x => t ≤ X.S x)).max' h else 0

lemma quant_spec {t : ℝ} (ht : t ≤ 1) : X.quant t ∈ X.supp ∧ t ≤ X.S (X.quant t) := by
  have h := X.quant_nonempty ht
  unfold quant
  rw [dif_pos h]
  exact Finset.mem_filter.1 (Finset.max'_mem _ h)

lemma le_quant {t x : ℝ} (ht : t ≤ 1) (hx : x ∈ X.supp) (h : t ≤ X.S x) : x ≤ X.quant t := by
  have hne := X.quant_nonempty ht
  unfold quant
  rw [dif_pos hne]
  exact Finset.le_max' _ x (Finset.mem_filter.2 ⟨hx, h⟩)

lemma Sgt_quant_lt {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) : X.Sgt (X.quant t) < t := by
  by_contra hc
  push Not at hc
  have hpos : 0 < X.Sgt (X.quant t) := lt_of_lt_of_le ht0 hc
  have hne : (X.supp.filter (fun x => X.quant t < x)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    unfold Lottery.Sgt at hpos
    rw [h, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  set y := (X.supp.filter (fun x => X.quant t < x)).min' hne with hy
  have hym := Finset.min'_mem _ hne
  rw [← hy, Finset.mem_filter] at hym
  have e : X.Sgt (X.quant t) = X.S y := X.Sgt_eq_S_of_gap hym.2
    (fun w hw h => Finset.min'_le _ w (Finset.mem_filter.2 ⟨hw, h⟩))
  have := X.le_quant ht hym.1 (e ▸ hc)
  exact absurd hym.2 (not_lt.2 this)

lemma window_iff {t x : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) (hx : x ∈ X.supp) :
    (X.Sgt x < t ∧ t ≤ X.S x) ↔ x = X.quant t := by
  constructor
  · rintro ⟨h1, h2⟩
    apply le_antisymm (X.le_quant ht hx h2)
    by_contra hc
    push Not at hc
    have := X.S_le_Sgt_of_lt hc
    linarith [(X.quant_spec ht).2]
  · intro h
    subst h
    exact ⟨X.Sgt_quant_lt ht0 ht, (X.quant_spec ht).2⟩

lemma quant_antitone {t t' : ℝ} (h : t ≤ t') (ht' : t' ≤ 1) : X.quant t' ≤ X.quant t :=
  X.le_quant (le_trans h ht') (X.quant_spec ht').1 (le_trans h (X.quant_spec ht').2)

end Lottery

/-- `V_h(X) = Σ_j γ_j u(q(τ_j))` for the step weighting `h(s) = Σ_{τ_j ≤ s} γ_j`. -/
lemma V_step (u h : ℝ → ℝ) (X : Lottery) (J : ℕ) (τ γ : ℕ → ℝ)
    (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1)
    (hh : ∀ s, h s = ∑ j ∈ Finset.range J, if τ j ≤ s then γ j else 0) :
    V u h X = ∑ j ∈ Finset.range J, γ j * u (X.quant (τ j)) := by
  unfold V
  have step : ∀ x ∈ X.supp, (h (X.S x) - h (X.Sgt x)) * u x
      = ∑ j ∈ Finset.range J, if x = X.quant (τ j) then γ j * u x else 0 := by
    intro x hx
    rw [hh, hh, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := hτ j (Finset.mem_range.1 hj)
    have hw := X.window_iff hj'.1 hj'.2 hx
    by_cases hx' : x = X.quant (τ j)
    · obtain ⟨h1, h2⟩ := hw.2 hx'
      rw [if_pos h2, if_neg (not_le.2 h1), if_pos hx', sub_zero]
    · rw [if_neg hx']
      by_cases h2 : τ j ≤ X.S x
      · have h1 : τ j ≤ X.Sgt x := by
          by_contra hc
          exact hx' (hw.1 ⟨not_le.1 hc, h2⟩)
        rw [if_pos h2, if_pos h1, sub_self, zero_mul]
      · have h1 : ¬ τ j ≤ X.Sgt x := fun hc => h2 (le_trans hc (X.Sgt_le_S x))
        rw [if_neg h2, if_neg h1, sub_self, zero_mul]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := hτ j (Finset.mem_range.1 hj)
  rw [Finset.sum_ite_eq' X.supp, if_pos (X.quant_spec hj'.2).1]

lemma clamp_tele (τ : ℕ → ℝ) (J : ℕ) (h0 : τ 0 = 0) (hm : ∀ j < J, τ j ≤ τ (j+1)) (s : ℝ)
    (hs : 0 ≤ s) :
    ∑ j ∈ Finset.range J, (max (τ j) (min (τ (j+1)) s) - τ j) = min (τ J) s := by
  induction J with
  | zero => simp [h0, hs]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => hm j (Nat.lt_succ_of_lt hj))]
    have := hm J (Nat.lt_succ_self J)
    rcases le_total s (τ J) with h | h
    · rw [min_eq_right h, min_eq_right (le_trans h this), max_eq_left h]; ring
    · rw [min_eq_left h, max_eq_right (le_min this h)]; ring

/-- Mean bound: `Σ_j (τ_{j+1} - τ_j) q(τ_{j+1}) ≤ E X` for `0 = τ_0 ≤ ... ≤ τ_J = 1`. -/
lemma mean_quant (X : Lottery) (J : ℕ) (τ : ℕ → ℝ) (h0 : τ 0 = 0) (h1 : τ J = 1)
    (hm : ∀ j < J, τ j ≤ τ (j+1)) (hle : ∀ j ≤ J, τ j ≤ 1) :
    ∑ j ∈ Finset.range J, (τ (j+1) - τ j) * X.quant (τ (j+1)) ≤ X.mean := by
  set c : ℕ → ℝ → ℝ := fun j s => max (τ j) (min (τ (j+1)) s) with hc
  have hmean : X.mean = ∑ j ∈ Finset.range J, ∑ x ∈ X.supp, (c j (X.S x) - c j (X.Sgt x)) * x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [← Finset.sum_mul]
    congr 1
    have e1 := clamp_tele τ J h0 hm (X.S x) (X.S_nonneg x)
    have e2 := clamp_tele τ J h0 hm (X.Sgt x) (X.Sgt_nonneg x)
    rw [h1, min_eq_right (X.S_le_one x)] at e1
    rw [h1, min_eq_right (X.Sgt_le_one x)] at e2
    have e3 : ∑ j ∈ Finset.range J, (c j (X.S x) - c j (X.Sgt x))
        = ∑ j ∈ Finset.range J, (max (τ j) (min (τ (j+1)) (X.S x)) - τ j)
          - ∑ j ∈ Finset.range J, (max (τ j) (min (τ (j+1)) (X.Sgt x)) - τ j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by simp only [hc]; ring)
    rw [e3, e1, e2, X.S_sub_Sgt hx]
  rw [hmean]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hjJ := Finset.mem_range.1 hj
  have hmj := hm j hjJ
  have h1j : τ (j+1) ≤ 1 := hle _ (Nat.succ_le_of_lt hjJ)
  have hj0 : 0 ≤ τ j := by
    have : ∀ k ≤ J, 0 ≤ τ k := by
      intro k hk
      induction k with
      | zero => exact h0.ge
      | succ k ih => exact le_trans (ih (Nat.le_of_succ_le hk)) (hm k hk)
    exact this j hjJ.le
  have htot : ∑ x ∈ X.supp, (c j (X.S x) - c j (X.Sgt x)) = τ (j+1) - τ j := by
    rw [X.sum_rank (c j)]
    have a : c j 1 = τ (j+1) := by simp only [hc]; rw [min_eq_left h1j, max_eq_right hmj]
    have b : c j 0 = τ j := by
      simp only [hc]
      rw [min_eq_right (le_trans hj0 hmj), max_eq_left hj0]
    rw [a, b]
  rw [← htot, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x hx => ?_)
  have hnn : 0 ≤ c j (X.S x) - c j (X.Sgt x) :=
    sub_nonneg.2 (max_le_max le_rfl (min_le_min le_rfl (X.Sgt_le_S x)))
  rcases eq_or_lt_of_le hnn with h | h
  · rw [← h, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ hnn
    have hlt : X.Sgt x < τ (j+1) := by
      by_contra hcon
      push Not at hcon
      have a : c j (X.Sgt x) = τ (j+1) := by simp only [hc]; rw [min_eq_left hcon, max_eq_right hmj]
      have b : c j (X.S x) = τ (j+1) := by
        simp only [hc]; rw [min_eq_left (le_trans hcon (X.Sgt_le_S x)), max_eq_right hmj]
      rw [a, b, sub_self] at h
      exact lt_irrefl _ h
    by_contra hcon
    push Not at hcon
    have := X.S_le_Sgt_of_lt hcon
    linarith [(X.quant_spec h1j).2]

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

lemma mean_mem_Icc (X : Lottery) {a b : ℝ} (hX : X.InI a b) : X.mean ∈ Set.Icc a b := by
  constructor
  · calc a = ∑ x ∈ X.supp, X.p x * a := by rw [← Finset.sum_mul, X.total, one_mul]
    _ ≤ X.mean := Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hX x hx).1 (X.p_nonneg hx))
  · calc X.mean ≤ ∑ x ∈ X.supp, X.p x * b :=
        Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hX x hx).2 (X.p_nonneg hx))
    _ = b := by rw [← Finset.sum_mul, X.total, one_mul]


lemma S_lt_one_of_bot_lt (X : Lottery) {w : ℝ} (hw : X.bot < w) : X.S w < 1 := by
  have h1 : X.S w ≤ X.Sgt X.bot := X.S_le_Sgt_of_lt hw
  have h2 := X.S_sub_Sgt X.bot_mem
  rw [X.S_eq_one_of_le (fun x hx => X.bot_le hx)] at h2
  linarith [X.pos _ X.bot_mem]


/-! ## Lotteries as vectors with fixed positive masses, and the block-moving argument -/

/-- Level of the `i`-th point (0-indexed): `Σ_{j ≥ i} p j`. -/
noncomputable def lv {n : ℕ} (p : Fin n → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j.val), p j

lemma lv_antitone {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) : Antitone (lv p) := by
  intro i j hij
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hp k)
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, le_trans hij hk.2⟩

lemma lv_mem {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (i : ℕ) :
    lv p i ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun k _ => hp k), ?_⟩
  rw [← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hp k)

/-- Rank weights. -/
noncomputable def rw_ {n : ℕ} (p : Fin n → ℝ) (H : ℝ → ℝ) (i : Fin n) : ℝ :=
  H (lv p i.val) - H (lv p (i.val + 1))

lemma rw_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) {H : ℝ → ℝ}
    (hw : IsWeighting H) (i : Fin n) : 0 ≤ rw_ p H i :=
  sub_nonneg.2 (hw.1 (lv_mem hp h1 _) (lv_mem hp h1 _) (lv_antitone hp (Nat.le_succ _)))

lemma exists_vecF (X : Lottery) : ∃ (n : ℕ) (x p : Fin n → ℝ), (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
    Monotone x ∧ (∀ i, x i ∈ X.supp) ∧ X.mean = ∑ i, p i * x i ∧
    ∀ u H : ℝ → ℝ, V u H X = ∑ i, rw_ p H i * u (x i) := by
  obtain ⟨n, e, he, himg⟩ := exists_enum X
  have hmem : ∀ i, e i ∈ X.supp := fun i => by
    rw [← himg]; exact Finset.mem_image_of_mem e (Finset.mem_univ i)
  refine ⟨n, e, fun i => X.p (e i), fun i => X.pos _ (hmem i), ?_, he.monotone, hmem,
    (V_eq_credit id id X e he himg).2.1, fun u H => (V_eq_credit u H X e he himg).1⟩
  rw [← X.total, ← himg, Finset.sum_image (fun i _ j _ h => he.injective h)]

/-- The lottery of a weakly increasing vector with positive masses. -/
lemma lot_of {n : ℕ} (x p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hx : Monotone x) :
    ∃ Y : Lottery, (∀ v ∈ Y.supp, ∃ i, x i = v) ∧ (∀ i, x i ∈ Y.supp) ∧
      Y.mean = ∑ i, p i * x i ∧ ∀ u H : ℝ → ℝ, V u H Y = ∑ i, rw_ p H i * u (x i) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at h1
    · exact h
  set x' : ℕ → ℝ := fun i => x ⟨min i (n-1), by omega⟩ with hx'
  set p' : ℕ → ℝ := fun i => if h : i < n then p ⟨i, h⟩ else 0 with hp'
  have ex : ∀ i : Fin n, x' i.val = x i := by
    intro i
    simp only [hx']
    congr 1
    apply Fin.ext
    show min i.val (n-1) = i.val
    omega
  have ep : ∀ i : Fin n, p' i.val = p i := by
    intro i
    simp only [hp', dif_pos i.isLt, Fin.eta]
  have esum : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.range n, g i = ∑ i : Fin n, g i.val :=
    fun g => (Fin.sum_univ_eq_sum_range g n).symm
  have hvec : IsVec n x' p' := by
    refine ⟨fun i j hij _ => hx ?_, fun i hi => ?_, ?_⟩
    · show min i (n-1) ≤ min j (n-1)
      omega
    · simp only [hp', dif_pos hi]; exact (hp _).le
    · rw [esum, ← h1]; exact Finset.sum_congr rfl (fun i _ => ep i)
  have esig : ∀ k, sig p' n k = lv p k := by
    intro k
    unfold sig lv
    have e1 : Finset.Ico k n = (Finset.range n).filter (fun j => k ≤ j) := by
      ext j; simp [and_comm]
    rw [e1, Finset.sum_filter, esum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ep]
  refine ⟨ofVec n x' p' hvec, fun v hv => ?_, fun i => ?_, ?_, fun u H => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := ofVec_supp_mem hvec hv
    exact ⟨⟨i, hi⟩, (ex ⟨i, hi⟩).symm⟩
  · refine Finset.mem_image.2 ⟨i.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 i.isLt, ?_⟩, ex i⟩
    rw [ep]; exact hp i
  · rw [ofVec_mean, esum]
    exact Finset.sum_congr rfl (fun i _ => by rw [ep, ex])
  · rw [ofVec_V, esum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [esig, esig, ex]
    rfl

/-- `u` lies below the average of its values at `v ± t` for small `t`. -/
def MidCvx (u : ℝ → ℝ) (v : ℝ) : Prop := ∃ δ > 0, ∀ t, |t| < δ → 2 * u v ≤ u (v + t) + u (v - t)

/-- `u` lies above the average of its values at `v ± t` for small `t`. -/
def MidCcv (u : ℝ → ℝ) (v : ℝ) : Prop := ∃ δ > 0, ∀ t, |t| < δ → u (v + t) + u (v - t) ≤ 2 * u v

lemma midCvx_of_convexOn {u : ℝ → ℝ} {a b v : ℝ} (hu : ConvexOn ℝ (Set.Icc a b) u)
    (hv : v ∈ Set.Ioo a b) : MidCvx u v := by
  refine ⟨min (v - a) (b - v), lt_min (by linarith [hv.1]) (by linarith [hv.2]), fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 ht
  have a1 := abs_lt.1 h1
  have a2 := abs_lt.1 h2
  have m1 : v + t ∈ Set.Icc a b := ⟨by linarith [a1.1], by linarith [a2.2]⟩
  have m2 : v - t ∈ Set.Icc a b := ⟨by linarith [a1.2], by linarith [a2.1]⟩
  have := hu.2 m1 m2 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show (1/2:ℝ) * (v + t) + 1/2 * (v - t) = v by ring] at this
  linarith

/-- Mass of the block of coordinates equal to `v`. -/
noncomputable def bm {n : ℕ} (p x : Fin n → ℝ) (v : ℝ) : ℝ :=
  ∑ i, if x i = v then p i else 0

lemma bm_pos {n : ℕ} {p x : Fin n → ℝ} (hp : ∀ i, 0 < p i) {v : ℝ} (hv : ∃ i, x i = v) :
    0 < bm p x v := by
  obtain ⟨i, hi⟩ := hv
  refine lt_of_lt_of_le (hp i) ?_
  have : p i = (if x i = v then p i else 0) := by rw [if_pos hi]
  rw [this]
  exact Finset.single_le_sum (f := fun j => if x j = v then p j else 0)
    (fun j _ => by split; exacts [(hp j).le, le_rfl]) (Finset.mem_univ i)

lemma bm_le_one {n : ℕ} {p x : Fin n → ℝ} (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (v : ℝ) :
    bm p x v ≤ 1 := by
  rw [← h1]
  exact Finset.sum_le_sum (fun i _ => by split; exacts [le_rfl, (hp i).le])

lemma sum_move {n : ℕ} (p x : Fin n → ℝ) (v1 v2 t1 t2 : ℝ) (h : v1 ≠ v2) :
    ∑ i, p i * (if x i = v1 then t1 else if x i = v2 then t2 else 0)
      = t1 * bm p x v1 + t2 * bm p x v2 := by
  unfold bm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases a : x i = v1
  · have b : x i ≠ v2 := fun c => h (a.symm.trans c)
    rw [if_pos a, if_pos a, if_neg b]; ring
  · by_cases b : x i = v2
    · rw [if_neg a, if_pos b, if_neg a, if_pos b]; ring
    · rw [if_neg a, if_neg b, if_neg a, if_neg b]; ring

lemma second_diff_nonneg {n : ℕ} (ω x τ : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (u : ℝ → ℝ)
    (h : ∀ i, 2 * u (x i) ≤ u (x i + τ i) + u (x i - τ i)) :
    2 * ∑ i, ω i * u (x i) ≤ ∑ i, ω i * u (x i + τ i) + ∑ i, ω i * u (x i - τ i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have := mul_le_mul_of_nonneg_left (h i) (hω i)
  linarith

/-- Two blocks of equal coordinates at interior values where `u` is locally mid-convex can be
moved in opposite directions: the vector stays in the box, the mean is unchanged and
`Σ ω u` has non-negative second difference. -/
lemma two_blocks {n : ℕ} {a b : ℝ} (p ω x : Fin n → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hω : ∀ i, 0 ≤ ω i) (u : ℝ → ℝ) (hx : x ∈ MonoBox n a b) (v1 v2 : ℝ) (h12 : v1 ≠ v2)
    (m1 : ∃ i, x i = v1) (m2 : ∃ i, x i = v2) (i1 : v1 ∈ Set.Ioo a b) (i2 : v2 ∈ Set.Ioo a b)
    (c1 : MidCvx u v1) (c2 : MidCvx u v2) :
    ∃ d : Fin n → ℝ, x + d ∈ MonoBox n a b ∧ x - d ∈ MonoBox n a b ∧ d ≠ 0 ∧
      ∑ i, p i * (x + d) i = ∑ i, p i * x i ∧ ∑ i, p i * (x - d) i = ∑ i, p i * x i ∧
      2 * ∑ i, ω i * u (x i) ≤ ∑ i, ω i * u ((x + d) i) + ∑ i, ω i * u ((x - d) i) := by
  obtain ⟨δ, hδ, hbox⟩ := blocks_move hx {v1, v2} (fun z hz => by
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact i1
    · rw [Finset.mem_singleton.1 hz]; exact i2)
  obtain ⟨δ1, hδ1, g1⟩ := c1
  obtain ⟨δ2, hδ2, g2⟩ := c2
  set ε := min δ (min δ1 δ2) / 2 with hε
  have hε0 : 0 < ε := by have := lt_min hδ (lt_min hδ1 hδ2); positivity
  have hεδ : ε < δ := by
    have := min_le_left δ (min δ1 δ2)
    have := lt_min hδ (lt_min hδ1 hδ2); linarith [hε]
  have hε1 : ε < δ1 := by
    have := le_trans (min_le_right δ (min δ1 δ2)) (min_le_left _ _)
    have := lt_min hδ (lt_min hδ1 hδ2); linarith [hε]
  have hε2 : ε < δ2 := by
    have := le_trans (min_le_right δ (min δ1 δ2)) (min_le_right _ _)
    have := lt_min hδ (lt_min hδ1 hδ2); linarith [hε]
  have μ1 := bm_pos hp m1
  have μ2 := bm_pos hp m2
  have ν1 := bm_le_one (x := x) hp h1 v1
  have ν2 := bm_le_one (x := x) hp h1 v2
  set t1 := ε * bm p x v2 with ht1
  set t2 := -(ε * bm p x v1) with ht2
  have a1 : |t1| ≤ ε := by
    rw [abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right hε0.le ν2
  have a2 : |t2| ≤ ε := by
    rw [abs_neg, abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right hε0.le ν1
  set τ : ℝ → ℝ := fun y => if y = v1 then t1 else if y = v2 then t2 else 0 with hτ
  have τ0 : ∀ y, y ∉ ({v1, v2} : Finset ℝ) → τ y = 0 := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp only [hτ, if_neg hy.1, if_neg hy.2]
  have τs : ∀ y, |τ y| < δ := by
    intro y
    simp only [hτ]
    split_ifs
    · exact lt_of_le_of_lt a1 hεδ
    · exact lt_of_le_of_lt a2 hεδ
    · simpa using hδ
  have P := hbox τ τ0 τs
  have M := hbox (fun y => -τ y) (fun y hy => by rw [τ0 y hy, neg_zero])
    (fun y => by rw [abs_neg]; exact τs y)
  have hsum : ∑ i, p i * τ (x i) = 0 := by
    have := sum_move p x v1 v2 t1 t2 h12
    simp only [hτ]
    rw [this, ht1, ht2]; ring
  have eP : x + (fun i => τ (x i)) = fun i => x i + τ (x i) := rfl
  have eM : x - (fun i => τ (x i)) = fun i => x i + -τ (x i) := by
    funext i; simp [sub_eq_add_neg]
  refine ⟨fun i => τ (x i), eP ▸ P, eM ▸ M, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := m1
    have := congrFun h i
    simp only [hτ, if_pos hi, Pi.zero_apply] at this
    have : 0 < t1 := by positivity
    linarith
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hsum, add_zero]
  · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsum, sub_zero]
  · simp only [Pi.add_apply, Pi.sub_apply]
    refine second_diff_nonneg ω x (fun i => τ (x i)) hω u (fun i => ?_)
    simp only [hτ]
    split_ifs with e1 e2
    · rw [e1]; exact g1 t1 (lt_of_le_of_lt a1 hε1)
    · rw [e2]; exact g2 t2 (lt_of_le_of_lt a2 hε2)
    · rw [add_zero, sub_zero]; linarith

lemma continuousOn_sum_u {n : ℕ} {a b : ℝ} (ω : Fin n → ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) :
    ContinuousOn (fun y : Fin n → ℝ => ∑ i, ω i * u (y i)) (MonoBox n a b) := by
  refine continuousOn_finset_sum _ (fun i _ => ContinuousOn.mul continuousOn_const ?_)
  exact hu.comp (continuous_apply i).continuousOn (fun y hy => hy.2 i)

/-- Maximum of `Σ ω u(y_i)` at fixed mean: there is a maximiser without two distinct interior
values at which `u` is locally mid-convex. -/
lemma block_max {n : ℕ} {a b : ℝ} (p ω x0 : Fin n → ℝ) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hω : ∀ i, 0 ≤ ω i) (u : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc a b))
    (hx0 : x0 ∈ MonoBox n a b) :
    ∃ x ∈ MonoBox n a b, ∑ i, p i * x i = ∑ i, p i * x0 i ∧
      ∑ i, ω i * u (x0 i) ≤ ∑ i, ω i * u (x i) ∧
      ∀ v1 v2, v1 ≠ v2 → (∃ i, x i = v1) → (∃ i, x i = v2) → v1 ∈ Set.Ioo a b → v2 ∈ Set.Ioo a b →
        MidCvx u v1 → MidCvx u v2 → False := by
  set K : Set (Fin n → ℝ) := MonoBox n a b ∩ {y | ∑ i, p i * y i = ∑ i, p i * x0 i} with hK
  have hKc : IsCompact K :=
    (isCompact_monoBox n a b).inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨x, hx, hmax, hext⟩ := exists_extremal_max K hKc ⟨x0, hx0, rfl⟩ _
    ((continuousOn_sum_u ω hu).mono Set.inter_subset_left)
  refine ⟨x, hx.1, hx.2, hmax x0 ⟨hx0, rfl⟩, fun v1 v2 h12 m1 m2 i1 i2 c1 c2 => ?_⟩
  obtain ⟨d, P, M, hd, eP, eM, hs⟩ :=
    two_blocks p ω x hp h1 hω u hx.1 v1 v2 h12 m1 m2 i1 i2 c1 c2
  exact hd (hext d ⟨P, eP.trans hx.2⟩ ⟨M, eM.trans hx.2⟩ hs)

/-- Convex `u` on `[a,b]`: every lottery in `[a,b]` is dominated by one with the same mean and
values in `{a, z, b}`. -/
lemma three_vec {n : ℕ} {a b : ℝ} (hab : a ≤ b) (p ω x0 : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (h1 : ∑ i, p i = 1) (hω : ∀ i, 0 ≤ ω i) (u : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc a b))
    (hc : ConvexOn ℝ (Set.Icc a b) u) (hx0 : x0 ∈ MonoBox n a b) :
    ∃ x ∈ MonoBox n a b, ∑ i, p i * x i = ∑ i, p i * x0 i ∧
      ∑ i, ω i * u (x0 i) ≤ ∑ i, ω i * u (x i) ∧
      ∃ z ∈ Set.Icc a b, ∀ i, x i = a ∨ x i = z ∨ x i = b := by
  obtain ⟨x, hx, hm, hle, hext⟩ := block_max p ω x0 hp h1 hω u hu hx0
  refine ⟨x, hx, hm, hle, ?_⟩
  have interior : ∀ i, x i ≠ a → x i ≠ b → x i ∈ Set.Ioo a b := fun i ha hb =>
    ⟨lt_of_le_of_ne (hx.2 i).1 (Ne.symm ha), lt_of_le_of_ne (hx.2 i).2 hb⟩
  by_cases h : ∃ i, x i ≠ a ∧ x i ≠ b
  · obtain ⟨i, ha, hb⟩ := h
    refine ⟨x i, hx.2 i, fun j => ?_⟩
    by_cases ja : x j = a
    · exact Or.inl ja
    by_cases jb : x j = b
    · exact Or.inr (Or.inr jb)
    refine Or.inr (Or.inl (by_contra (fun ne => ?_)))
    exact hext (x j) (x i) ne ⟨j, rfl⟩ ⟨i, rfl⟩ (interior j ja jb) (interior i ha hb)
      (midCvx_of_convexOn hc (interior j ja jb)) (midCvx_of_convexOn hc (interior i ha hb))
  · refine ⟨a, ⟨le_rfl, hab⟩, fun j => ?_⟩
    by_cases ja : x j = a
    · exact Or.inl ja
    by_cases jb : x j = b
    · exact Or.inr (Or.inr jb)
    exact absurd ⟨j, ja, jb⟩ h

lemma three_dom {a b : ℝ} (hab : a ≤ b) {u H : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc a b))
    (hc : ConvexOn ℝ (Set.Icc a b) u) (hw : IsWeighting H) (X : Lottery) (hX : X.InI a b) :
    ∃ Y : Lottery, Y.mean = X.mean ∧ gap u H X ≤ gap u H Y ∧
      ∃ z ∈ Set.Icc a b, ∀ v ∈ Y.supp, v = a ∨ v = z ∨ v = b := by
  obtain ⟨n, x0, p, hp, h1, hm, hmem, hmean, hV⟩ := exists_vecF X
  have hx0 : x0 ∈ MonoBox n a b := ⟨hm, fun i => hX _ (hmem i)⟩
  obtain ⟨x, hx, hxm, hle, z, hz, hval⟩ := three_vec hab p (rw_ p H) x0 hp h1
    (rw_nonneg (fun i => (hp i).le) h1 hw) u hu hc hx0
  obtain ⟨Y, hY, _, hYm, hYV⟩ := lot_of x p hp h1 hx.1
  have em : Y.mean = X.mean := by rw [hYm, hxm, hmean]
  refine ⟨Y, em, ?_, z, hz, fun v hv => ?_⟩
  · unfold gap
    rw [em, hV, hYV]
    linarith
  · obtain ⟨i, rfl⟩ := hY v hv
    exact hval i

end LPB1

namespace LPB1

lemma quant_one (X : Lottery) : X.quant 1 = X.bot := by
  have h := X.quant_spec (le_refl (1:ℝ))
  refine le_antisymm (not_lt.1 (fun hlt => ?_)) (X.bot_le h.1)
  exact absurd h.2 (not_le.2 (S_lt_one_of_bot_lt X hlt))

/-- `tt J τ = (0, τ_0, ..., τ_{J-1}, 1, 1, ...)`. -/
noncomputable def tt (J : ℕ) (τ : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j = 0 then 0 else if j ≤ J then τ (j-1) else 1

section
variable {J : ℕ} {τ : ℕ → ℝ}

lemma tt_zero : tt J τ 0 = 0 := by simp [tt]
lemma tt_succ_of_le {k : ℕ} (hk : k < J) : tt J τ (k+1) = τ k := by
  simp only [tt]; rw [if_neg (by omega), if_pos (by omega)]; rfl
lemma tt_last : tt J τ (J+1) = 1 := by simp [tt]

lemma tt_mono (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1) (hm : ∀ i j, i < j → j < J → τ i < τ j) :
    ∀ i j, i ≤ j → j ≤ J + 1 → tt J τ i ≤ tt J τ j := by
  have adj : ∀ j, j ≤ J → tt J τ j ≤ tt J τ (j+1) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [tt_zero]
      rcases Nat.eq_zero_or_pos J with rfl | hJ
      · simp [tt]
      · rw [tt_succ_of_le hJ]; exact (hτ 0 hJ).1.le
    · rcases lt_or_eq_of_le hj with hlt | rfl
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j-1, by omega⟩
        rw [tt_succ_of_le (by omega : k < J), tt_succ_of_le hlt]
        exact (hm k (k+1) (by omega) hlt).le
      · rw [tt_last]
        have e : tt j τ j = τ (j-1) := by
          have := tt_succ_of_le (J := j) (τ := τ) (show j - 1 < j by omega)
          rwa [show j - 1 + 1 = j by omega] at this
        rw [e]; exact (hτ (j-1) (by omega)).2
  intro i j hij
  induction hij with
  | refl => intro _; exact le_rfl
  | @step m _ ih => intro h; exact le_trans (ih (by omega)) (adj m (by omega))

lemma tt_le_one (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1) : ∀ j, tt J τ j ≤ 1 := by
  intro j
  simp only [tt]
  split_ifs with a b
  · exact zero_le_one
  · exact (hτ (j-1) (by omega)).2
  · exact le_rfl

end

/-- **Step reduction (Lemma rduP:wstep (a)-(c))**. -/
theorem step_reduction (u h : ℝ → ℝ) (X : Lottery) (J : ℕ) (hJ : 0 < J) (τ γ : ℕ → ℝ)
    (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1) (hm : ∀ i j, i < j → j < J → τ i < τ j)
    (hh : ∀ s, h s = ∑ j ∈ Finset.range J, if τ j ≤ s then γ j else 0) (hh1 : h 1 = 1) :
    ∃ Y : Lottery, (∀ v ∈ Y.supp, v ∈ X.supp) ∧ Y.supp.card ≤ J + 1 ∧
      (τ (J-1) = 1 → Y.supp.card ≤ J) ∧ Y.mean ≤ X.mean ∧ V u h Y = V u h X := by
  set t := tt J τ with ht
  have tz : t 0 = 0 := tt_zero
  have tl : t (J+1) = 1 := tt_last
  have ts : ∀ k < J, t (k+1) = τ k := fun k hk => tt_succ_of_le hk
  have tJ : t J = τ (J-1) := by
    obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 := ⟨J-1, by omega⟩
    rw [ts k (by omega)]; rfl
  have tmono := tt_mono hτ hm
  have t1 := tt_le_one (J := J) hτ
  have hq : ∀ j, X.quant (t j) ∈ X.supp := fun j => (X.quant_spec (t1 j)).1
  -- the vector
  set x : ℕ → ℝ := fun i => X.quant (t (J + 1 - i)) with hx
  set p : ℕ → ℝ := fun i => t (J + 1 - i) - t (J - i) with hp
  set g : ℕ → ℝ := fun k => t (k+1) - t k with hg
  have hpg : ∀ i, i ≤ J → p i = g (J - i) := by
    intro i hi
    simp only [hp, hg]; rw [show J - i + 1 = J + 1 - i by omega]
  have refl : ∀ (F : ℕ → ℝ), ∑ i ∈ Finset.range (J+1), (if i ≤ J then F (J - i) else 0)
      = ∑ k ∈ Finset.range (J+1), F k := by
    intro F
    rw [← Finset.sum_range_reflect F (J+1)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [if_pos (by simpa [Nat.lt_succ_iff] using hi)]
    congr 1
  have refl' : ∀ (F : ℕ → ℝ), ∑ i ∈ Finset.range (J+1), F (J - i) = ∑ k ∈ Finset.range (J+1), F k := by
    intro F
    have := refl F
    rw [← this]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [if_pos (by simpa [Nat.lt_succ_iff] using hi)]
  have hpnn : ∀ i < J + 1, 0 ≤ p i := by
    intro i hi
    rw [hpg i (by omega)]
    simp only [hg]
    have := tmono (J - i) (J - i + 1) (by omega) (by omega)
    linarith
  have htot : ∑ i ∈ Finset.range (J+1), p i = 1 := by
    have : ∑ i ∈ Finset.range (J+1), p i = ∑ i ∈ Finset.range (J+1), g (J - i) :=
      Finset.sum_congr rfl (fun i hi => hpg i (by simpa [Nat.lt_succ_iff] using hi))
    rw [this, refl', Finset.sum_range_sub (fun k => t k), tl, tz]; ring
  have hvec : IsVec (J+1) x p := by
    refine ⟨fun i j hij hj => ?_, hpnn, htot⟩
    exact X.quant_antitone (tmono (J+1-j) (J+1-i) (by omega) (by omega)) (t1 _)
  refine ⟨ofVec (J+1) x p hvec, fun v hv => ?_, ?_, fun h1 => ?_, ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := ofVec_supp_mem hvec hv
    exact hq _
  · exact le_trans (ofVec_card hvec) (le_trans Finset.card_image_le (by simp))
  · have hp0 : p 0 = 0 := by
      simp only [hp, Nat.sub_zero, tl, tJ]
      rw [h1]; ring
    have : (ofVec (J+1) x p hvec).supp.card ≤ ((Finset.range (J+1)).filter (fun i => 0 < p i)).card :=
      le_trans (Finset.card_image_le) le_rfl
    refine le_trans this ?_
    have sub : (Finset.range (J+1)).filter (fun i => 0 < p i) ⊆ Finset.Ico 1 (J+1) := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_Ico]
      refine ⟨?_, hi.1⟩
      by_contra hc
      have : i = 0 := by omega
      rw [this, hp0] at hi
      exact lt_irrefl _ hi.2
    exact le_trans (Finset.card_le_card sub) (by simp)
  · rw [ofVec_mean]
    have := mean_quant X (J+1) t tz tl (fun j hj => tmono j (j+1) (by omega) (by omega))
      (fun j _ => t1 j)
    refine le_trans (le_of_eq ?_) this
    have e : ∀ i ∈ Finset.range (J+1), p i * x i = (g (J - i)) * X.quant (t (J - i + 1)) := by
      intro i hi
      have hi' : i ≤ J := by simpa [Nat.lt_succ_iff] using hi
      rw [hpg i hi']
      simp only [hx]; rw [show J + 1 - i = J - i + 1 by omega]
    rw [Finset.sum_congr rfl e]
    exact refl' (fun k => g k * X.quant (t (k+1)))
  · -- V
    have hV1 := ofVec_V hvec u h
    have hsig0 : sig p (J+1) (J+1) = 0 := by simp [sig]
    have hsigS : ∀ i, i ≤ J → sig p (J+1) i = p i + sig p (J+1) (i+1) := by
      intro i hi
      unfold sig
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < J + 1)]
    have hsig : ∀ d, d ≤ J + 1 → sig p (J+1) (J + 1 - d) = t d := by
      intro d
      induction d with
      | zero => intro _; simpa [tz] using hsig0
      | succ d ih =>
        intro hd
        have e1 : J + 1 - (d+1) + 1 = J + 1 - d := by omega
        rw [hsigS (J + 1 - (d+1)) (by omega), e1, ih (by omega)]
        simp only [hp, show J + 1 - (J + 1 - (d+1)) = d + 1 by omega,
          show J - (J + 1 - (d+1)) = d by omega]
        ring
    -- partial sums
    have hpart : ∀ k, k ≤ J → h (t k) = ∑ j ∈ Finset.range k, γ j := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [hh, tz]
        simp only [Finset.range_zero, Finset.sum_empty]
        exact Finset.sum_eq_zero (fun j hj => by
          rw [if_neg (not_le.2 (hτ j (Finset.mem_range.1 hj)).1)])
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
        rw [ts k' (by omega), hh]
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hj, hle⟩
          refine Nat.lt_succ_of_le (not_lt.1 (fun hlt => ?_))
          exact absurd (hm k' j hlt hj) (not_lt.2 hle)
        · intro hj
          refine ⟨by omega, ?_⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl | rfl
          · exact (hm j k' hl (by omega)).le
          · exact le_rfl
    have hsum1 : h (t J) = 1 := by rw [hpart J le_rfl, ← hh1, hh]; exact Finset.sum_congr rfl (fun j hj => by
      rw [if_pos (hτ j (Finset.mem_range.1 hj)).2])
    set F : ℕ → ℝ := fun k => (h (t (k+1)) - h (t k)) * u (X.quant (t (k+1))) with hF
    have eV : V u h (ofVec (J+1) x p hvec) = ∑ k ∈ Finset.range (J+1), F k := by
      rw [hV1, ← refl' F]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i ≤ J := by simpa [Nat.lt_succ_iff] using hi
      have a1 := hsig (J - i + 1) (by omega)
      have a2 := hsig (J - i) (by omega)
      rw [show J + 1 - (J - i + 1) = i by omega] at a1
      rw [show J + 1 - (J - i) = i + 1 by omega] at a2
      rw [a1, a2]
      simp only [hF, hx]
      rw [show J + 1 - i = J - i + 1 by omega]
    have hF0 : F J = 0 := by simp only [hF, tl, hsum1, hh1]; ring
    rw [eV, Finset.sum_range_succ, hF0, add_zero, V_step u h X J τ γ hτ hh]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.1 hk
    simp only [hF]
    rw [hpart (k+1) hk', hpart k hk'.le, ts k hk', Finset.sum_range_succ]
    ring


/-- **rdu:wjumps**: a right-continuous step weighting with `J` jump points `τ 0 < ... < τ (J-1)`. -/
theorem wjumps (a b : ℝ) (u h : ℝ → ℝ) (hu : IsUtility a b u) (J : ℕ) (hJ : 0 < J) (τ γ : ℕ → ℝ)
    (hτ : ∀ j < J, 0 < τ j ∧ τ j ≤ 1) (hm : ∀ i j, i < j → j < J → τ i < τ j)
    (hh : ∀ s, h s = ∑ j ∈ Finset.range J, if τ j ≤ s then γ j else 0) (hh1 : h 1 = 1) :
    (WRA a b u h ↔ kWRA (J+1) a b u h) ∧ (τ (J-1) = 1 → (WRA a b u h ↔ kWRA J a b u h)) ∧
    ∀ k, kWRA k a b u h → ¬ WRA a b u h → k ≤ ((Finset.range J).filter (fun j => τ j < 1)).card := by
  have dom : ∀ X : Lottery, X.InI a b → ∃ Y : Lottery, Y.InI a b ∧ Y.supp.card ≤ J + 1 ∧
      (τ (J-1) = 1 → Y.supp.card ≤ J) ∧ gap u h X ≤ gap u h Y := by
    intro X hX
    obtain ⟨Y, hY, c1, c2, hmean, hV⟩ := step_reduction u h X J hJ τ γ hτ hm hh hh1
    have hYI : Y.InI a b := fun v hv => hX v (hY v hv)
    refine ⟨Y, hYI, c1, c2, ?_⟩
    unfold gap
    rw [hV]
    have := hu.2.monotoneOn (mean_mem_Icc Y hYI) (mean_mem_Icc X hX) hmean
    linarith
  have mono' : ∀ {k k' : ℕ}, k' ≤ k → kWRA k a b u h → kWRA k' a b u h :=
    fun hkk hk X hX hc => hk X hX (le_trans hc hkk)
  have A : WRA a b u h ↔ kWRA (J+1) a b u h := by
    refine ⟨fun H X hX _ => H X hX, fun H X hX => ?_⟩
    obtain ⟨Y, hY, c1, _, hg⟩ := dom X hX
    exact le_trans hg (H Y hY c1)
  have B : τ (J-1) = 1 → (WRA a b u h ↔ kWRA J a b u h) := by
    intro e
    refine ⟨fun H X hX _ => H X hX, fun H X hX => ?_⟩
    obtain ⟨Y, hY, _, c2, hg⟩ := dom X hX
    exact le_trans hg (H Y hY (c2 e))
  refine ⟨A, B, fun k hk hn => ?_⟩
  by_cases e : τ (J-1) = 1
  · have hkJ : k < J := by
      by_contra hc
      exact hn ((B e).2 (mono' (not_lt.1 hc) hk))
    have : Finset.range (J-1) ⊆ (Finset.range J).filter (fun j => τ j < 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [← e]; exact hm j (J-1) hj (by omega)⟩
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    omega
  · have hkJ : k < J + 1 := by
      by_contra hc
      exact hn (A.2 (mono' (not_lt.1 hc) hk))
    have : (Finset.range J).filter (fun j => τ j < 1) = Finset.range J := by
      apply Finset.filter_true_of_mem
      intro j hj
      have hj' := Finset.mem_range.1 hj
      rcases lt_or_eq_of_le (hτ j hj').2 with l | l
      · exact l
      · rcases lt_or_eq_of_le (show j ≤ J - 1 by omega) with l' | l'
        · exact absurd (l ▸ hm j (J-1) l' (by omega)) (not_lt.2 (hτ (J-1) (by omega)).2)
        · exact absurd (l' ▸ l) e
    rw [this, Finset.card_range]
    omega

end LPB1

#print axioms LPB1.wjumps
#print axioms LPB1.step_reduction
