/-
CREDIT result: Part B, Theorem 2.7 (pB:A), partB.tex l.63-67.
Statement in words: let a = d_0 < ... < d_{r+1} = b with u convex or concave on each [d_l, d_{l+1}], and O the
  union of the open regions on which u is convex.  For any weighting h and lottery X there is Y with
  E Y = E X, gap_h(Y) ≥ gap_h(X), no more values than X, and at most one value in O.  Consequently (u,h) is
  WRA iff gap_h ≤ 0 on the lotteries with at most one value in O whose mean, if they have such a value, is
  not interior to a concave region.
Lean statement: `LPB1.thmA_a` (first sentence; also: Y in I, values of Y outside O are values of X or
  breakpoints, as in note (a)), `LPB1.thmA_b` (note part (b), used for the consequence),
  `LPB1.thmA_WRA_iff` (the "consequently").  Core lemmas for an arbitrary family of convex regions:
  `LPB1.coreA`, `LPB1.coreB`, `LPB1.pair_move`.  FULL.
  Breakpoints: `d : Fin (r+2) → ℝ`, `StrictMono d`, `d 0 = a`, `d (Fin.last _) = b`; region l is
  [d l.castSucc, d l.succ]; shape hypothesis `∀ l, ConvexOn ∨ ConcaveOn` (stated as in CREDIT; it is not
  needed by the proof); `Oconv d u` = ⋃ over l with `ConvexOn ℝ [d_l,d_{l+1}] u` of (d_l, d_{l+1})
  (exactly CREDIT's O).  "Concave region" = a region on which `ConcaveOn` holds (an affine region is both).
  u is an arbitrary function (CREDIT: utility); h needs only `IsWeighting` (rank weights ≥ 0).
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
Proof route: note H8-note.tex Theorem thm:A, l.349-377.  Part (a): the note uses a vertex argument on the
  polytope of positions with fixed masses; the Lean proof replaces it by an equivalent elementary iteration:
  two values z1 < z2 in O are moved along z1 + p2 t, z2 - p1 t (mean fixed); the gap change
  t ↦ π1 u(z1+p2 t) + π2 u(z2-p1 t) is convex, so one end of the feasible t-interval is at least as good; at
  either end a value hits a region end point or merges with a neighbour, so the number of values in O drops
  (strong induction).  Part (b): as in the note (convexity of Π u(t) - u(M0 + μ(t-z)) on the interval where
  the mean stays in the concave region).  The "consequently" as in the note, l.376.
Not covered: nothing.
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

#print axioms LPB1.V_eq_credit
#print axioms LPB1.V_ofCredit
#print axioms LPB1.coreA
#print axioms LPB1.coreB
#print axioms LPB1.thmA_a
#print axioms LPB1.thmA_b
#print axioms LPB1.thmA_WRA_iff
