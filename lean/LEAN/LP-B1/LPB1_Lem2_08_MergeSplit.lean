/-
CREDIT result: Part B, Lemma 2.8 (pB:merge), parts (i) and (ii), partB.tex l.69-73.
Statement in words: (i) if u is concave on [x_i,x_j] and h(S_l) is weakly below the chord of h on
  [S_{j+1}, S_i] for l = i+1..j, replacing x_i..x_j by their conditional mean keeps E X and does not lower
  the gap.  (ii) if a < x_i < b, u'(x_i) > 0 exists and h is strictly above its chord on [S_{i+1}, S_i] at
  some point, splitting x_i into two values gives a lottery with the same mean and strictly larger gap.
Lean statement: `LPB1.merge_lemma` (part (i)), `LPB1.split_lemma` (part (ii)).  FULL.
  (i): hypotheses `IsUtility a b u`, `IsWeighting h`, X in I, xi < xj values of X, `ConcaveOn ℝ [xi,xj] u`,
  chord condition for every value x with xi < x ≤ xj (these are exactly the levels S_{i+1..j}).  Conclusion:
  the merged lottery `X.merge xi xj` (= law of X with values in [xi,xj] sent to their conditional mean
  `X.blockMean xi xj`) has the same mean, gap ≥, lies in I, its values are ȳ and the values of X outside
  [xi,xj], with xi < ȳ < xj (so it has n-(j-i) values).
  (ii): hypotheses X in I, value x with a < x < b, `HasDerivAt u d x`, d > 0, a level s' with
  P(X>x) < s' < P(X≥x) at which h is strictly above the chord through (P(X>x), h(P(X>x))),
  (P(X≥x), h(P(X≥x))).  Conclusion: ∃ Y in I, E Y = E X, #values(Y) = #values(X)+1, gap(Y) > gap(X).
  For (ii) no monotonicity of u or h is needed (CREDIT assumes u utility, h weighting).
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
  * chord of h on [q,s] at t: h q + (h s - h q)/(s - q) (t - q), written out in the hypotheses.
Proof route: (i) note H8-note.tex Lemma lem:merge, l.381-392: Jensen for the concave u with the rank
  weights, then ŷ ≤ ȳ by summation by parts (in Lean: the layer form applied to G = h - chord, truncated to
  (S_{j+1}, S_i)).  (ii) note Lemma lem:split, l.394-407: the explicit split x_i - ϑδ, x_i + (1-ϑ)δ with
  ϑ = (s' - S_{i+1})/p_i, and the first-order expansion of u at x_i (Lean: little-o form of HasDerivAt,
  δ chosen below the neighbour gaps and the little-o radius).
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

#print axioms LPB1.V_eq_credit
#print axioms LPB1.V_ofCredit
#print axioms LPB1.merge_lemma
#print axioms LPB1.split_lemma
