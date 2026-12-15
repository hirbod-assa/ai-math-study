/-
rdu wave 2.  CLAIM rdu:wcts (Proposition, continuous strictly increasing weightings), CONDITIONAL on part (i).
Let u be the PL utility through (0,0),(1,1),(7,13),(8,17) on [0,8] (u of rdu:wcex2(a)) and h_1, h_2 the continuous PL
weightings through the listed nodes.  Claims: both strictly increasing; (i) h_1, h_2 in W_u; (ii) max(h_1,h_2) is continuous,
strictly increasing and <= phi_u but not WRA (gap 212386/14917875 on the lottery 0, 8/3, 8 with probabilities 2/25, 11/175,
6/7); (iii) h_1 is not <= psi_u (psi_u = largest convex function <= phi_u).
Main theorems: `LPB1.H1_props`, `H2_props`, `Hm_props` (weighting, continuous, strictly increasing), `gap_Hm`, `wcts_not_WRA`, `wcts_iii`
(unconditional), `wcts_ii_le`, `wcts_iii_cond` (under the hypotheses `hW1 : H1 ∈ Wu (Icc 0 8) u2`, `hW2 : H2 ∈ Wu ..`).
Lean content: h_1, h_2 are defined as `plh` (continuous PL, node data in the statement of the definitions
`H1`, `H2`); proved unconditionally: both are continuous strictly increasing weightings on [0,1]; the exact gap of max(h_1,h_2) on
the lottery X2 equals 212386/14917875 > 0 (so max(h_1,h_2) is not WRA); every convex minorant psi of phi_u on [0,1] has
psi(6/7) <= 27981/37555 < h_1(6/7) = 654/875, hence h_1 is not <= psi_u (phi_u(21/25) = 21/29 and phi_u(22/25) = 143/185 are
computed from rdu:wcompact(c) with the knots {1/8,7/8}).  Under the HYPOTHESES (i) `H1 ∈ Wu` and `H2 ∈ Wu` (the exact
computation of the document, NOT formalised here) also: max(h_1,h_2) <= phi_u, and h_1 in W_u with h_1 not <= psi_u.
Definitions: `plh x0..x4 y0..y4` is the sum of the clamped segments with slopes (y_{i+1}-y_i)/(x_{i+1}-x_i); `Wu I u`,
`phi I u`, `WRAon` as in rduwlattice.lean/rduwcex.lean; `psi_u` is not defined (any convex ψ ≤ φ on [0,1] is covered).
Differences from the document: (i) is a hypothesis, not proved.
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

lemma gap_point (u H : ℝ → ℝ) (h0 : H 0 = 0) (h1 : H 1 = 1) (X : Lottery) (z : ℝ)
    (hz : ∀ v ∈ X.supp, v = z) : gap u H X = 0 := by
  have hs : X.supp = {z} := by
    apply Finset.Subset.antisymm
    · intro v hv; rw [Finset.mem_singleton]; exact hz v hv
    · intro v hv
      rw [Finset.mem_singleton] at hv
      obtain ⟨w, hw⟩ := X.supp_nonempty
      rw [hv, ← hz w hw]; exact hw
  have hpz : X.p z = 1 := by have := X.total; rwa [hs, Finset.sum_singleton] at this
  have e1 : X.S z = 1 := X.S_eq_one_of_le (fun t ht => by rw [hz t ht])
  have e2 : X.Sgt z = 0 := X.Sgt_eq_zero_of_ge (fun t ht => by rw [hz t ht])
  unfold gap V Lottery.mean
  rw [hs, Finset.sum_singleton, Finset.sum_singleton, e1, e2, h0, h1, hpz]
  simp

lemma card_le_of_values3 {X : Lottery} {a z b : ℝ} (h : ∀ v ∈ X.supp, v = a ∨ v = z ∨ v = b) :
    X.supp.card ≤ 3 := by
  have : X.supp ⊆ {a, z, b} := fun v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact h v hv
  exact le_trans (Finset.card_le_card this) Finset.card_le_three

/-- **rdu:wthree (a)**: for convex `u`, WRA iff 3-WRA. -/
theorem wthree_a (I : Set ℝ) (hI : I.OrdConnected) (u H : ℝ → ℝ) (hu : ContinuousOn u I)
    (hc : ConvexOn ℝ I u) (hw : IsWeighting H) : WRAon I u H ↔ kWRAon 3 I u H := by
  refine ⟨fun h => h.kWRAon 3, fun h X hX => ?_⟩
  have hsub : Set.Icc X.bot X.top ⊆ I := hI.out (hX _ X.bot_mem) (hX _ X.top_mem)
  obtain ⟨Y, _, hg, z, hz, hv⟩ := three_dom (X.bot_le X.top_mem) (hu.mono hsub)
    (hc.subset hsub (convex_Icc _ _)) hw X (fun v hv => ⟨X.bot_le hv, X.le_top hv⟩)
  refine le_trans hg (h Y (fun v hvY => hsub ?_) (card_le_of_values3 hv))
  rcases hv v hvY with rfl | rfl | rfl
  · exact ⟨le_rfl, X.bot_le X.top_mem⟩
  · exact hz
  · exact ⟨X.bot_le X.top_mem, le_rfl⟩

/-- **rdu:wthree (a)**, compact interval: it suffices to check values in `{a, z, b}`. -/
theorem wthree_a_compact (a b : ℝ) (hab : a ≤ b) (u H : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc a b))
    (hc : ConvexOn ℝ (Set.Icc a b) u) (hw : IsWeighting H) :
    WRA a b u H ↔ ∀ z ∈ Set.Icc a b, ∀ X : Lottery,
      (∀ v ∈ X.supp, v = a ∨ v = z ∨ v = b) → gap u H X ≤ 0 := by
  constructor
  · intro h z hz X hv
    refine h X (fun v hvX => ?_)
    rcases hv v hvX with rfl | rfl | rfl
    · exact ⟨le_rfl, hab⟩
    · exact hz
    · exact ⟨hab, le_rfl⟩
  · intro h X hX
    obtain ⟨Y, _, hg, z, hz, hv⟩ := three_dom hab hu hc hw X hX
    exact le_trans hg (h z hz Y hv)

/-- On `[a,∞)` every lottery is dominated (same mean, larger gap) by one with at most two values,
containing `a`, or by one of gap `0`. -/
lemma ici_dom (a : ℝ) (u H : ℝ → ℝ) (hu : ContinuousOn u (Set.Ici a))
    (hc : ConvexOn ℝ (Set.Ici a) u) (hw : IsWeighting H) (X : Lottery)
    (hX : ∀ v ∈ X.supp, v ∈ Set.Ici a) :
    ∃ Y : Lottery, Y.mean = X.mean ∧ gap u H X ≤ gap u H Y ∧ (∀ v ∈ Y.supp, v ∈ Set.Ici a) ∧
      Y.supp.card ≤ 2 ∧ (a ∈ Y.supp ∨ gap u H Y = 0) := by
  obtain ⟨n, x0, p, hp, h1, hm, hmem, hmean, hV⟩ := exists_vecF X
  have hx0a : ∀ i, a ≤ x0 i := fun i => hX _ (hmem i)
  have hma : a ≤ X.mean := by
    rw [hmean]
    calc a = ∑ i, p i * a := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ ∑ i, p i * x0 i :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx0a i) (hp i).le)
  set B := ∑ i, (X.mean - a) / p i with hB
  have hB0 : ∀ i, 0 ≤ (X.mean - a) / p i := fun i => div_nonneg (sub_nonneg.2 hma) (hp i).le
  set b := max X.top (a + B) + 1 with hb
  have hab : a ≤ b := by
    have := le_max_right X.top (a + B)
    have : 0 ≤ B := Finset.sum_nonneg (fun i _ => hB0 i)
    linarith
  have hsub : Set.Icc a b ⊆ Set.Ici a := fun t ht => ht.1
  have hx0 : x0 ∈ MonoBox n a b := ⟨hm, fun i => ⟨hx0a i, by
    have := X.le_top (hmem i)
    have := le_max_left X.top (a + B)
    linarith⟩⟩
  obtain ⟨x, hx, hxm, hle, z, hz, hval⟩ := three_vec hab p (rw_ p H) x0 hp h1
    (rw_nonneg (fun i => (hp i).le) h1 hw) u (hu.mono hsub)
    (hc.subset hsub (convex_Icc _ _)) hx0
  have hlt : ∀ i, x i < b := by
    intro i
    have key : p i * (x i - a) ≤ X.mean - a := by
      have e : ∑ j, p j * (x j - a) = X.mean - a := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hxm, ← hmean, ← Finset.sum_mul, h1, one_mul]
      rw [← e]
      exact Finset.single_le_sum (f := fun j => p j * (x j - a))
        (fun j _ => mul_nonneg (hp j).le (sub_nonneg.2 (hx.2 j).1)) (Finset.mem_univ i)
    have h2 : x i - a ≤ (X.mean - a) / p i := by
      rw [le_div_iff₀ (hp i)]; linarith
    have h3 : (X.mean - a) / p i ≤ B :=
      Finset.single_le_sum (f := fun j => (X.mean - a) / p j) (fun j _ => hB0 j) (Finset.mem_univ i)
    have := le_max_right X.top (a + B)
    linarith
  obtain ⟨Y, hY, _, hYm, hYV⟩ := lot_of x p hp h1 hx.1
  have em : Y.mean = X.mean := by rw [hYm, hxm, hmean]
  have hg : gap u H X ≤ gap u H Y := by
    unfold gap; rw [em, hV, hYV]; linarith
  have hv : ∀ v ∈ Y.supp, v = a ∨ v = z := by
    intro v hv
    obtain ⟨i, rfl⟩ := hY v hv
    rcases hval i with c | c | c
    · exact Or.inl c
    · exact Or.inr c
    · exact absurd c (hlt i).ne
  have hYa : ∀ v ∈ Y.supp, v ∈ Set.Ici a := by
    intro v hvY
    obtain ⟨i, rfl⟩ := hY v hvY
    exact (hx.2 i).1
  refine ⟨Y, em, hg, hYa, ?_, ?_⟩
  · have : Y.supp ⊆ {a, z} := fun v hv' => by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hv v hv'
    exact le_trans (Finset.card_le_card this) Finset.card_le_two
  · by_cases ha : a ∈ Y.supp
    · exact Or.inl ha
    · refine Or.inr (gap_point u H hw.2.1 hw.2.2.1 Y z (fun v hv' => ?_))
      rcases hv v hv' with c | c
      · exact absurd (c ▸ hv') ha
      · exact c

/-- **rdu:wthree (b)**: on `[a, ∞)` it suffices to check lotteries with at most two values whose
lower value is `a`. -/
theorem wthree_b (a : ℝ) (u H : ℝ → ℝ) (hu : ContinuousOn u (Set.Ici a))
    (hc : ConvexOn ℝ (Set.Ici a) u) (hw : IsWeighting H) :
    WRAon (Set.Ici a) u H ↔ ∀ X : Lottery, (∀ v ∈ X.supp, v ∈ Set.Ici a) → X.supp.card ≤ 2 →
      a ∈ X.supp → gap u H X ≤ 0 := by
  refine ⟨fun h X hX _ _ => h X hX, fun h X hX => ?_⟩
  obtain ⟨Y, hm, hg, hYa, hcard, hor⟩ := ici_dom a u H hu hc hw X hX
  refine le_trans hg ?_
  rcases hor with ha | h0
  · exact h Y hYa hcard ha
  · exact le_of_eq h0

end LPB1

namespace LPB1

/-! ## Single steps -/

/-- `k_{t,c}(s) = c 1[t ≤ s < 1] + 1[s = 1]`. -/
noncomputable def stepk (t c : ℝ) : ℝ → ℝ := fun s => if s < t then 0 else if s < 1 then c else 1

lemma stepk_isWeighting {t c : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsWeighting (stepk t c) := by
  have hm : Monotone (stepk t c) := by
    intro a b hab
    unfold stepk
    split_ifs <;> linarith
  refine ⟨hm.monotoneOn _, ?_, ?_, fun s _ => ?_⟩
  · unfold stepk; rw [if_pos ht0]
  · unfold stepk; rw [if_neg (by linarith), if_neg (lt_irrefl _)]
  · unfold stepk
    constructor <;> split_ifs <;> linarith

/-- Single steps below `φ_u` are weakly risk averse. -/
lemma wstepk {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} (hu : StrictMonoOn u I) {t c : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hc0 : 0 ≤ c) (hc : c ≤ phi I u t) : WRAon I u (stepk t c) := by
  intro X hX
  set τ : ℕ → ℝ := fun j => if j = 0 then t else 1 with hτ
  set γ : ℕ → ℝ := fun j => if j = 0 then c else 1 - c with hγ
  have hV : V u (stepk t c) X = c * u (X.quant t) + (1 - c) * u (X.quant 1) := by
    have hVc : V u (fun s => ∑ j ∈ Finset.range 2, if τ j ≤ s then γ j else 0) X
        = ∑ j ∈ Finset.range 2, γ j * u (X.quant (τ j)) := by
      refine V_step u _ X 2 τ γ (fun j hj => ?_) (fun s => rfl)
      simp only [hτ]
      split_ifs
      · exact ⟨ht0, ht1.le⟩
      · exact ⟨one_pos, le_rfl⟩
    have heq : ∀ s ∈ Set.Icc (0:ℝ) 1,
        stepk t c s = ∑ j ∈ Finset.range 2, if τ j ≤ s then γ j else 0 := by
      intro s hs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hτ, hγ, if_true,
        one_ne_zero, if_false]
      unfold stepk
      by_cases a : s < t
      · rw [if_pos a, if_neg (not_le.2 a), if_neg (by linarith), add_zero]
      by_cases b : s < 1
      · rw [if_neg a, if_pos b, if_pos (not_lt.1 a), if_neg (not_le.2 b), add_zero]
      · rw [if_neg a, if_neg b, if_pos (not_lt.1 a), if_pos (not_lt.1 b)]; ring
    have : V u (stepk t c) X
        = V u (fun s => ∑ j ∈ Finset.range 2, if τ j ≤ s then γ j else 0) X := by
      unfold V
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [heq _ (X.S_mem x), heq _ (X.Sgt_mem x)]
    rw [this, hVc]
    simp [Finset.sum_range_succ, hτ, hγ]
  have hq1 : X.quant 1 = X.bot := by
    have h := X.quant_spec (le_refl (1:ℝ))
    refine le_antisymm (not_lt.1 (fun hlt => ?_)) (X.bot_le h.1)
    exact absurd h.2 (not_le.2 (S_lt_one_of_bot_lt X hlt))
  set w := X.quant t with hw
  have hwm := X.quant_spec ht1.le
  rw [← hw] at hwm
  have hbw : X.bot ≤ w := X.bot_le hwm.1
  have hbot : X.bot ∈ I := hX _ X.bot_mem
  have hwI : w ∈ I := hX _ hwm.1
  have hmean : X.bot + X.S w * (w - X.bot) ≤ X.mean := by
    have h1 : ∑ x ∈ X.supp, X.p x * (if w ≤ x then w - X.bot else 0)
        ≤ ∑ x ∈ X.supp, X.p x * (x - X.bot) := by
      refine Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left ?_ (X.p_nonneg hx))
      split_ifs with h
      · linarith
      · exact sub_nonneg.2 (X.bot_le hx)
    have h2 : ∑ x ∈ X.supp, X.p x * (if w ≤ x then w - X.bot else 0) = X.S w * (w - X.bot) := by
      unfold Lottery.S
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      split_ifs <;> ring
    have h3 : ∑ x ∈ X.supp, X.p x * (x - X.bot) = X.mean - X.bot := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, X.total, one_mul]
      rfl
    linarith
  have hmeanI : X.mean ∈ I := by
    refine hI.1.out hbot (hX _ X.top_mem) ⟨?_, ?_⟩
    · calc X.bot = ∑ x ∈ X.supp, X.p x * X.bot := by rw [← Finset.sum_mul, X.total, one_mul]
      _ ≤ X.mean := Finset.sum_le_sum (fun x hx =>
          mul_le_mul_of_nonneg_left (X.bot_le hx) (X.p_nonneg hx))
    · calc X.mean ≤ ∑ x ∈ X.supp, X.p x * X.top := Finset.sum_le_sum (fun x hx =>
            mul_le_mul_of_nonneg_left (X.le_top hx) (X.p_nonneg hx))
      _ = X.top := by rw [← Finset.sum_mul, X.total, one_mul]
  unfold gap
  rw [hV, hq1]
  rcases eq_or_lt_of_le hbw with e | hlt
  · rw [← e]
    have hbm : X.bot ≤ X.mean := by
      have : 0 ≤ X.S w * (w - X.bot) := by rw [← e, sub_self, mul_zero]
      linarith
    have := hu.monotoneOn hbot hmeanI hbm
    nlinarith
  · have hS1 : X.S w < 1 := S_lt_one_of_bot_lt X hlt
    have hSt : t ≤ X.S w := hwm.2
    have hW := phi_isWeighting hI hu
    have h1 : c ≤ phi I u (X.S w) :=
      le_trans hc (hW.1 ⟨ht0.le, ht1.le⟩ (X.S_mem w) hSt)
    have h2 := le_trans h1 (phi_le_Rr hI.1 hu hbot hwI hlt (lt_of_lt_of_le ht0 hSt) hS1)
    unfold Rr at h2
    rw [le_div_iff₀ (sub_pos.2 (hu hbot hwI hlt))] at h2
    have hm' : X.bot + X.S w * (w - X.bot) ∈ I :=
      mid_mem hI.1 hbot hwI hbw (X.S_nonneg w) hS1.le
    have := hu.monotoneOn hm' hmeanI hmean
    nlinarith

/-! ## Convex utilities on a compact interval -/

/-- The normalised utility `ū(τ) = (u(a+(b-a)τ) - u a)/(u b - u a)`. -/
noncomputable def nu (u : ℝ → ℝ) (a b τ : ℝ) : ℝ := (u (a + (b - a) * τ) - u a) / (u b - u a)

section
variable {u : ℝ → ℝ} {a b : ℝ}

lemma nu_arg_mem (hab : a < b) {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
    a + (b - a) * τ ∈ Set.Icc a b :=
  ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩

lemma nu_zero : nu u a b 0 = 0 := by simp [nu]

lemma nu_one (hab : a < b) (hu : StrictMonoOn u (Set.Icc a b)) : nu u a b 1 = 1 := by
  have := hu ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  unfold nu
  rw [mul_one, add_sub_cancel, div_self (by linarith)]

lemma nu_strictMono (hab : a < b) (hu : StrictMonoOn u (Set.Icc a b)) :
    StrictMonoOn (nu u a b) (Set.Icc 0 1) := by
  intro s hs t ht hst
  have hd := hu ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have := hu (nu_arg_mem hab hs) (nu_arg_mem hab ht) (by nlinarith)
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

lemma nu_nonneg (hab : a < b) (hu : StrictMonoOn u (Set.Icc a b)) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : 0 ≤ nu u a b τ := by
  have := (nu_strictMono hab hu).monotoneOn ⟨le_rfl, zero_le_one⟩ hτ hτ.1
  rwa [nu_zero] at this

lemma nu_le_one (hab : a < b) (hu : StrictMonoOn u (Set.Icc a b)) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : nu u a b τ ≤ 1 := by
  have := (nu_strictMono hab hu).monotoneOn hτ ⟨zero_le_one, le_rfl⟩ hτ.2
  rwa [nu_one hab hu] at this

lemma nu_cont (hab : a < b) (hu : ContinuousOn u (Set.Icc a b)) :
    ContinuousOn (nu u a b) (Set.Icc 0 1) := by
  refine ContinuousOn.div_const (ContinuousOn.sub ?_ continuousOn_const) _
  exact hu.comp (by fun_prop : Continuous fun τ : ℝ => a + (b - a) * τ).continuousOn
    (fun τ hτ => nu_arg_mem hab hτ)

lemma nu_midCvx (hab : a < b) (hu : StrictMonoOn u (Set.Icc a b))
    (hc : ConvexOn ℝ (Set.Icc a b) u) {z t : ℝ} (h1 : z + t ∈ Set.Icc (0:ℝ) 1)
    (h2 : z - t ∈ Set.Icc (0:ℝ) 1) : 2 * nu u a b z ≤ nu u a b (z+t) + nu u a b (z-t) := by
  have hd := hu ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have := hc.2 (nu_arg_mem hab h1) (nu_arg_mem hab h2) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show (1/2:ℝ) * (a + (b - a) * (z + t)) + 1/2 * (a + (b - a) * (z - t))
    = a + (b - a) * z by ring] at this
  unfold nu
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

end

/-- Values in `{a, w, b}`: `V` and `E` through the two levels. -/
lemma V_three (u H : ℝ → ℝ) (X : Lottery) (a w b : ℝ) (haw : a ≤ w) (hwb : w ≤ b)
    (hX : ∀ v ∈ X.supp, v = a ∨ v = w ∨ v = b) (h0 : H 0 = 0) (h1 : H 1 = 1) :
    V u H X = u a + H (X.S w) * (u w - u a) + H (X.S b) * (u b - u w) ∧
      X.mean = a + X.S w * (w - a) + X.S b * (b - w) := by
  have dec : ∀ f : ℝ → ℝ, ∀ x ∈ X.supp,
      f x = f a + (if w ≤ x then f w - f a else 0) + (if b ≤ x then f b - f w else 0) := by
    intro f x hx
    have e1 : (if w ≤ x then f w - f a else 0) = f (min x w) - f a := by
      split_ifs with h
      · rw [min_eq_right h]
      · have : x = a := by
          rcases hX x hx with e | e | e
          · exact e
          · exact absurd (e ▸ le_rfl) h
          · exact absurd (by rw [e]; exact hwb) h
        rw [min_eq_left (not_le.1 h).le, this]; simp
    have e2 : (if b ≤ x then f b - f w else 0) = f x - f (min x w) := by
      split_ifs with h
      · have : x = b := by
          rcases hX x hx with e | e | e
          · have : b ≤ a := e ▸ h
            have : x = b := by rw [e]; linarith
            exact this
          · have : b ≤ w := e ▸ h
            rw [e]; linarith
          · exact e
        rw [this, min_eq_right hwb]
      · rcases hX x hx with e | e | e
        · rw [e, min_eq_left haw, sub_self]
        · rw [e, min_self, sub_self]
        · exact absurd (e ▸ le_rfl) h
    rw [e1, e2]; ring
  constructor
  · have : V u H X = ∑ x ∈ X.supp, ((H (X.S x) - H (X.Sgt x)) * u a
        + (if w ≤ x then (H (X.S x) - H (X.Sgt x)) * (u w - u a) else 0)
        + (if b ≤ x then (H (X.S x) - H (X.Sgt x)) * (u b - u w) else 0)) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      conv_lhs => rw [dec u x hx]
      split_ifs <;> ring
    rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      X.sum_rank, X.tail_ge, X.tail_ge, h0, h1]
    ring
  · have : X.mean = ∑ x ∈ X.supp, (X.p x * a + (if w ≤ x then X.p x * (w - a) else 0)
        + (if b ≤ x then X.p x * (b - w) else 0)) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      conv_lhs => rw [show X.p x * x = X.p x * id x from rfl, dec id x hx]
      simp only [id_eq]
      split_ifs <;> ring
    rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, X.total, one_mul]
    rfl

/-- **rdu:wcompact (a)**. -/
theorem wcompact_a (a b : ℝ) (hab : a < b) (u H : ℝ → ℝ) (hu : IsUtility a b u)
    (hc : ConvexOn ℝ (Set.Icc a b) u) (hw : IsWeighting H) :
    WRA a b u H ↔ ∀ s2 s3 z : ℝ, 0 ≤ s3 → s3 ≤ s2 → s2 ≤ 1 → z ∈ Set.Icc (0:ℝ) 1 →
      (1 - nu u a b z) * H s3 + nu u a b z * H s2 ≤ nu u a b (s3 + (s2 - s3) * z) := by
  have hd : 0 < u b - u a := sub_pos.2 (hu.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
  have key : ∀ (S2 S3 w : ℝ) (z : ℝ), w = a + (b - a) * z →
      (u a + H S2 * (u w - u a) + H S3 * (u b - u w) ≤ u (a + S2 * (w - a) + S3 * (b - w)) ↔
        (1 - nu u a b z) * H S3 + nu u a b z * H S2 ≤ nu u a b (S3 + (S2 - S3) * z)) := by
    intro S2 S3 w z e
    have e1 : a + S2 * (w - a) + S3 * (b - w) = a + (b - a) * (S3 + (S2 - S3) * z) := by
      rw [e]; ring
    have e2 : (1 - nu u a b z) * H S3 + nu u a b z * H S2
        = (H S2 * (u w - u a) + H S3 * (u b - u w)) / (u b - u a) := by
      unfold nu
      rw [← e]
      field_simp
      ring
    rw [e1, e2]
    unfold nu
    rw [div_le_div_iff_of_pos_right hd]
    constructor <;> intro h <;> linarith
  constructor
  · intro h s2 s3 z h3 h32 h2 hz
    set w := a + (b - a) * z with hwz
    have hwm : w ∈ Set.Icc a b := nu_arg_mem hab hz
    have hv : IsVec 3 (v3 a w b) (v3 (1 - s2) (s2 - s3) s3) :=
      v3_isVec hwm.1 hwm.2 (by linarith) (by linarith) h3 (by ring)
    have := h (ofVec 3 _ _ hv) (v3_in hv ⟨le_rfl, hab.le⟩ hwm ⟨hab.le, le_rfl⟩)
    unfold gap at this
    rw [v3_V hv u H (by ring), v3_mean hv, sub_nonpos] at this
    refine (key s2 s3 w z hwz).1 ?_
    rw [show a + s2 * (w - a) + s3 * (b - w) = (1 - s2) * a + (s2 - s3) * w + s3 * b by ring]
    rw [show s2 - s3 + s3 = s2 by ring, hw.2.1, hw.2.2.1] at this
    linarith
  · intro h
    rw [wthree_a_compact a b hab.le u H hu.1 hc hw]
    intro w hwm X hX
    set z := (w - a) / (b - a) with hz
    have hba : 0 < b - a := sub_pos.2 hab
    have hwz : w = a + (b - a) * z := by rw [hz]; field_simp; ring
    have hzm : z ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hwm.1) hba.le, (div_le_one hba).2 (by linarith [hwm.2])⟩
    obtain ⟨hV, hm⟩ := V_three u H X a w b hwm.1 hwm.2 hX hw.2.1 hw.2.2.1
    unfold gap
    rw [hV, hm, sub_nonpos]
    exact (key _ _ w z hwz).2 (h _ _ z (X.S_nonneg b) (X.S_antitone hwm.2) (X.S_le_one w) hzm)

/-- `G` contains the interior knots: off `G`, `ū` is affine near every point of `(0,1)`. -/
def KnotsIn (u : ℝ → ℝ) (a b : ℝ) (G : Finset ℝ) : Prop :=
  (∀ g ∈ G, g ∈ Set.Ioo (0:ℝ) 1) ∧
  ∀ t ∈ Set.Ioo (0:ℝ) 1, t ∉ G → ∃ δ > 0, ∃ σ, ∀ s, |s - t| < δ → nu u a b s = nu u a b t + σ * (s - t)

/-- **rdu:wcompact (b)**. -/
theorem wcompact_b (a b : ℝ) (hab : a < b) (u H : ℝ → ℝ) (hu : IsUtility a b u)
    (hc : ConvexOn ℝ (Set.Icc a b) u) (hw : IsWeighting H) (G : Finset ℝ) (hG : KnotsIn u a b G) :
    WRA a b u H ↔ (∀ s ∈ Set.Icc (0:ℝ) 1, H s ≤ nu u a b s) ∧
      (∀ g ∈ G, ∀ s2 s3 : ℝ, 0 ≤ s3 → s3 < g → g < s2 → s2 ≤ 1 →
        (1 - nu u a b ((g - s3)/(s2 - s3))) * H s3 + nu u a b ((g - s3)/(s2 - s3)) * H s2
          ≤ nu u a b g) := by
  rw [wcompact_a a b hab u H hu hc hw]
  constructor
  · intro h
    constructor
    · intro s hs
      have := h s s 0 hs.1 le_rfl hs.2 ⟨le_rfl, zero_le_one⟩
      simpa [nu_zero] using this
    · intro g hg s2 s3 h3 h3g hg2 h2
      have h23 : 0 < s2 - s3 := by linarith
      have hz : (g - s3)/(s2 - s3) ∈ Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg (by linarith) h23.le, (div_le_one h23).2 (by linarith)⟩
      have := h s2 s3 _ h3 (by linarith) h2 hz
      rwa [show s3 + (s2 - s3) * ((g - s3) / (s2 - s3)) = g by field_simp; ring] at this
  · rintro ⟨hE, hK⟩ s2 s3 z0 h3 h32 h2 hz0
    set Γ : ℝ → ℝ := fun z => (1 - nu u a b z) * H s3 + nu u a b z * H s2
      - nu u a b (s3 + (s2 - s3) * z) with hΓ
    have hmem : ∀ z ∈ Set.Icc (0:ℝ) 1, s3 + (s2 - s3) * z ∈ Set.Icc (0:ℝ) 1 := by
      intro z hz
      refine ⟨?_, ?_⟩
      · have := mul_nonneg (sub_nonneg.2 h32) hz.1; linarith
      · have := mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.2 h32); linarith
    have hΓc : ContinuousOn Γ (Set.Icc 0 1) := by
      have c1 := nu_cont hab hu.1
      refine (((continuousOn_const.sub c1).mul continuousOn_const).add
        (c1.mul continuousOn_const)).sub ?_
      exact c1.comp (by fun_prop : Continuous fun z : ℝ => s3 + (s2 - s3) * z).continuousOn
        (fun z hz => hmem z hz)
    set K : Set (Unit → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) with hKd
    have hKc : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hKm : ∀ y : Unit → ℝ, y ∈ K ↔ y () ∈ Set.Icc (0:ℝ) 1 := by
      intro y; exact ⟨fun h => h () trivial, fun h i _ => by cases i; exact h⟩
    obtain ⟨y, hy, hmax, hext⟩ := exists_extremal_max K hKc
      ⟨fun _ => z0, (hKm _).2 hz0⟩ (fun y => Γ (y ()))
      (hΓc.comp (continuous_apply ()).continuousOn (fun y hy => (hKm y).1 hy))
    set z := y () with hz
    have hzm : z ∈ Set.Icc (0:ℝ) 1 := (hKm y).1 hy
    have hle : Γ z0 ≤ Γ z := hmax (fun _ => z0) ((hKm _).2 hz0)
    suffices Γ z ≤ 0 by
      have := le_trans hle this
      simp only [hΓ] at this
      linarith
    have s2m : s2 ∈ Set.Icc (0:ℝ) 1 := ⟨le_trans h3 h32, h2⟩
    have s3m : s3 ∈ Set.Icc (0:ℝ) 1 := ⟨h3, le_trans h32 h2⟩
    have hHm : H s3 ≤ H s2 := hw.1 s3m s2m h32
    rcases eq_or_lt_of_le hzm.1 with e0 | z0'
    · simp only [hΓ, ← e0, nu_zero, mul_zero, add_zero]
      have := hE s3 s3m; linarith
    rcases eq_or_lt_of_le hzm.2 with e1 | z1'
    · simp only [hΓ, e1, nu_one hab hu.2, mul_one]
      have := hE s2 s2m
      rw [show s3 + (s2 - s3) = s2 by ring]; linarith
    set m := s3 + (s2 - s3) * z with hm
    by_cases hknot : s3 < s2 ∧ m ∈ G
    · obtain ⟨hlt, hmG⟩ := hknot
      have h23 : 0 < s2 - s3 := by linarith
      have a1 : s3 < m := by have := mul_pos h23 z0'; linarith
      have a2 : m < s2 := by have := mul_lt_mul_of_pos_left z1' h23; linarith
      have := hK m hmG s2 s3 h3 a1 a2 h2
      rw [show (m - s3)/(s2 - s3) = z by rw [hm]; field_simp; ring] at this
      simp only [hΓ, ← hm]; linarith
    · exfalso
      -- a small symmetric move of `z`
      obtain ⟨δ, hδ, haff⟩ : ∃ δ > 0, ∀ t, |t| < δ →
          nu u a b (m + (s2 - s3) * t) + nu u a b (m - (s2 - s3) * t) = 2 * nu u a b m := by
        rcases eq_or_lt_of_le h32 with e | hlt
        · refine ⟨1, one_pos, fun t _ => ?_⟩
          rw [e, sub_self, zero_mul, add_zero, sub_zero]; ring
        · have h23 : 0 < s2 - s3 := by linarith
          have hm01 : m ∈ Set.Ioo (0:ℝ) 1 := by
            have := mul_pos h23 z0'
            have := mul_lt_mul_of_pos_left z1' h23
            constructor <;> linarith [s2m.2]
          obtain ⟨δ, hδ, σ, g⟩ := hG.2 m hm01 (fun c => hknot ⟨hlt, c⟩)
          refine ⟨δ, hδ, fun t ht => ?_⟩
          have : |(s2 - s3) * t| < δ := by
            rw [abs_mul, abs_of_pos h23]
            refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg t) ?_) ht
            linarith [s2m.2]
          rw [g (m + (s2 - s3) * t) (by rwa [add_sub_cancel_left]),
            g (m - (s2 - s3) * t) (by rw [sub_sub_cancel_left, abs_neg]; exact this)]
          ring
      set t := min δ (min z (1 - z)) / 2 with ht
      have hpos : 0 < min δ (min z (1 - z)) := lt_min hδ (lt_min z0' (by linarith))
      have t0 : 0 < t := by positivity
      have tδ : t < δ := by have := min_le_left δ (min z (1 - z)); linarith [ht]
      have tz : t < z := by
        have := le_trans (min_le_right δ (min z (1 - z))) (min_le_left _ _); linarith [ht]
      have t1 : t < 1 - z := by
        have := le_trans (min_le_right δ (min z (1 - z))) (min_le_right _ _); linarith [ht]
      have zp : z + t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have zm : z - t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
      have e1 : y + (fun _ => t) = fun _ => z + t := by funext i; simp [hz]
      have e2 : y - (fun _ => t) = fun _ => z - t := by funext i; simp [hz]
      have h2d : 2 * Γ z ≤ Γ (z + t) + Γ (z - t) := by
        have c1 := nu_midCvx hab hu.2 hc zp zm
        have c2 := haff t (by rwa [abs_of_pos t0])
        have p1 : s3 + (s2 - s3) * (z + t) = m + (s2 - s3) * t := by rw [hm]; ring
        have p2 : s3 + (s2 - s3) * (z - t) = m - (s2 - s3) * t := by rw [hm]; ring
        have := mul_le_mul_of_nonneg_left c1 (sub_nonneg.2 hHm)
        simp only [hΓ, p1, p2, ← hm]
        nlinarith
      have hP : y + (fun _ : Unit => t) ∈ K := by rw [e1]; exact (hKm _).2 zp
      have hM : y - (fun _ : Unit => t) ∈ K := by rw [e2]; exact (hKm _).2 zm
      have hI2 : 2 * Γ (y ()) ≤ Γ ((y + fun _ : Unit => t) ()) + Γ ((y - fun _ : Unit => t) ()) := by
        rw [e1, e2]; exact h2d
      have := hext (fun _ => t) hP hM hI2
      exact absurd (congrFun this ()) t0.ne'

/-- The finite set whose minimum is `φ_u(p)`. -/
noncomputable def Mset (u : ℝ → ℝ) (a b : ℝ) (G : Finset ℝ) (p : ℝ) : Finset ℝ :=
  insert (nu u a b p)
    ((G.filter (fun g => g ≤ p)).image (fun g => nu u a b g / nu u a b (g/p)) ∪
     (G.filter (fun g => p ≤ g)).image (fun g =>
       (nu u a b g - nu u a b ((g - p)/(1 - p))) / (1 - nu u a b ((g - p)/(1 - p)))))

/-- **rdu:wcompact (c)**: `φ_u(p)` is the minimum of the finite set. -/
theorem wcompact_c (a b : ℝ) (hab : a < b) (u : ℝ → ℝ) (hu : IsUtility a b u)
    (hc : ConvexOn ℝ (Set.Icc a b) u) (G : Finset ℝ) (hG : KnotsIn u a b G) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) : IsLeast (↑(Mset u a b G p)) (phi (Set.Icc a b) u p) := by
  have hI : IsInterval (Set.Icc a b) := IsInterval.Icc hab
  have pm : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp0.le, hp1.le⟩
  set ū := nu u a b with hū
  have mono : MonotoneOn ū (Set.Icc 0 1) := (nu_strictMono hab hu.2).monotoneOn
  have n0 : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ ū t := fun t ht => nu_nonneg hab hu.2 ht
  have n1 : ∀ t ∈ Set.Icc (0:ℝ) 1, ū t ≤ 1 := fun t ht => nu_le_one hab hu.2 ht
  have u0 : ū 0 = 0 := nu_zero
  have u1 : ū 1 = 1 := nu_one hab hu.2
  have gm : ∀ g ∈ G, g ∈ Set.Icc (0:ℝ) 1 := fun g hg =>
    ⟨(hG.1 g hg).1.le, (hG.1 g hg).2.le⟩
  have rpos : ∀ g ∈ G, g ≤ p → 0 < ū (g/p) ∧ g/p ∈ Set.Icc (0:ℝ) 1 := by
    intro g hg hgp
    have h1 : g/p ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (gm g hg).1 hp0.le, (div_le_one hp0).2 hgp⟩
    have := nu_strictMono hab hu.2 ⟨le_rfl, zero_le_one⟩ h1 (div_pos (hG.1 g hg).1 hp0)
    rw [← hū, u0] at this
    exact ⟨this, h1⟩
  have zg : ∀ g ∈ G, p ≤ g → (g - p)/(1 - p) ∈ Set.Icc (0:ℝ) 1 ∧ ū ((g - p)/(1 - p)) < 1 ∧
      (g - p)/(1 - p) ≤ g := by
    intro g hg hpg
    have h1p : 0 < 1 - p := by linarith
    have g1 := (hG.1 g hg).2
    have h1 : (g - p)/(1 - p) < 1 := (div_lt_one h1p).2 (by linarith)
    have h2 : (g - p)/(1 - p) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith) h1p.le, h1.le⟩
    refine ⟨h2, ?_, ?_⟩
    · have := nu_strictMono hab hu.2 h2 ⟨zero_le_one, le_rfl⟩ h1
      rwa [← hū, u1] at this
    · rw [div_le_iff₀ h1p]
      nlinarith [mul_nonneg hp0.le (sub_nonneg.2 g1.le)]
  -- every element of the set is non-negative
  have Mnonneg : ∀ r ∈ Mset u a b G p, 0 ≤ r := by
    intro r hr
    rcases Finset.mem_insert.1 hr with e | hr
    · rw [e]; exact n0 p pm
    rcases Finset.mem_union.1 hr with hr | hr
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨hg, hgp⟩ := Finset.mem_filter.1 hg
      exact div_nonneg (n0 g (gm g hg)) (rpos g hg hgp).1.le
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨hg, hpg⟩ := Finset.mem_filter.1 hg
      obtain ⟨z1, z2, z3⟩ := zg g hg hpg
      exact div_nonneg (sub_nonneg.2 (mono z1 (gm g hg) z3)) (sub_nonneg.2 z2.le)
  -- `c ≤ φ(p)` iff `c` is a lower bound of the set
  have key : ∀ c, 0 ≤ c → c ≤ 1 → (c ≤ phi (Set.Icc a b) u p ↔ ∀ r ∈ Mset u a b G p, c ≤ r) := by
    intro c c0 c1
    have hk : IsWeighting (stepk p c) := stepk_isWeighting hp0 hp1 c0 c1
    have k_low : ∀ s, s < p → stepk p c s = 0 := fun s hs => if_pos hs
    have k_mid : ∀ s, p ≤ s → s < 1 → stepk p c s = c := fun s h1 h2 => by
      unfold stepk; rw [if_neg (not_lt.2 h1), if_pos h2]
    have k_one : stepk p c 1 = 1 := hk.2.2.1
    have s1 : c ≤ phi (Set.Icc a b) u p ↔ WRA a b u (stepk p c) := by
      constructor
      · intro h
        exact wstepk hI hu.2 hp0 hp1 c0 h
      · intro h
        have := (two_WRA_iff hI hu.2 hk).1 (fun X hX _ => h X hX) p pm
        rwa [k_mid p le_rfl hp1] at this
    rw [s1, wcompact_b a b hab u _ hu hc hk G hG, ← hū]
    constructor
    · rintro ⟨hE, hK⟩ r hr
      have cp : c ≤ ū p := by
        have := hE p pm
        rwa [k_mid p le_rfl hp1] at this
      rcases Finset.mem_insert.1 hr with e | hr
      · rw [e]; exact cp
      rcases Finset.mem_union.1 hr with hr | hr
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨hg, hgp⟩ := Finset.mem_filter.1 hg
        rw [le_div_iff₀ (rpos g hg hgp).1]
        rcases eq_or_lt_of_le hgp with e | hlt
        · rw [e, div_self hp0.ne', u1, mul_one]; exact cp
        · have := hK g hg p 0 le_rfl (hG.1 g hg).1 hlt hp1.le
          simp only [sub_zero] at this
          rw [k_low 0 hp0, k_mid p le_rfl hp1, mul_zero, zero_add] at this
          linarith
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨hg, hpg⟩ := Finset.mem_filter.1 hg
        obtain ⟨z1, z2, z3⟩ := zg g hg hpg
        rw [le_div_iff₀ (sub_pos.2 z2)]
        rcases eq_or_lt_of_le hpg with e | hlt
        · rw [← e, sub_self, zero_div]; simp only [u0, nu_zero, sub_zero, mul_one]; exact cp
        · have := hK g hg 1 p hp0.le hlt (hG.1 g hg).2 le_rfl
          rw [k_mid p le_rfl hp1, k_one, mul_one] at this
          linarith
    · intro h
      have cp : c ≤ ū p := h _ (Finset.mem_insert_self _ _)
      constructor
      · intro s hs
        by_cases a1 : s < p
        · rw [k_low s a1]; exact n0 s hs
        by_cases a2 : s < 1
        · rw [k_mid s (not_lt.1 a1) a2]
          exact le_trans cp (mono pm hs (not_lt.1 a1))
        · have : s = 1 := le_antisymm hs.2 (not_lt.1 a2)
          rw [this, k_one, u1]
      · intro g hg s2 s3 h3 h3g hg2 h2
        have h23 : 0 < s2 - s3 := by linarith
        set z := (g - s3)/(s2 - s3) with hz
        have zm : z ∈ Set.Icc (0:ℝ) 1 :=
          ⟨div_nonneg (by linarith) h23.le, (div_le_one h23).2 (by linarith)⟩
        have gm' := gm g hg
        have z_le_g : s2 = 1 → z ≤ g := by
          intro e
          rw [hz, div_le_iff₀ h23, e]
          nlinarith [mul_nonneg h3 (sub_nonneg.2 gm'.2)]
        by_cases a3 : s3 < p
        · rw [k_low s3 a3, mul_zero, zero_add]
          by_cases a4 : s2 < p
          · rw [k_low s2 a4, mul_zero]; exact n0 g gm'
          by_cases a5 : s2 < 1
          · rw [k_mid s2 (not_lt.1 a4) a5]
            by_cases a6 : g < p
            · have hr := h (ū g / ū (g/p)) (Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, a6.le⟩, rfl⟩)))
              obtain ⟨rp, rm⟩ := rpos g hg a6.le
              rw [le_div_iff₀ rp] at hr
              have hzg : z ≤ g/p := by
                rw [hz, div_le_div_iff₀ h23 hp0]
                have e1 : p * (g - s3) ≤ s2 * (g - s3) :=
                  mul_le_mul_of_nonneg_right (not_lt.1 a4) (by linarith)
                have e2 : 0 ≤ s3 * (s2 - g) := mul_nonneg h3 (by linarith)
                nlinarith
              have := mul_le_mul_of_nonneg_right (mono zm rm hzg) c0
              nlinarith
            · have := mul_le_of_le_one_left c0 (n1 z zm)
              exact le_trans this (le_trans cp (mono pm gm' (not_lt.1 a6)))
          · have e : s2 = 1 := le_antisymm h2 (not_lt.1 a5)
            rw [show stepk p c s2 = 1 by rw [e]; exact k_one, mul_one]
            exact mono zm gm' (z_le_g e)
        · have hps : p ≤ s3 := not_lt.1 a3
          have s31 : s3 < 1 := lt_of_lt_of_le h3g gm'.2
          have pg : p ≤ g := le_trans hps h3g.le
          rw [k_mid s3 hps s31]
          by_cases a5 : s2 < 1
          · rw [k_mid s2 (by linarith) a5]
            have : (1 - ū z) * c + ū z * c = c := by ring
            rw [this]
            exact le_trans cp (mono pm gm' pg)
          · have e : s2 = 1 := le_antisymm h2 (not_lt.1 a5)
            rw [show stepk p c s2 = 1 by rw [e]; exact k_one, mul_one]
            obtain ⟨z1, z2, z3⟩ := zg g hg pg
            have hr := h ((ū g - ū ((g - p)/(1 - p))) / (1 - ū ((g - p)/(1 - p))))
              (Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, pg⟩, rfl⟩)))
            rw [le_div_iff₀ (sub_pos.2 z2)] at hr
            have hzz : z ≤ (g - p)/(1 - p) := by
              have h1p : 0 < 1 - p := by linarith
              rw [hz, e, div_le_div_iff₀ (by linarith) h1p]
              nlinarith [mul_nonneg (sub_nonneg.2 hps) (sub_nonneg.2 gm'.2)]
            have := mul_le_mul_of_nonneg_right (mono zm z1 hzz) (sub_nonneg.2 c1)
            nlinarith
  have hne : (Mset u a b G p).Nonempty := Finset.insert_nonempty _ _
  set m := (Mset u a b G p).min' hne with hm
  have mM : m ∈ Mset u a b G p := Finset.min'_mem _ _
  have m0 : 0 ≤ m := Mnonneg m mM
  have m1 : m ≤ 1 :=
    le_trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) (n1 p pm)
  have φ0 := phi_nonneg hI hu.2 hp0.le hp1.le
  have φ1 := phi_le_one hI hu.2 hp0.le hp1.le
  have e : phi (Set.Icc a b) u p = m := by
    refine le_antisymm ?_ ((key m m0 m1).2 (fun r hr => Finset.min'_le _ _ hr))
    exact (key _ φ0 φ1).1 le_rfl m mM
  rw [e]
  exact ⟨mM, fun r hr => Finset.min'_le _ _ hr⟩

end LPB1

namespace LPB1

lemma V_congr (u h h' : ℝ → ℝ) (X : Lottery) (hh : ∀ s ∈ Set.Icc (0:ℝ) 1, h s = h' s) :
    V u h X = V u h' X := by
  unfold V
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hh _ (X.S_mem x), hh _ (X.Sgt_mem x)]

lemma S_pos (X : Lottery) {x : ℝ} (hx : x ∈ X.supp) : 0 < X.S x := by
  have := X.S_sub_Sgt hx
  have := X.Sgt_nonneg x
  have := X.pos x hx
  linarith

/-- The weightings that are weakly risk averse for `u` on `I`. -/
def Wu (I : Set ℝ) (u : ℝ → ℝ) : Set (ℝ → ℝ) := {h | IsWeighting h ∧ WRAon I u h}

section
variable {I : Set ℝ} {u : ℝ → ℝ}

lemma Wu_le_phi (hI : IsInterval I) (hu : StrictMonoOn u I) {h : ℝ → ℝ} (hh : h ∈ Wu I u) :
    ∀ p ∈ Set.Icc (0:ℝ) 1, h p ≤ phi I u p :=
  (two_WRA_iff hI hu hh.1).1 (hh.2.kWRAon 2)

lemma Wu_down (hI : IsInterval I) (hu : StrictMonoOn u I) {h h' : ℝ → ℝ} (hh : h ∈ Wu I u)
    (hw' : IsWeighting h') (hle : ∀ s ∈ Set.Icc (0:ℝ) 1, h' s ≤ h s) : h' ∈ Wu I u := by
  refine ⟨hw', fun X hX => ?_⟩
  have := V_mono_on hI.1 hu.monotoneOn hw' hh.1 hle X hX
  have h2 := hh.2 X hX
  unfold gap at h2 ⊢
  linarith

lemma stepk_mem (hI : IsInterval I) (hu : StrictMonoOn u I) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    stepk t (phi I u t) ∈ Wu I u :=
  ⟨stepk_isWeighting t0 t1 (phi_nonneg hI hu t0.le t1.le) (phi_le_one hI hu t0.le t1.le),
    wstepk hI hu t0 t1 (phi_nonneg hI hu t0.le t1.le) le_rfl⟩

lemma stepk_at (t c : ℝ) (t1 : t < 1) : stepk t c t = c := by
  unfold stepk; rw [if_neg (lt_irrefl _), if_pos t1]

lemma max_isWeighting {h1 h2 : ℝ → ℝ} (w1 : IsWeighting h1) (w2 : IsWeighting h2) :
    IsWeighting (fun s => max (h1 s) (h2 s)) := by
  refine ⟨fun s hs t ht hst => max_le_max (w1.1 hs ht hst) (w2.1 hs ht hst), ?_, ?_, fun s hs => ?_⟩
  · simp [w1.2.1, w2.2.1]
  · simp [w1.2.2.1, w2.2.2.1]
  · exact ⟨le_max_of_le_left (w1.2.2.2 hs).1, max_le (w1.2.2.2 hs).2 (w2.2.2.2 hs).2⟩

/-- Finite family of levels: there is a weakly risk averse weighting equal to `φ_u` at them
(assuming closure under maxima). -/
lemma exists_Wu_eq_phi (hI : IsInterval I) (hu : StrictMonoOn u I)
    (hB : ∀ h1 ∈ Wu I u, ∀ h2 ∈ Wu I u, (fun s => max (h1 s) (h2 s)) ∈ Wu I u)
    (F : Finset ℝ) (hF : ∀ t ∈ F, t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ g ∈ Wu I u, ∀ t ∈ F, g t = phi I u t := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨stepk (1/2) 0, by
      have := stepk_mem hI hu (t := 1/2) (by norm_num) (by norm_num)
      refine ⟨stepk_isWeighting (by norm_num) (by norm_num) le_rfl zero_le_one, ?_⟩
      exact wstepk hI hu (by norm_num) (by norm_num) le_rfl (phi_nonneg hI hu (by norm_num) (by norm_num)),
      fun t ht => absurd ht (Finset.notMem_empty _)⟩
  | insert t0 F hnot ih =>
    obtain ⟨g, hg, hgF⟩ := ih (fun t ht => hF t (Finset.mem_insert_of_mem ht))
    have ht0 := hF t0 (Finset.mem_insert_self _ _)
    have hk := stepk_mem hI hu ht0.1 ht0.2
    have hm := hB g hg _ hk
    refine ⟨_, hm, fun t ht => ?_⟩
    have hle := Wu_le_phi hI hu hm t ⟨(hF t ht).1.le, (hF t ht).2.le⟩
    rcases Finset.mem_insert.1 ht with rfl | ht'
    · refine le_antisymm hle ?_
      exact le_trans (le_of_eq (stepk_at t _ ht0.2).symm) (le_max_right _ _)
    · refine le_antisymm hle ?_
      exact le_trans (le_of_eq (hgF t ht').symm) (le_max_left _ _)

/-- `(b) ⇒ (d)`. -/
lemma lattice_B_D (hI : IsInterval I) (hu : StrictMonoOn u I)
    (hB : ∀ h1 ∈ Wu I u, ∀ h2 ∈ Wu I u, (fun s => max (h1 s) (h2 s)) ∈ Wu I u) :
    WRAon I u (phi I u) := by
  classical
  intro X hX
  set F : Finset ℝ := (X.supp.filter (fun x => X.bot < x)).image X.S with hFdef
  have hF : ∀ t ∈ F, t ∈ Set.Ioo (0:ℝ) 1 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hxs, hxb⟩ := Finset.mem_filter.1 hx
    exact ⟨S_pos X hxs, S_lt_one_of_bot_lt X hxb⟩
  obtain ⟨g, hg, hgF⟩ := exists_Wu_eq_phi hI hu hB F hF
  have hphi := phi_isWeighting hI hu
  have hVe : V u (phi I u) X = V u g X := by
    rw [V_layer u _ X hphi.2.1 hphi.2.2.1, V_layer u g X hg.1.2.1 hg.1.2.2.1]
    congr 1
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [hgF _ (Finset.mem_image_of_mem _ hx)]
  have := hg.2 X hX
  unfold gap at this ⊢
  rw [hVe]; exact this

/-- `(c) ⇒ (d)`. -/
lemma lattice_C_D (hI : IsInterval I) (hu : StrictMonoOn u I)
    (hC : ∃ g ∈ Wu I u, ∀ h ∈ Wu I u, ∀ s ∈ Set.Icc (0:ℝ) 1, h s ≤ g s) :
    WRAon I u (phi I u) := by
  obtain ⟨g, hg, hmax⟩ := hC
  have hphi := phi_isWeighting hI hu
  have heq : ∀ s ∈ Set.Icc (0:ℝ) 1, g s = phi I u s := by
    intro s hs
    refine le_antisymm (Wu_le_phi hI hu hg s hs) ?_
    rcases eq_or_lt_of_le hs.1 with e | s0
    · rw [← e, phi_zero, hg.1.2.1]
    rcases eq_or_lt_of_le hs.2 with e | s1
    · rw [e, phi_one, hg.1.2.2.1]
    have := hmax _ (stepk_mem hI hu s0 s1) s hs
    rwa [stepk_at s _ s1] at this
  intro X hX
  have := hg.2 X hX
  unfold gap at this ⊢
  rw [V_congr u (phi I u) g X (fun s hs => (heq s hs).symm)]
  exact this

end

/-! ### Maximal elements (Zorn) -/

/-- The canonical extension of a weighting: `0` below `0`, `1` above `1`. -/
noncomputable def can (h : ℝ → ℝ) : ℝ → ℝ := fun s => if s < 0 then 0 else if s ≤ 1 then h s else 1

lemma can_eq {h : ℝ → ℝ} {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : can h s = h s := by
  unfold can; rw [if_neg (not_lt.2 hs.1), if_pos hs.2]

lemma can_isWeighting {h : ℝ → ℝ} (hw : IsWeighting h) : IsWeighting (can h) := by
  refine ⟨fun s hs t ht hst => ?_, ?_, ?_, fun s hs => ?_⟩
  · rw [can_eq hs, can_eq ht]; exact hw.1 hs ht hst
  · rw [can_eq ⟨le_rfl, zero_le_one⟩]; exact hw.2.1
  · rw [can_eq ⟨zero_le_one, le_rfl⟩]; exact hw.2.2.1
  · rw [can_eq hs]; exact hw.2.2.2 hs

/-- Normalised class: `h = 0` below `0`, `h = 1` above `1`. -/
def Wc (I : Set ℝ) (u : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {h | IsWeighting h ∧ (∀ s < 0, h s = 0) ∧ (∀ s, 1 < s → h s = 1) ∧ WRAon I u h}

lemma can_mem {I : Set ℝ} {u h : ℝ → ℝ} (hh : h ∈ Wu I u) : can h ∈ Wc I u := by
  refine ⟨can_isWeighting hh.1, fun s hs => by simp [can, hs], fun s hs => ?_, fun X hX => ?_⟩
  · unfold can; rw [if_neg (by linarith), if_neg (not_le.2 hs)]
  · have := hh.2 X hX
    unfold gap at this ⊢
    rw [V_congr u (can h) h X (fun s hs => can_eq hs)]; exact this

lemma Wc_sub {I : Set ℝ} {u h : ℝ → ℝ} (hh : h ∈ Wc I u) : h ∈ Wu I u := ⟨hh.1, hh.2.2.2⟩

lemma chain_finite_ub {c : Set (ℝ → ℝ)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) (F : Finset ℝ)
    (k : ℝ → ℝ → ℝ) (hk : ∀ x ∈ F, k x ∈ c) : ∃ g0 ∈ c, ∀ x ∈ F, k x ≤ g0 := by
  classical
  induction F using Finset.induction_on with
  | empty => obtain ⟨g, hg⟩ := hne; exact ⟨g, hg, fun x hx => absurd hx (Finset.notMem_empty _)⟩
  | insert x0 F hnot ih =>
    obtain ⟨g0, hg0, hle⟩ := ih (fun x hx => hk x (Finset.mem_insert_of_mem hx))
    have hx0 := hk x0 (Finset.mem_insert_self _ _)
    rcases hc.total hx0 hg0 with h | h
    · exact ⟨g0, hg0, fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact h
        · exact hle x hx⟩
    · exact ⟨k x0, hx0, fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact le_rfl
        · exact le_trans (hle x hx) h⟩

section
variable {I : Set ℝ} {u : ℝ → ℝ}

lemma Wc_le_one {g : ℝ → ℝ} (hg : g ∈ Wc I u) (s : ℝ) : g s ≤ 1 := by
  by_cases h0 : s < 0
  · rw [hg.2.1 s h0]; exact zero_le_one
  by_cases h1 : 1 < s
  · rw [hg.2.2.1 s h1]
  · exact (hg.1.2.2.2 ⟨not_lt.1 h0, not_lt.1 h1⟩).2

lemma Wc_nonneg {g : ℝ → ℝ} (hg : g ∈ Wc I u) (s : ℝ) : 0 ≤ g s := by
  by_cases h0 : s < 0
  · rw [hg.2.1 s h0]
  by_cases h1 : 1 < s
  · rw [hg.2.2.1 s h1]; exact zero_le_one
  · exact (hg.1.2.2.2 ⟨not_lt.1 h0, not_lt.1 h1⟩).1

/-- Chains in `Wc` have an upper bound in `Wc` (pointwise supremum). -/
lemma Wc_chain_ub (hI : IsInterval I) (hu : StrictMonoOn u I) {c : Set (ℝ → ℝ)} (hcs : c ⊆ Wc I u)
    (hc : IsChain (· ≤ ·) c) {y : ℝ → ℝ} (hy : y ∈ c) :
    ∃ ub ∈ Wc I u, ∀ z ∈ c, z ≤ ub := by
  classical
  haveI : Nonempty c := ⟨⟨y, hy⟩⟩
  set ub : ℝ → ℝ := fun s => ⨆ g : c, (g : ℝ → ℝ) s with hub
  have bdd : ∀ s, BddAbove (Set.range fun g : c => (g : ℝ → ℝ) s) :=
    fun s => ⟨1, by rintro _ ⟨g, rfl⟩; exact Wc_le_one (hcs g.2) s⟩
  have le_ub : ∀ g ∈ c, ∀ s, g s ≤ ub s := fun g hg s => le_ciSup (bdd s) (⟨g, hg⟩ : c)
  have ub_le : ∀ s (M : ℝ), (∀ g ∈ c, g s ≤ M) → ub s ≤ M :=
    fun s M h => ciSup_le (fun g => h g g.2)
  have ub_nonneg : ∀ s, 0 ≤ ub s := fun s => le_trans (Wc_nonneg (hcs hy) s) (le_ub y hy s)
  have ub_le_one : ∀ s, ub s ≤ 1 := fun s => ub_le s 1 (fun g hg => Wc_le_one (hcs hg) s)
  have hub_w : IsWeighting ub := by
    refine ⟨fun s hs t ht hst => ub_le s _ (fun g hg => le_trans ((hcs hg).1.1 hs ht hst)
      (le_ub g hg t)), ?_, ?_, fun s hs => ⟨ub_nonneg s, ub_le_one s⟩⟩
    · exact le_antisymm (ub_le 0 0 (fun g hg => le_of_eq (hcs hg).1.2.1)) (ub_nonneg 0)
    · exact le_antisymm (ub_le_one 1) (le_trans (le_of_eq (hcs hy).1.2.2.1.symm) (le_ub y hy 1))
  have hub_neg : ∀ s < 0, ub s = 0 := fun s hs =>
    le_antisymm (ub_le s 0 (fun g hg => le_of_eq ((hcs hg).2.1 s hs))) (ub_nonneg s)
  have hub_pos : ∀ s, 1 < s → ub s = 1 := fun s hs =>
    le_antisymm (ub_le_one s) (le_trans (le_of_eq ((hcs hy).2.2.1 s hs).symm) (le_ub y hy s))
  refine ⟨ub, ⟨hub_w, hub_neg, hub_pos, fun X hX => ?_⟩, fun z hz s => le_ub z hz s⟩
  -- weak risk aversion of the supremum
  by_contra hcon
  push Not at hcon
  set δ := gap u ub X with hδ
  have hδ0 : 0 < δ := hcon
  have hmon := hu.monotoneOn
  set Fx : Finset ℝ := X.supp.filter (fun x => X.bot < x) with hFx
  set Δ : ℝ → ℝ := fun x => u x - u (X.prev x) with hΔ
  have hΔ0 : ∀ x ∈ Fx, 0 ≤ Δ x := by
    intro x hx
    obtain ⟨hxs, hxb⟩ := Finset.mem_filter.1 hx
    have hpm := X.prev_mem_of_bot_lt hxb
    have hlt := X.prev_lt_of_bot_lt hxs hxb
    exact sub_nonneg.2 (hmon (hX _ hpm) (hX _ hxs) hlt.le)
  set D := ∑ x ∈ Fx, Δ x with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg hΔ0
  set ε := δ / (D + 1) with hε
  have hε0 : 0 < ε := div_pos hδ0 (by linarith)
  have hpick : ∀ x ∈ Fx, ∃ g ∈ c, ub (X.S x) - ε < g (X.S x) := by
    intro x _
    have : ub (X.S x) - ε < ub (X.S x) := by linarith
    obtain ⟨g, hg⟩ := exists_lt_of_lt_ciSup this
    exact ⟨g.1, g.2, hg⟩
  choose! k hkc hkv using hpick
  obtain ⟨g0, hg0, hg0le⟩ := chain_finite_ub hc ⟨y, hy⟩ Fx (fun x => k x) (fun x hx => hkc x hx)
  have hg0Wc := hcs hg0
  have hV0 := hg0Wc.2.2.2 X hX
  unfold gap at hV0
  have e1 : V u ub X = u X.bot + ∑ x ∈ Fx, ub (X.S x) * Δ x := V_layer u ub X hub_w.2.1 hub_w.2.2.1
  have e2 : V u g0 X = u X.bot + ∑ x ∈ Fx, g0 (X.S x) * Δ x :=
    V_layer u g0 X hg0Wc.1.2.1 hg0Wc.1.2.2.1
  have key : ∑ x ∈ Fx, ub (X.S x) * Δ x - ε * D ≤ ∑ x ∈ Fx, g0 (X.S x) * Δ x := by
    rw [hD, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun x hx => ?_)
    have h1 : ub (X.S x) - ε < g0 (X.S x) :=
      lt_of_lt_of_le (hkv x hx) (hg0le x hx (X.S x))
    nlinarith [hΔ0 x hx]
  have hδdef : δ = V u ub X - u X.mean := rfl
  have : ε * D < δ := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  linarith

end

lemma exists_maximal_Wc {I : Set ℝ} {u : ℝ → ℝ} (hI : IsInterval I) (hu : StrictMonoOn u I)
    {h : ℝ → ℝ} (hh : h ∈ Wu I u) :
    ∃ m, Maximal (fun g => g ∈ Wc I u) m ∧ ∀ s ∈ Set.Icc (0:ℝ) 1, h s ≤ m s := by
  have hcm := can_mem hh
  obtain ⟨m, hm1, hm2⟩ := zorn_le_nonempty₀ {g | g ∈ Wc I u ∧ can h ≤ g}
    (fun c hcs hc y hy => by
      obtain ⟨ub, hub, hle⟩ := Wc_chain_ub hI hu (fun z hz => (hcs hz).1) hc hy
      exact ⟨ub, ⟨hub, le_trans (hcs hy).2 (hle y hy)⟩, hle⟩) (can h) ⟨hcm, le_rfl⟩
  refine ⟨m, ⟨hm2.prop.1, fun g hg hmg => hm2.le_of_ge ⟨hg, le_trans hm1 hmg⟩ hmg⟩, fun s hs => ?_⟩
  have := hm1 s
  rwa [can_eq hs] at this

/-- **rdu:wlattice**. -/
theorem wlattice {I : Set ℝ} {u : ℝ → ℝ} (hI : IsInterval I) (hu : StrictMonoOn u I) :
    (StrongForm I u ↔ ∀ h1 ∈ Wu I u, ∀ h2 ∈ Wu I u, (fun s => max (h1 s) (h2 s)) ∈ Wu I u) ∧
    (StrongForm I u ↔ ∃ g ∈ Wu I u, ∀ h ∈ Wu I u, ∀ s ∈ Set.Icc (0:ℝ) 1, h s ≤ g s) ∧
    (StrongForm I u ↔ WRAon I u (phi I u)) ∧
    (¬ StrongForm I u → ∃ m₁ m₂, Maximal (fun g => g ∈ Wc I u) m₁ ∧ Maximal (fun g => g ∈ Wc I u) m₂ ∧
      m₁ ≠ m₂) ∧
    (¬ StrongForm I u → ¬ ∃ g, IsWeighting g ∧ (∀ h, IsWeighting h → (∀ s ∈ Set.Icc (0:ℝ) 1, h s ≤ g s) →
        h ∈ Wu I u) ∧ ∀ g', IsWeighting g' →
        (∀ h, IsWeighting h → (∀ s ∈ Set.Icc (0:ℝ) 1, h s ≤ g' s) → h ∈ Wu I u) →
        ∀ s ∈ Set.Icc (0:ℝ) 1, g' s ≤ g s) := by
  have hD : WRAon I u (phi I u) → StrongForm I u := (strongForm_iff hI hu).2
  have hA_D : StrongForm I u → WRAon I u (phi I u) := (strongForm_iff hI hu).1
  have hphi := phi_isWeighting hI hu
  have A_B : StrongForm I u → ∀ h1 ∈ Wu I u, ∀ h2 ∈ Wu I u, (fun s => max (h1 s) (h2 s)) ∈ Wu I u := by
    intro A h1 h1m h2 h2m
    refine ⟨max_isWeighting h1m.1 h2m.1, ?_⟩
    refine ((A _ (max_isWeighting h1m.1 h2m.1)).2 (fun p hp => ?_))
    exact max_le (Wu_le_phi hI hu h1m p hp) (Wu_le_phi hI hu h2m p hp)
  have A_C : StrongForm I u → ∃ g ∈ Wu I u, ∀ h ∈ Wu I u, ∀ s ∈ Set.Icc (0:ℝ) 1, h s ≤ g s := by
    intro A
    exact ⟨phi I u, ⟨hphi, hA_D A⟩, fun h hh s hs => Wu_le_phi hI hu hh s hs⟩
  have notB : ¬ StrongForm I u → ∃ h1 ∈ Wu I u, ∃ h2 ∈ Wu I u,
      (fun s => max (h1 s) (h2 s)) ∉ Wu I u := by
    intro nA
    by_contra hcon
    push Not at hcon
    exact nA (hD (lattice_B_D hI hu hcon))
  refine ⟨⟨A_B, fun B => hD (lattice_B_D hI hu B)⟩, ⟨A_C, fun C => hD (lattice_C_D hI hu C)⟩,
    ⟨hA_D, hD⟩, fun nA => ?_, fun nA ⟨g, hgw, hgd, hgl⟩ => nA ?_⟩
  · obtain ⟨h1, h1m, h2, h2m, hnot⟩ := notB nA
    obtain ⟨m1, hm1, hl1⟩ := exists_maximal_Wc hI hu h1m
    obtain ⟨m2, hm2, hl2⟩ := exists_maximal_Wc hI hu h2m
    refine ⟨m1, m2, hm1, hm2, fun heq => hnot ?_⟩
    refine Wu_down hI hu (Wc_sub hm1.prop) (max_isWeighting h1m.1 h2m.1) (fun s hs => ?_)
    exact max_le (hl1 s hs) (heq ▸ hl2 s hs)
  · apply hD
    apply lattice_C_D hI hu
    have gW : g ∈ Wu I u := hgd g hgw (fun s _ => le_rfl)
    refine ⟨g, gW, fun h hh s hs => hgl h hh.1 (fun h' hw' hle => ?_) s hs⟩
    exact Wu_down hI hu hh hw' hle

end LPB1

namespace LPB1

/-- The clamp of `s` to `[a,b]`, shifted to start at `0`. -/
noncomputable def seg (a b s : ℝ) : ℝ := min (max s a) b - a

lemma seg_mono (a b : ℝ) : Monotone (seg a b) := fun s t hst => by
  unfold seg
  have := min_le_min_right b (max_le_max_right a hst)
  linarith

lemma seg_nonneg {a b s : ℝ} (hab : a ≤ b) : 0 ≤ seg a b s := by
  unfold seg
  have : a ≤ min (max s a) b := le_min (le_max_right _ _) hab
  linarith

/-- Continuous piecewise linear function through `(x_i, y_i)`, `i = 0..4`. -/
noncomputable def plh (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : ℝ) (s : ℝ) : ℝ :=
  (y1 - y0) / (x1 - x0) * seg x0 x1 s + (y2 - y1) / (x2 - x1) * seg x1 x2 s +
    (y3 - y2) / (x3 - x2) * seg x2 x3 s + (y4 - y3) / (x4 - x3) * seg x3 x4 s

lemma seg_sum {x0 x1 x2 x3 x4 : ℝ} (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3) (h34 : x3 ≤ x4)
    {s : ℝ} (hs0 : x0 ≤ s) (hs4 : s ≤ x4) :
    seg x0 x1 s + seg x1 x2 s + seg x2 x3 s + seg x3 x4 s = s - x0 := by
  unfold seg
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma plh_props {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 c : ℝ} (hx0 : x0 = 0) (hx4 : x4 = 1)
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) (hy0 : y0 = 0) (hy4 : y4 = 1)
    (hc : 0 < c) (c1 : c ≤ (y1 - y0) / (x1 - x0)) (c2 : c ≤ (y2 - y1) / (x2 - x1))
    (c3 : c ≤ (y3 - y2) / (x3 - x2)) (c4 : c ≤ (y4 - y3) / (x4 - x3)) :
    IsWeighting (plh x0 x1 x2 x3 x4 y0 y1 y2 y3 y4) ∧
    ContinuousOn (plh x0 x1 x2 x3 x4 y0 y1 y2 y3 y4) (Set.Icc 0 1) ∧
    StrictMonoOn (plh x0 x1 x2 x3 x4 y0 y1 y2 y3 y4) (Set.Icc 0 1) := by
  set h := plh x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 with hh
  have hmono : ∀ s t, s ≤ t → h t - h s ≥ c * (seg x0 x1 t - seg x0 x1 s + (seg x1 x2 t - seg x1 x2 s)
      + (seg x2 x3 t - seg x2 x3 s) + (seg x3 x4 t - seg x3 x4 s)) := by
    intro s t hst
    have d1 : 0 ≤ seg x0 x1 t - seg x0 x1 s := sub_nonneg.2 (seg_mono _ _ hst)
    have d2 : 0 ≤ seg x1 x2 t - seg x1 x2 s := sub_nonneg.2 (seg_mono _ _ hst)
    have d3 : 0 ≤ seg x2 x3 t - seg x2 x3 s := sub_nonneg.2 (seg_mono _ _ hst)
    have d4 : 0 ≤ seg x3 x4 t - seg x3 x4 s := sub_nonneg.2 (seg_mono _ _ hst)
    simp only [hh, plh]
    nlinarith [mul_le_mul_of_nonneg_right c1 d1, mul_le_mul_of_nonneg_right c2 d2,
      mul_le_mul_of_nonneg_right c3 d3, mul_le_mul_of_nonneg_right c4 d4]
  have hmono' : Monotone h := by
    intro s t hst
    have := hmono s t hst
    have d1 : 0 ≤ seg x0 x1 t - seg x0 x1 s := sub_nonneg.2 (seg_mono _ _ hst)
    have d2 : 0 ≤ seg x1 x2 t - seg x1 x2 s := sub_nonneg.2 (seg_mono _ _ hst)
    have d3 : 0 ≤ seg x2 x3 t - seg x2 x3 s := sub_nonneg.2 (seg_mono _ _ hst)
    have d4 : 0 ≤ seg x3 x4 t - seg x3 x4 s := sub_nonneg.2 (seg_mono _ _ hst)
    nlinarith
  have hcont : Continuous h := by
    have cs : ∀ a b : ℝ, Continuous (seg a b) := fun a b =>
      ((continuous_id.max continuous_const).min continuous_const).sub continuous_const
    simp only [hh, plh]
    exact (((continuous_const.mul (cs _ _)).add (continuous_const.mul (cs _ _))).add
      (continuous_const.mul (cs _ _))).add (continuous_const.mul (cs _ _))
  have h0 : h 0 = 0 := by
    have sz : ∀ a b : ℝ, 0 ≤ a → a ≤ b → seg a b 0 = 0 := fun a b ha hab => by
      unfold seg; rw [max_eq_right ha, min_eq_left hab]; ring
    simp only [hh, plh]
    rw [sz x0 x1 (by rw [hx0]) h01.le, sz x1 x2 (by linarith) h12.le, sz x2 x3 (by linarith) h23.le,
      sz x3 x4 (by linarith) h34.le]
    ring
  have h1 : h 1 = 1 := by
    have hsum : (y1 - y0) / (x1 - x0) * (x1 - x0) + (y2 - y1) / (x2 - x1) * (x2 - x1) +
        (y3 - y2) / (x3 - x2) * (x3 - x2) + (y4 - y3) / (x4 - x3) * (x4 - x3) = y4 - y0 := by
      field_simp; ring
    have e : ∀ a b : ℝ, a ≤ b → b ≤ 1 → seg a b 1 = b - a := fun a b hab hb => by
      unfold seg; rw [max_eq_left (by linarith [hb]), min_eq_right hb]
    simp only [hh, plh]
    rw [e x0 x1 h01.le (by linarith), e x1 x2 h12.le (by linarith), e x2 x3 h23.le (by linarith),
      e x3 x4 h34.le (by linarith)]
    rw [hsum, hy4, hy0]; ring
  refine ⟨⟨hmono'.monotoneOn _, h0, h1, fun s hs => ⟨?_, ?_⟩⟩, hcont.continuousOn, ?_⟩
  · have := hmono' hs.1; rwa [h0] at this
  · have := hmono' hs.2; rwa [h1] at this
  · intro s hs t ht hst
    have := hmono s t hst.le
    have hsum := seg_sum h01.le h12.le h23.le h34.le (s := t) (by rw [hx0]; exact ht.1) (by rw [hx4]; exact ht.2)
    have hsum' := seg_sum h01.le h12.le h23.le h34.le (s := s) (by rw [hx0]; exact hs.1) (by rw [hx4]; exact hs.2)
    nlinarith

end LPB1

namespace LPB1

noncomputable def H1 : ℝ → ℝ :=
  plh 0 (11993/14000) (6/7) (999/1000) 1 0 (1/20) (654/875) (52327/70000) 1
noncomputable def H2 : ℝ → ℝ :=
  plh 0 (1839/2000) (23/25) (999/1000) 1 0 (1/20) (23907/28415) (47819683/56830000) 1

lemma H1_props : IsWeighting H1 ∧ ContinuousOn H1 (Set.Icc 0 1) ∧ StrictMonoOn H1 (Set.Icc 0 1) :=
  plh_props (c := 1/2000) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma H2_props : IsWeighting H2 ∧ ContinuousOn H2 (Set.Icc 0 1) ∧ StrictMonoOn H2 (Set.Icc 0 1) :=
  plh_props (c := 1/2000) rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def Hm : ℝ → ℝ := fun s => max (H1 s) (H2 s)

lemma H1_67 : H1 (6/7) = 654/875 := by
  unfold H1 plh seg; norm_num [min_def, max_def]
lemma H2_67_le : H2 (6/7) ≤ 654/875 := by
  unfold H2 plh seg; norm_num [min_def, max_def]
lemma H2_2325 : H2 (23/25) = 23907/28415 := by
  unfold H2 plh seg; norm_num [min_def, max_def]
lemma H1_2325_le : H1 (23/25) ≤ 23907/28415 := by
  unfold H1 plh seg; norm_num [min_def, max_def]

lemma Hm_67 : Hm (6/7) = 654/875 := by
  unfold Hm; rw [H1_67]; exact max_eq_left H2_67_le
lemma Hm_2325 : Hm (23/25) = 23907/28415 := by
  unfold Hm; rw [H2_2325]; exact max_eq_right H1_2325_le

lemma Hm_props : IsWeighting Hm ∧ ContinuousOn Hm (Set.Icc 0 1) ∧ StrictMonoOn Hm (Set.Icc 0 1) := by
  obtain ⟨w1, c1, s1⟩ := H1_props
  obtain ⟨w2, c2, s2⟩ := H2_props
  refine ⟨max_isWeighting w1 w2, ContinuousOn.sup c1 c2, fun s hs t ht hst => ?_⟩
  exact max_lt (lt_of_lt_of_le (s1 hs ht hst) (le_max_left _ _)) (lt_of_lt_of_le (s2 hs ht hst) (le_max_right _ _))

lemma gap_Hm : gap u2 Hm X2 = 212386 / 14917875 := by
  have hw := Hm_props.1
  unfold gap
  have e1 : V u2 Hm X2 = (Hm 1 - Hm (11/175 + 6/7)) * u2 0 + (Hm (11/175 + 6/7) - Hm (6/7)) * u2 (8/3)
      + (Hm (6/7) - Hm 0) * u2 8 := by
    unfold X2; exact v3_V X2_vec u2 Hm (by norm_num)
  have hmean : X2.mean = 3688/525 := by unfold X2; rw [v3_mean]; norm_num
  have hu0 : u2 0 = 0 := by unfold u2 max3; norm_num [max_def]
  have hu83 : u2 (8/3) = 13/3 := by unfold u2 max3; norm_num [max_def]
  have hu8 : u2 8 = 17 := by unfold u2 max3; norm_num [max_def]
  have hum : u2 (3688/525) = 6877/525 := by unfold u2 max3; norm_num [max_def]
  rw [e1, hmean, hum, hu0, hu83, hu8, hw.2.1, show (11/175 + 6/7 : ℝ) = 23/25 by norm_num, Hm_2325, Hm_67]
  norm_num

end LPB1

namespace LPB1

lemma u2_utility : IsUtility 0 8 u2 :=
  ⟨(by unfold u2; exact (max3_continuous _ _ _ _).continuousOn), u2_mono.strictMonoOn _⟩

lemma u2_convex : ConvexOn ℝ (Set.Icc (0:ℝ) 8) u2 := by
  unfold u2
  exact (max3_convex 2 1 4 15).subset (Set.subset_univ _) (convex_Icc _ _)

lemma nu_u2 (s : ℝ) : nu u2 0 8 s = u2 (8 * s) / 17 := by
  have h0 : u2 0 = 0 := by unfold u2 max3; norm_num [max_def]
  have h8 : u2 8 = 17 := by unfold u2 max3; norm_num [max_def]
  have : (0:ℝ) + (8 - 0) * s = 8 * s := by ring
  unfold nu; rw [this, h0, h8]; ring

lemma u2_knots : KnotsIn u2 0 8 ({1/8, 7/8} : Finset ℝ) := by
  refine ⟨fun g hg => ?_, fun t ht hnot => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> constructor <;> norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨n1, n2⟩ := hnot
    rcases lt_trichotomy t (1/8) with h | h | h
    · refine ⟨min t (1/8 - t), lt_min ht.1 (by linarith), 8/17, fun s hs => ?_⟩
      have h1 := abs_lt.1 hs
      have d1 : min t (1/8 - t) ≤ t := min_le_left _ _
      have d2 : min t (1/8 - t) ≤ 1/8 - t := min_le_right _ _
      rw [nu_u2, nu_u2, u2_pieces.1 (8 * s) ⟨by linarith, by linarith⟩, u2_pieces.1 (8 * t) ⟨by linarith [ht.1], by linarith⟩]
      ring
    · exact absurd h n1
    rcases lt_trichotomy t (7/8) with h' | h' | h'
    · refine ⟨min (t - 1/8) (7/8 - t), lt_min (by linarith) (by linarith), 16/17, fun s hs => ?_⟩
      have h1 := abs_lt.1 hs
      have d1 : min (t - 1/8) (7/8 - t) ≤ t - 1/8 := min_le_left _ _
      have d2 : min (t - 1/8) (7/8 - t) ≤ 7/8 - t := min_le_right _ _
      rw [nu_u2, nu_u2, u2_pieces.2.1 (8 * s) ⟨by linarith, by linarith⟩, u2_pieces.2.1 (8 * t) ⟨by linarith, by linarith⟩]
      ring
    · exact absurd h' n2
    · refine ⟨min (t - 7/8) (1 - t), lt_min (by linarith) (by linarith [ht.2]), 32/17, fun s hs => ?_⟩
      have h1 := abs_lt.1 hs
      have d1 : min (t - 7/8) (1 - t) ≤ t - 7/8 := min_le_left _ _
      have d2 : min (t - 7/8) (1 - t) ≤ 1 - t := min_le_right _ _
      rw [nu_u2, nu_u2, u2_pieces.2.2 (8 * s) ⟨by linarith, by linarith⟩, u2_pieces.2.2 (8 * t) ⟨by linarith, by linarith [ht.2]⟩]
      ring

lemma phi_of_Mset {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hmem : c ∈ Mset u2 0 8 ({1/8, 7/8} : Finset ℝ) p)
    (hlow : ∀ r ∈ Mset u2 0 8 ({1/8, 7/8} : Finset ℝ) p, c ≤ r) :
    phi (Set.Icc 0 8) u2 p = c := by
  have hL := wcompact_c 0 8 (by norm_num) u2 u2_utility u2_convex _ u2_knots p hp0 hp1
  exact le_antisymm (hL.2 hmem) (hlow _ hL.1)

lemma phi_2125 : phi (Set.Icc 0 8) u2 (21/25) = 21/29 := by
  refine phi_of_Mset (by norm_num) (by norm_num) ?_ ?_
  · unfold Mset
    refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2 ⟨1/8,
      Finset.mem_filter.2 ⟨by simp, by norm_num⟩, ?_⟩))
    rw [nu_u2, nu_u2]
    unfold u2 max3; norm_num [max_def]
  · intro r hr
    unfold Mset at hr
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_singleton] at hr
    rcases hr with rfl | ⟨g, ⟨hg, hgp⟩, rfl⟩ | ⟨g, ⟨hg, hgp⟩, rfl⟩
    · rw [nu_u2]; unfold u2 max3; norm_num [max_def]
    · rcases hg with rfl | rfl
      · rw [nu_u2, nu_u2]; unfold u2 max3; norm_num [max_def]
      · norm_num at hgp
    · rcases hg with rfl | rfl
      · norm_num at hgp
      · rw [nu_u2, nu_u2]; unfold u2 max3; norm_num [max_def]

lemma phi_2225 : phi (Set.Icc 0 8) u2 (22/25) = 143/185 := by
  refine phi_of_Mset (by norm_num) (by norm_num) ?_ ?_
  · unfold Mset
    refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2 ⟨7/8,
      Finset.mem_filter.2 ⟨by simp, by norm_num⟩, ?_⟩))
    rw [nu_u2, nu_u2]
    unfold u2 max3; norm_num [max_def]
  · intro r hr
    unfold Mset at hr
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_singleton] at hr
    rcases hr with rfl | ⟨g, ⟨hg, hgp⟩, rfl⟩ | ⟨g, ⟨hg, hgp⟩, rfl⟩
    · rw [nu_u2]; unfold u2 max3; norm_num [max_def]
    · rcases hg with rfl | rfl
      · rw [nu_u2, nu_u2]; unfold u2 max3; norm_num [max_def]
      · rw [nu_u2, nu_u2]; unfold u2 max3; norm_num [max_def]
    · rcases hg with rfl | rfl
      · norm_num at hgp
      · norm_num at hgp

/-- (iii) every convex minorant `ψ` of `φ_u` on `[0,1]` satisfies `ψ(6/7) ≤ 27981/37555 < h_1(6/7)`. -/
theorem wcts_iii (ψ : ℝ → ℝ) (hψ : ConvexOn ℝ (Set.Icc (0:ℝ) 1) ψ)
    (hle : ∀ p ∈ Set.Icc (0:ℝ) 1, ψ p ≤ phi (Set.Icc 0 8) u2 p) :
    ψ (6/7) ≤ 27981/37555 ∧ 27981/37555 < H1 (6/7) := by
  refine ⟨?_, by rw [H1_67]; norm_num⟩
  have h := hψ.2 (x := 21/25) (y := 22/25) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (show (0:ℝ) ≤ 4/7 by norm_num) (show (0:ℝ) ≤ 3/7 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (4/7:ℝ) * (21/25) + 3/7 * (22/25) = 6/7 by norm_num] at h
  have a := hle (21/25) ⟨by norm_num, by norm_num⟩
  have b := hle (22/25) ⟨by norm_num, by norm_num⟩
  rw [phi_2125] at a
  rw [phi_2225] at b
  nlinarith


lemma X2_InI : X2.InI 0 8 :=
  v3_in X2_vec ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- (ii): `max(h_1,h_2)` is not WRA (unconditional). -/
theorem wcts_not_WRA : ¬ WRA 0 8 u2 Hm := fun H => by
  have := H X2 X2_InI
  rw [gap_Hm] at this
  norm_num at this

/-- (ii), the bound `max(h_1,h_2) ≤ φ_u`, under the hypothesis (i). -/
theorem wcts_ii_le (hW1 : H1 ∈ Wu (Set.Icc 0 8) u2) (hW2 : H2 ∈ Wu (Set.Icc 0 8) u2) :
    ∀ p ∈ Set.Icc (0:ℝ) 1, Hm p ≤ phi (Set.Icc 0 8) u2 p := by
  have hI : IsInterval (Set.Icc (0:ℝ) 8) := IsInterval.Icc (by norm_num)
  have hu : StrictMonoOn u2 (Set.Icc (0:ℝ) 8) := u2_mono.strictMonoOn _
  intro p hp
  exact max_le (Wu_le_phi hI hu hW1 p hp) (Wu_le_phi hI hu hW2 p hp)

/-- (iii), under (i): `h_1 ∈ W_u` and `h_1` is not below any convex minorant of `φ_u`. -/
theorem wcts_iii_cond (hW1 : H1 ∈ Wu (Set.Icc 0 8) u2) (ψ : ℝ → ℝ) (hψ : ConvexOn ℝ (Set.Icc (0:ℝ) 1) ψ)
    (hle : ∀ p ∈ Set.Icc (0:ℝ) 1, ψ p ≤ phi (Set.Icc 0 8) u2 p) :
    ¬ ∀ p ∈ Set.Icc (0:ℝ) 1, H1 p ≤ ψ p := by
  intro h
  have := wcts_iii ψ hψ hle
  have h67 := h (6/7) ⟨by norm_num, by norm_num⟩
  linarith [this.1, this.2]

end LPB1

#print axioms LPB1.H1_props
#print axioms LPB1.H2_props
#print axioms LPB1.Hm_props
#print axioms LPB1.gap_Hm
#print axioms LPB1.wcts_not_WRA
#print axioms LPB1.wcts_iii
#print axioms LPB1.wcts_ii_le
#print axioms LPB1.wcts_iii_cond
