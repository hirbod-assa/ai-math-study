/-
rdu wave 2.  CLAIM rdu:wfam (Theorem, two families of counterexamples for convex three-piece utilities), parts (a) and (b).
(a) u convex PL on I=[0,x_3] with knots 0<x_1<x_2<x_3, u(0)=0, slopes 0<sigma_1<sigma_2<sigma_3, kappa=x_1/x_2.
If phi_u(kappa)=u_1/u_2 and sigma_3 u_2 (x_3-x_1) > sigma_2 x_2 (u_3-u_1) then with z_t=(x_1-t x_3)/(kappa-t) and X_t
taking the values 0,z_t,x_3 with probabilities 1-kappa, kappa-t, t there is t_0 in (0,kappa) such that for all t in (0,t_0):
x_1<z_t<x_2, E X_t = x_1 and V_{phi_u}(X_t) > u(x_1).  In particular the strong form fails for u.
(b) If phi_u(pi)=(u_2-u_1)/(u_3-u_1), pi=(x_2-x_1)/(x_3-x_1), and sigma_2 u_2 (x_3-x_1) > sigma_1 x_2 (u_3-u_1), then with
z_t = x_1(1-pi)/(1-pi-t) and X_t taking 0,z_t,x_3 with probabilities t, 1-pi-t, pi, for small t: x_1<z_t<x_2, E X_t = x_2,
V_{phi_u}(X_t) > u(x_2).
Main theorems: `LPB1.wfam_a`, `LPB1.wfam_a_not_strong`, `LPB1.wfam_b`, `LPB1.wfam_b_not_strong`.
Definitions against the document: `PLdata u 3 c σ`: knots c 0<c 1<c 2<c 3 (0-indexed: the document's x_i is `c i`), slopes
σ 0, σ 1, σ 2 > 0 (the document's sigma_1, sigma_2, sigma_3); the hypotheses are c 0 = 0, u 0 = 0, σ 0<σ 1<σ 2 (so u is convex:
`PLdata.convex3`); `hφ` is phi_u(kappa)=u_1/u_2 (`phi (Icc (c 0) (c 3)) u` as in rduwcex.lean) and
`hmain` of (a) is sigma_3 u_2 (x_3-x_1) > sigma_2 x_2 (u_3-u_1) in 0-indexed form: σ 1 * c 2 * (u (c 3) - u (c 1)) <
σ 2 * u (c 2) * (c 3 - c 1).  X_t is `ofVec 3 (v3 0 z_t (c 3)) (v3 (1-κ) (κ-t) t)` (an `IsVec` is part of the conclusion).
Proof: the linear lower bound phi_u(t) >= t L (`fam_phi_lower`, convexity and slope bounds), the layer form of V (`v3_V`), and
a continuity argument at t=0 (`ContinuousAt.eventually`) replacing the limit.
In (b) the hypotheses are `hφ : phi I u π = (u (c 2) - u (c 1))/(u (c 3) - u (c 1))` and `hmain : σ 0 * c 2 * (u (c 3) - u (c 1)) < σ 1 * u (c 2) * (c 3 - c 1)`; the bound `1 - φ(1-t) ≤ t D` is `fam_phi_upper`.
Differences from the document: the bound t_0 is obtained by a continuity argument, not explicit.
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

/-- A piecewise-linear function with knots `c 0 < ... < c n` and slopes `σ j` on
`[c j, c (j+1)]`. -/
structure PLdata (u : ℝ → ℝ) (n : ℕ) (c σ : ℕ → ℝ) : Prop where
  inc : ∀ j < n, c j < c (j+1)
  slope_pos : ∀ j < n, 0 < σ j
  aff : ∀ j < n, ∀ t ∈ Set.Icc (c j) (c (j+1)), u t = u (c j) + σ j * (t - c j)

namespace PLdata

variable {u : ℝ → ℝ} {n : ℕ} {c σ : ℕ → ℝ}

lemma mono_c (P : PLdata u n c σ) : ∀ i j, i ≤ j → j ≤ n → c i ≤ c j := by
  intro i j hij
  induction hij with
  | refl => intro _; exact le_rfl
  | @step m _ ih =>
    intro h
    exact le_trans (ih (by omega)) (P.inc m (by omega)).le

lemma cont (P : PLdata u n c σ) : ∀ k ≤ n, ContinuousOn u (Set.Icc (c 0) (c k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Set.Icc_self]
    exact continuousOn_singleton _ _
  | succ k ih =>
    intro hk
    have h1 : c 0 ≤ c k := P.mono_c 0 k (Nat.zero_le _) (by omega)
    have h2 : c k ≤ c (k+1) := (P.inc k (by omega)).le
    rw [← Set.Icc_union_Icc_eq_Icc h1 h2]
    refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    have : ContinuousOn (fun t => u (c k) + σ k * (t - c k)) (Set.Icc (c k) (c (k+1))) :=
      (by fun_prop : Continuous _).continuousOn
    exact this.congr (fun t ht => P.aff k (by omega) t ht)

/-- The set of knots. -/
noncomputable def knots (_P : PLdata u n c σ) : Finset ℝ := (Finset.range (n+1)).image c

lemma mem_knots (P : PLdata u n c σ) {j : ℕ} (hj : j ≤ n) : c j ∈ P.knots :=
  Finset.mem_image_of_mem c (Finset.mem_range.2 (by omega))

lemma card_knots (P : PLdata u n c σ) : P.knots.card ≤ n+1 :=
  le_trans Finset.card_image_le (by simp)

/-- Around a non-knot of the interval, `u` is affine. -/
lemma affine_nonknot (P : PLdata u n c σ) {v : ℝ} (hv : v ∈ Set.Icc (c 0) (c n))
    (hk : v ∉ P.knots) : v ∈ Set.Ioo (c 0) (c n) ∧
      ∃ δ > 0, ∃ s, ∀ t, |t| < δ → u (v + t) = u v + s * t := by
  have h0 : c 0 < v := lt_of_le_of_ne hv.1 (fun e => hk (e ▸ P.mem_knots (Nat.zero_le _)))
  have hn : v < c n := lt_of_le_of_ne hv.2 (fun e => hk (e ▸ P.mem_knots le_rfl))
  refine ⟨⟨h0, hn⟩, ?_⟩
  have find : ∀ m ≤ n, v < c m → ∃ j < m, c j < v ∧ v < c (j+1) := by
    intro m
    induction m with
    | zero => intro _ h; exact absurd (lt_trans h0 h) (lt_irrefl _)
    | succ m ih =>
      intro hm h
      rcases lt_trichotomy v (c m) with a | a | a
      · obtain ⟨j, hj, h'⟩ := ih (by omega) a
        exact ⟨j, by omega, h'⟩
      · exact absurd (a ▸ P.mem_knots (by omega)) hk
      · exact ⟨m, by omega, a, h⟩
  obtain ⟨j, hj, a, b⟩ := find n le_rfl hn
  refine ⟨min (v - c j) (c (j+1) - v), lt_min (by linarith) (by linarith), σ j, fun t ht => ?_⟩
  obtain ⟨t1, t2⟩ := lt_min_iff.1 ht
  have b1 := abs_lt.1 t1
  have b2 := abs_lt.1 t2
  rw [P.aff j hj (v + t) ⟨by linarith [b1.1], by linarith [b2.2]⟩, P.aff j hj v ⟨a.le, b.le⟩]
  ring

lemma midCvx_nonknot (P : PLdata u n c σ) {v : ℝ} (hv : v ∈ Set.Icc (c 0) (c n))
    (hk : v ∉ P.knots) : MidCvx u v := by
  obtain ⟨_, δ, hδ, s, h⟩ := P.affine_nonknot hv hk
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [h t ht, sub_eq_add_neg v t, h (-t) (by rwa [abs_neg])]
  linarith

/-- Interior points other than convex kinks: `u` is locally mid-concave. -/
lemma midCcv (P : PLdata u n c σ) {m : ℝ} (hm : m ∈ Set.Ioo (c 0) (c n))
    (hk : ∀ j, 0 < j → j < n → σ (j-1) < σ j → m ≠ c j) : MidCcv u m := by
  by_cases h : m ∈ P.knots
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
    have hj' : j ≤ n := by have := Finset.mem_range.1 hj; omega
    have j0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with e | e
      · subst e; exact absurd hm.1 (lt_irrefl _)
      · exact e
    have jn : j < n := by
      rcases lt_or_eq_of_le hj' with e | e
      · exact e
      · rw [e] at hm; exact absurd hm.2 (lt_irrefl _)
    have hs : σ j ≤ σ (j-1) := not_lt.1 (fun hh => hk j j0 jn hh rfl)
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
    simp only [Nat.add_sub_cancel] at hs
    have l1 := P.inc i (by omega)
    have l2 := P.inc (i+1) jn
    refine ⟨min (c (i+1) - c i) (c (i+1+1) - c (i+1)), lt_min (by linarith) (by linarith), ?_⟩
    have key : ∀ t, 0 ≤ t → t < min (c (i+1) - c i) (c (i+1+1) - c (i+1)) →
        u (c (i+1) + t) + u (c (i+1) - t) ≤ 2 * u (c (i+1)) := by
      intro t t0 ht
      obtain ⟨t1, t2⟩ := lt_min_iff.1 ht
      have e1 := P.aff (i+1) jn (c (i+1) + t) ⟨by linarith, by linarith⟩
      have e2 := P.aff i (by omega) (c (i+1) - t) ⟨by linarith, by linarith⟩
      have e3 := P.aff i (by omega) (c (i+1)) ⟨l1.le, le_rfl⟩
      have := mul_le_mul_of_nonneg_right hs t0
      rw [e1, e2, e3]
      nlinarith
    intro t ht
    rcases le_total 0 t with s | s
    · exact key t s (by rwa [abs_of_nonneg s] at ht)
    · have := key (-t) (by linarith) (by rwa [abs_of_nonpos s] at ht)
      rw [← sub_eq_add_neg, sub_neg_eq_add] at this
      linarith
  · obtain ⟨_, δ, hδ, s, g⟩ := P.affine_nonknot ⟨hm.1.le, hm.2.le⟩ h
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [g t ht, sub_eq_add_neg m t, g (-t) (by rwa [abs_neg])]
    linarith

end PLdata

/-- Moving one block of equal coordinates. -/
lemma one_block {n : ℕ} {a b : ℝ} (p ω x : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hω : ∀ i, 0 ≤ ω i)
    (u : ℝ → ℝ) (hx : x ∈ MonoBox n a b) (v : ℝ) (m1 : ∃ i, x i = v) (i1 : v ∈ Set.Ioo a b)
    (c1 : MidCvx u v) (δ' : ℝ) (hδ' : 0 < δ') (h1 : ∑ i, p i = 1) :
    ∃ d : Fin n → ℝ, x + d ∈ MonoBox n a b ∧ x - d ∈ MonoBox n a b ∧ d ≠ 0 ∧
      (∃ t, |t| < δ' ∧ ∑ i, p i * (x + d) i = ∑ i, p i * x i + t ∧
        ∑ i, p i * (x - d) i = ∑ i, p i * x i - t) ∧
      2 * ∑ i, ω i * u (x i) ≤ ∑ i, ω i * u ((x + d) i) + ∑ i, ω i * u ((x - d) i) := by
  obtain ⟨δ, hδ, hbox⟩ := blocks_move hx {v} (fun z hz => by
    rw [Finset.mem_singleton.1 hz]; exact i1)
  obtain ⟨δ1, hδ1, g1⟩ := c1
  set ε := min δ (min δ1 δ') / 2 with hε
  have h0 : 0 < min δ (min δ1 δ') := lt_min hδ (lt_min hδ1 hδ')
  have hε0 : 0 < ε := by positivity
  have hεδ : ε < δ := by have := min_le_left δ (min δ1 δ'); linarith [hε]
  have hε1 : ε < δ1 := by
    have := le_trans (min_le_right δ (min δ1 δ')) (min_le_left _ _); linarith [hε]
  have hε' : ε < δ' := by
    have := le_trans (min_le_right δ (min δ1 δ')) (min_le_right _ _); linarith [hε]
  have μ0 := bm_pos hp m1
  have μ1 := bm_le_one (x := x) hp h1 v
  set τ : ℝ → ℝ := fun y => if y = v then ε else 0 with hτ
  have τ0 : ∀ y, y ∉ ({v} : Finset ℝ) → τ y = 0 := by
    intro y hy
    rw [Finset.mem_singleton] at hy
    simp only [hτ, if_neg hy]
  have τs : ∀ y, |τ y| < δ := by
    intro y
    simp only [hτ]
    split_ifs
    · rwa [abs_of_pos hε0]
    · simpa using hδ
  have P := hbox τ τ0 τs
  have M := hbox (fun y => -τ y) (fun y hy => by rw [τ0 y hy, neg_zero])
    (fun y => by rw [abs_neg]; exact τs y)
  have hsum : ∑ i, p i * τ (x i) = ε * bm p x v := by
    unfold bm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hτ]
    split_ifs <;> ring
  have eP : x + (fun i => τ (x i)) = fun i => x i + τ (x i) := rfl
  have eM : x - (fun i => τ (x i)) = fun i => x i + -τ (x i) := by
    funext i; simp [sub_eq_add_neg]
  refine ⟨fun i => τ (x i), eP ▸ P, eM ▸ M, ?_, ⟨ε * bm p x v, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := m1
    have := congrFun h i
    simp only [hτ, if_pos hi, Pi.zero_apply] at this
    linarith
  · rw [abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hε0.le μ1) hε'
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hsum]
  · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsum]
  · simp only [Pi.add_apply, Pi.sub_apply]
    refine second_diff_nonneg ω x (fun i => τ (x i)) hω u (fun i => ?_)
    simp only [hτ]
    split_ifs with e1
    · rw [e1]; exact g1 ε (by rwa [abs_of_pos hε0])
    · rw [add_zero, sub_zero]; linarith

/-- **rdu:wPL**: weak risk aversion for a piecewise-linear utility. -/
theorem wPL (u H : ℝ → ℝ) (n : ℕ) (c σ : ℕ → ℝ) (P : PLdata u n c σ) (hw : IsWeighting H) :
    WRA (c 0) (c n) u H ↔
      (∀ X : Lottery, (∀ v ∈ X.supp, v ∈ P.knots) → gap u H X ≤ 0) ∧
      (∀ j, 0 < j → j < n → σ (j-1) < σ j → ∀ z ∈ Set.Icc (c 0) (c n), ∀ X : Lottery,
        (∀ v ∈ X.supp, v ∈ insert z P.knots) → X.mean = c j → V u H X ≤ u (c j)) := by
  have knot_mem : ∀ v ∈ P.knots, v ∈ Set.Icc (c 0) (c n) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    have := Finset.mem_range.1 hj
    exact ⟨P.mono_c 0 j (Nat.zero_le _) (by omega), P.mono_c j n (by omega) le_rfl⟩
  constructor
  · intro h
    refine ⟨fun X hX => h X (fun v hv => knot_mem v (hX v hv)), fun j _ _ _ z hz X hX hm => ?_⟩
    have := h X (fun v hv => by
      rcases Finset.mem_insert.1 (hX v hv) with e | e
      · exact e ▸ hz
      · exact knot_mem v e)
    unfold gap at this
    rw [hm] at this
    linarith
  · rintro ⟨hi, hii⟩ X hX
    obtain ⟨N, x0, p, hp, h1, hm, hmem, hmean, hV⟩ := exists_vecF X
    set a := c 0 with ha
    set b := c n with hb
    have hx0 : x0 ∈ MonoBox N a b := ⟨hm, fun i => hX _ (hmem i)⟩
    have hucont : ContinuousOn u (Set.Icc a b) := P.cont n le_rfl
    have hmean_mem : ∀ y ∈ MonoBox N a b, ∑ i, p i * y i ∈ Set.Icc a b := by
      intro y hy
      constructor
      · calc a = ∑ i, p i * a := by rw [← Finset.sum_mul, h1, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hy.2 i).1 (hp i).le)
      · calc ∑ i, p i * y i ≤ ∑ i, p i * b :=
              Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hy.2 i).2 (hp i).le)
        _ = b := by rw [← Finset.sum_mul, h1, one_mul]
    set ω := rw_ p H with hω'
    have hω : ∀ i, 0 ≤ ω i := rw_nonneg (fun i => (hp i).le) h1 hw
    set G : (Fin N → ℝ) → ℝ := fun y => ∑ i, ω i * u (y i) - u (∑ i, p i * y i) with hG
    have hGc : ContinuousOn G (MonoBox N a b) :=
      (continuousOn_sum_u ω hucont).sub
        (hucont.comp (by fun_prop : Continuous fun y : Fin N → ℝ => ∑ i, p i * y i).continuousOn
          hmean_mem)
    obtain ⟨x, hx, hmax, hext⟩ :=
      exists_extremal_max _ (isCompact_monoBox N a b) ⟨x0, hx0⟩ G hGc
    obtain ⟨Y, hY, _, hYm, hYV⟩ := lot_of x p hp h1 hx.1
    have hg : gap u H X ≤ gap u H Y := by
      have := hmax x0 hx0
      unfold gap
      rw [hYm, hYV, hmean, hV]
      exact this
    refine le_trans hg ?_
    have two : ∀ v1 v2, v1 ≠ v2 → (∃ i, x i = v1) → (∃ i, x i = v2) → v1 ∉ P.knots →
        v2 ∉ P.knots → False := by
      intro v1 v2 ne m1 m2 k1 k2
      have mem : ∀ v, (∃ i, x i = v) → v ∈ Set.Icc a b := by
        rintro v ⟨i, rfl⟩; exact hx.2 i
      obtain ⟨d, A, B, hd, eA, eB, hs⟩ := two_blocks p ω x hp h1 hω u hx v1 v2 ne m1 m2
        (P.affine_nonknot (mem v1 m1) k1).1 (P.affine_nonknot (mem v2 m2) k2).1
        (P.midCvx_nonknot (mem v1 m1) k1) (P.midCvx_nonknot (mem v2 m2) k2)
      refine hd (hext d A B ?_)
      simp only [hG]
      rw [eA, eB]
      linarith
    by_cases hfree : ∃ i, x i ∉ P.knots
    swap
    · refine hi Y (fun v hv => ?_)
      obtain ⟨i, rfl⟩ := hY v hv
      by_contra hc
      exact hfree ⟨i, hc⟩
    obtain ⟨i0, hi0⟩ := hfree
    set z := x i0 with hz
    have hzI : z ∈ Set.Icc a b := hx.2 i0
    have hvals : ∀ v ∈ Y.supp, v ∈ insert z P.knots := by
      intro v hv
      obtain ⟨i, rfl⟩ := hY v hv
      rw [Finset.mem_insert]
      by_cases hk : x i ∈ P.knots
      · exact Or.inr hk
      · refine Or.inl (by_contra (fun ne => ?_))
        exact two (x i) z ne ⟨i, rfl⟩ ⟨i0, rfl⟩ hk hi0
    have hzo := (P.affine_nonknot hzI hi0).1
    set m := ∑ i, p i * x i with hm'
    have hmo : m ∈ Set.Ioo a b := by
      constructor
      · have : ∑ i, p i * a < ∑ i, p i * x i :=
          Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hx.2 i).1 (hp i).le)
            ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left hzo.1 (hp i0)⟩
        rwa [← Finset.sum_mul, h1, one_mul] at this
      · have : ∑ i, p i * x i < ∑ i, p i * b :=
          Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hx.2 i).2 (hp i).le)
            ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left hzo.2 (hp i0)⟩
        rwa [← Finset.sum_mul, h1, one_mul] at this
    by_cases hkink : ∃ j, 0 < j ∧ j < n ∧ σ (j-1) < σ j ∧ m = c j
    · obtain ⟨j, j0, jn, js, ej⟩ := hkink
      have := hii j j0 jn js z hzI Y hvals (by rw [hYm]; exact ej)
      unfold gap
      rw [hYm, ej]
      linarith
    · exfalso
      obtain ⟨δ', hδ', gm⟩ := P.midCcv hmo (fun j j0 jn js e => hkink ⟨j, j0, jn, js, e⟩)
      obtain ⟨d, A, B, hd, ⟨t, ht, eA, eB⟩, hs⟩ := one_block p ω x hp hω u hx z ⟨i0, rfl⟩ hzo
        (P.midCvx_nonknot hzI hi0) δ' hδ' h1
      refine hd (hext d A B ?_)
      have := gm t ht
      simp only [hG]
      rw [eA, eB]
      linarith

/-- **rdu:wPL**, last sentence: it is enough to check values in the knots plus one free point
(at most `n+2` values). -/
theorem wPL_free (u H : ℝ → ℝ) (n : ℕ) (c σ : ℕ → ℝ) (P : PLdata u n c σ) (hw : IsWeighting H) :
    (WRA (c 0) (c n) u H ↔ ∀ z ∈ Set.Icc (c 0) (c n), ∀ X : Lottery,
      (∀ v ∈ X.supp, v ∈ insert z P.knots) → gap u H X ≤ 0) ∧
    (WRA (c 0) (c n) u H ↔ kWRA (n+2) (c 0) (c n) u H) := by
  have knot_mem : ∀ v ∈ P.knots, v ∈ Set.Icc (c 0) (c n) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    have := Finset.mem_range.1 hj
    exact ⟨P.mono_c 0 j (Nat.zero_le _) (by omega), P.mono_c j n (by omega) le_rfl⟩
  have hc0 : c 0 ∈ Set.Icc (c 0) (c n) := knot_mem _ (P.mem_knots (Nat.zero_le _))
  have in_I : ∀ z ∈ Set.Icc (c 0) (c n), ∀ X : Lottery,
      (∀ v ∈ X.supp, v ∈ insert z P.knots) → X.InI (c 0) (c n) := by
    intro z hz X hX v hv
    rcases Finset.mem_insert.1 (hX v hv) with e | e
    · exact e ▸ hz
    · exact knot_mem v e
  have main : (∀ z ∈ Set.Icc (c 0) (c n), ∀ X : Lottery,
      (∀ v ∈ X.supp, v ∈ insert z P.knots) → gap u H X ≤ 0) → WRA (c 0) (c n) u H := by
    intro h
    refine (wPL u H n c σ P hw).2 ⟨fun X hX => h _ hc0 X
      (fun v hv => Finset.mem_insert_of_mem (hX v hv)), fun j _ _ _ z hz X hX hm => ?_⟩
    have := h z hz X hX
    unfold gap at this
    rw [hm] at this
    linarith
  refine ⟨⟨fun h z hz X hX => h X (in_I z hz X hX), main⟩, fun h X hX _ => h X hX, fun h => ?_⟩
  refine main (fun z hz X hX => h X (in_I z hz X hX) ?_)
  refine le_trans (Finset.card_le_card (show X.supp ⊆ insert z P.knots from hX)) ?_
  exact le_trans (Finset.card_insert_le _ _) (by have := P.card_knots; omega)

end LPB1

namespace LPB1

/-- `χ_s(p) = p/(p + s(1-p))`. -/
noncomputable def chi (s p : ℝ) : ℝ := p / (p + s * (1 - p))

namespace PLdata
variable {u : ℝ → ℝ} {n : ℕ} {c σ : ℕ → ℝ}

/-- Slope bounds on a range of pieces `k, ..., l-1`. -/
lemma slope_range (P : PLdata u n c σ) (k : ℕ) (lo hi : ℝ) :
    ∀ l, k ≤ l → l ≤ n → (∀ j, k ≤ j → j < l → lo ≤ σ j ∧ σ j ≤ hi) →
      ∀ s t, c k ≤ s → s ≤ t → t ≤ c l →
        lo * (t - s) ≤ u t - u s ∧ u t - u s ≤ hi * (t - s) := by
  intro l hkl
  induction l, hkl using Nat.le_induction with
  | base =>
    intro _ _ s t hs hst ht
    have : s = t := le_antisymm hst (le_trans ht hs)
    subst this; simp
  | succ l hkl ih =>
    intro hl hb s t hs hst ht
    have hlo := hb l hkl (by omega)
    have cl : c l ≤ c (l+1) := (P.inc l (by omega)).le
    by_cases h1 : t ≤ c l
    · exact ih (by omega) (fun j a b => hb j a (by omega)) s t hs hst h1
    · push Not at h1
      by_cases h2 : c l ≤ s
      · have e1 := P.aff l (by omega) t ⟨h1.le, ht⟩
        have e2 := P.aff l (by omega) s ⟨h2, le_trans hst ht⟩
        rw [e1, e2]
        constructor <;> nlinarith [sub_nonneg.2 hst]
      · push Not at h2
        have A := ih (by omega) (fun j a b => hb j a (by omega)) s (c l) hs h2.le le_rfl
        have e1 := P.aff l (by omega) t ⟨h1.le, ht⟩
        have e2 : u t - u (c l) = σ l * (t - c l) := by rw [e1]; ring
        constructor <;> nlinarith [hlo.1, hlo.2, A.1, A.2]

end PLdata

lemma key_alg {a b' p D s lo hi : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hD : 0 < D) (hlo : 0 < lo)
    (ha : lo * (p * D) ≤ a) (hb : b' ≤ hi * ((1 - p) * D)) (hs : hi ≤ s * lo) (hs0 : 0 < s) :
    p * b' ≤ s * (1 - p) * a := by
  have h1p : 0 < 1 - p := by linarith
  calc p * b' ≤ p * (hi * ((1 - p) * D)) := mul_le_mul_of_nonneg_left hb hp0.le
  _ ≤ p * ((s * lo) * ((1 - p) * D)) := by
      apply mul_le_mul_of_nonneg_left _ hp0.le
      exact mul_le_mul_of_nonneg_right hs (by positivity)
  _ = s * (1 - p) * (lo * (p * D)) := by ring
  _ ≤ s * (1 - p) * a := mul_le_mul_of_nonneg_left ha (by positivity)

lemma chi_le_Rr {u : ℝ → ℝ} {y x p s : ℝ} (hux : u y < u x) (hs : 0 < s) (p0 : 0 < p) (p1 : p < 1)
    (key : p * (u x - u (y + p * (x - y))) ≤ s * (1 - p) * (u (y + p * (x - y)) - u y)) :
    chi s p ≤ Rr u y x p := by
  have hd : 0 < p + s * (1 - p) := by nlinarith
  unfold chi Rr
  rw [div_le_div_iff₀ hd (sub_pos.2 hux)]
  nlinarith

/-- Exact value at a window around a kink. -/
lemma Rr_window {u : ℝ → ℝ} {c1 σa σb ε p : ℝ} (hε : 0 < ε) (p0 : 0 < p) (p1 : p < 1)
    (ha : u (c1 - ε * p) = u c1 - σa * (ε * p)) (hb : u (c1 + ε * (1 - p)) = u c1 + σb * (ε * (1 - p)))
    (hσa : 0 < σa) (hσb : 0 < σb) :
    Rr u (c1 - ε * p) (c1 + ε * (1 - p)) p = chi (σb / σa) p := by
  unfold Rr chi
  have e : c1 - ε * p + p * (c1 + ε * (1 - p) - (c1 - ε * p)) = c1 := by ring
  rw [e, ha, hb]
  have h1p : 0 < 1 - p := by linarith
  have hq : 0 < p + σb / σa * (1 - p) := by have := div_pos hσb hσa; nlinarith
  have e1 : u c1 - (u c1 - σa * (ε * p)) = σa * (ε * p) := by ring
  have e2 : u c1 + σb * (ε * (1 - p)) - (u c1 - σa * (ε * p)) = ε * (σa * p + σb * (1 - p)) := by ring
  have hd : 0 < ε * (σa * p + σb * (1 - p)) := by
    have : 0 < σa * p + σb * (1 - p) := by nlinarith [mul_pos hσa p0, mul_pos hσb h1p]
    positivity
  rw [e1, e2, div_eq_div_iff hd.ne' hq.ne']
  field_simp

lemma chi_convex {s : ℝ} (hs : 1 ≤ s) : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (chi s) := by
  have hpos : ∀ p ∈ Set.Icc (0:ℝ) 1, 0 < s - (s - 1) * p := fun p hp => by nlinarith [hp.1, hp.2]
  have e : ∀ p ∈ Set.Icc (0:ℝ) 1, p + s * (1 - p) = s - (s - 1) * p := fun p _ => by ring
  refine ⟨convex_Icc 0 1, fun p hp q hq a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  set r := a * p + (1 - a) * q with hr
  have hrm : r ∈ Set.Icc (0:ℝ) 1 := (convex_Icc (0:ℝ) 1) hp hq ha hb (by ring)
  have dp := hpos p hp
  have dq := hpos q hq
  have dr := hpos r hrm
  have dr' : s - (s - 1) * r = a * (s - (s - 1) * p) + (1 - a) * (s - (s - 1) * q) := by rw [hr]; ring
  unfold chi
  rw [e p hp, e q hq, e r hrm, dr']
  have hDr : 0 < a * (s - (s - 1) * p) + (1 - a) * (s - (s - 1) * q) := by rw [← dr']; exact dr
  rw [mul_div_assoc', mul_div_assoc' (1 - a), div_add_div _ _ dp.ne' dq.ne',
    div_le_div_iff₀ hDr (mul_pos dp dq)]
  have h0 : 0 ≤ a * (1 - a) * s * ((s - 1) * (p - q) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha hb) (by linarith)) (mul_nonneg (by linarith) (sq_nonneg _))
  rw [hr]
  nlinarith [h0]

namespace PLdata
variable {u : ℝ → ℝ} {n : ℕ} {c σ : ℕ → ℝ}

lemma strictMonoOn (P : PLdata u n c σ) : StrictMonoOn u (Set.Icc (c 0) (c n)) := by
  have main : ∀ l, l ≤ n → ∀ s t, c 0 ≤ s → s < t → t ≤ c l → u s < u t := by
    intro l
    induction l with
    | zero => intro _ s t hs hst ht; exact absurd (lt_of_le_of_lt hs hst) (not_lt.2 ht)
    | succ l ih =>
      intro hl s t hs hst ht
      have cl : c l ≤ c (l+1) := (P.inc l (by omega)).le
      have hσ := P.slope_pos l (by omega)
      by_cases h1 : t ≤ c l
      · exact ih (by omega) s t hs hst h1
      · push Not at h1
        by_cases h2 : c l ≤ s
        · have e1 := P.aff l (by omega) t ⟨h1.le, ht⟩
          have e2 := P.aff l (by omega) s ⟨h2, le_trans hst.le ht⟩
          rw [e1, e2]; nlinarith
        · push Not at h2
          have A := ih (by omega) s (c l) hs h2 le_rfl
          have e1 := P.aff l (by omega) t ⟨h1.le, ht⟩
          have : 0 ≤ σ l * (t - c l) := mul_nonneg hσ.le (by linarith)
          nlinarith
  intro s hs t ht hst
  exact main n le_rfl s t hs.1 hst ht.2

/-- A window around the interior knot `c j` realises `χ_{σ_j/σ_{j-1}}`. -/
lemma window (P : PLdata u n c σ) {j : ℕ} (hj0 : 0 < j) (hjn : j < n) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    ∃ y ∈ Set.Icc (c 0) (c n), ∃ x ∈ Set.Icc (c 0) (c n), y < x ∧
      Rr u y x p = chi (σ j / σ (j-1)) p := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have l1 := P.inc i (by omega)
  have l2 := P.inc (i+1) hjn
  set ε := min (c (i+1) - c i) (c (i+1+1) - c (i+1)) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ c (i+1) - c i := min_le_left _ _
  have hε2 : ε ≤ c (i+1+1) - c (i+1) := min_le_right _ _
  have hp' : ε * p ≤ ε := mul_le_of_le_one_right hε0.le p1.le
  have hq' : ε * (1 - p) ≤ ε := mul_le_of_le_one_right hε0.le (by linarith)
  have m0 := P.mono_c 0 i (Nat.zero_le _) (by omega)
  have m2 := P.mono_c (i+1+1) n (by omega) le_rfl
  have ya : c (i+1) - ε * p ∈ Set.Icc (c i) (c (i+1)) := ⟨by nlinarith, by nlinarith [mul_pos hε0 p0]⟩
  have xb : c (i+1) + ε * (1 - p) ∈ Set.Icc (c (i+1)) (c (i+1+1)) :=
    ⟨by nlinarith [mul_pos hε0 (sub_pos.2 p1)], by nlinarith⟩
  have ea := P.aff i (by omega) _ ya
  have ea' := P.aff i (by omega) (c (i+1)) ⟨l1.le, le_rfl⟩
  have eb := P.aff (i+1) hjn _ xb
  refine ⟨c (i+1) - ε * p, ⟨le_trans m0 ya.1, le_trans ya.2 (P.mono_c (i+1) n (by omega) le_rfl)⟩,
    c (i+1) + ε * (1 - p), ⟨le_trans (P.mono_c 0 (i+1) (Nat.zero_le _) (by omega)) xb.1,
      le_trans xb.2 m2⟩, by nlinarith [mul_pos hε0 p0, mul_pos hε0 (sub_pos.2 p1)], ?_⟩
  refine Rr_window hε0 p0 p1 ?_ ?_ (P.slope_pos i (by omega)) (P.slope_pos (i+1) hjn)
  · rw [ea]; nlinarith
  · rw [eb]; ring

end PLdata

lemma phi_eq_chi {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} {s p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlow : ∀ y ∈ I, ∀ x ∈ I, y < x → chi s p ≤ Rr u y x p)
    (hex : ∃ y ∈ I, ∃ x ∈ I, y < x ∧ Rr u y x p = chi s p) (hu : StrictMonoOn u I) :
    phi I u p = chi s p := by
  apply le_antisymm
  · obtain ⟨y, hy, x, hx, hyx, e⟩ := hex
    rw [← e]; exact phi_le_Rr hI.1 hu hy hx hyx hp0 hp1
  · exact le_phi hI hp0 hp1 hlow

lemma phi_convex_of_chi {I : Set ℝ} (hI : IsInterval I) {u : ℝ → ℝ} {s : ℝ} (hs : 1 ≤ s)
    (h : ∀ p, 0 < p → p < 1 → phi I u p = chi s p) : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (phi I u) := by
  refine (chi_convex hs).congr (fun p hp => ?_)
  symm
  rcases eq_or_lt_of_le hp.1 with e | p0
  · rw [← e]; simp [chi]
  rcases eq_or_lt_of_le hp.2 with e | p1
  · rw [e]; simp [chi]
  · exact h p p0 p1

lemma chi_one (p : ℝ) : chi 1 p = p := by unfold chi; simp

section pieces
variable {u : ℝ → ℝ} {c σ : ℕ → ℝ}

/-- Common closing step: from slope bounds to `χ_s(p) ≤ R`. -/
lemma chi_le_of_bounds {I : Set ℝ} (hu : StrictMonoOn u I) {y x p s lo hi : ℝ} (hy : y ∈ I) (hx : x ∈ I)
    (hyx : y < x) (p0 : 0 < p) (p1 : p < 1) (hlo : 0 < lo) (hs0 : 0 < s) (hs : hi ≤ s * lo)
    (ha : lo * (y + p * (x - y) - y) ≤ u (y + p * (x - y)) - u y)
    (hb : u x - u (y + p * (x - y)) ≤ hi * (x - (y + p * (x - y)))) : chi s p ≤ Rr u y x p := by
  have hD : 0 < x - y := sub_pos.2 hyx
  refine chi_le_Rr (hu hy hx hyx) hs0 p0 p1 ?_
  have e1 : y + p * (x - y) - y = p * (x - y) := by ring
  have e2 : x - (y + p * (x - y)) = (1 - p) * (x - y) := by ring
  rw [e1] at ha; rw [e2] at hb
  exact key_alg p0 p1 hD hlo ha hb hs hs0

end pieces

/-- Mean point lies between. -/
lemma mid_bounds {y x p : ℝ} (hyx : y < x) (p0 : 0 < p) (p1 : p < 1) :
    y ≤ y + p * (x - y) ∧ y + p * (x - y) ≤ x := ⟨by nlinarith, by nlinarith⟩


/-- **rdu:wpieces (a)** -/
theorem wpieces_a {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 2 c σ) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    (σ 1 ≤ σ 0 → phi (Set.Icc (c 0) (c 2)) u p = p) ∧
    (σ 0 < σ 1 → phi (Set.Icc (c 0) (c 2)) u p = chi (σ 1 / σ 0) p) := by
  have hI : IsInterval (Set.Icc (c 0) (c 2)) :=
    IsInterval.Icc (lt_of_lt_of_le (P.inc 0 (by omega)) (P.mono_c 1 2 (by omega) le_rfl))
  have hu := P.strictMonoOn
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · suffices hh : phi (Set.Icc (c 0) (c 2)) u p = chi 1 p by rwa [chi_one] at hh
    refine phi_eq_chi hI p0 p1 (fun y hy x hx hyx => ?_) ?_ hu
    · obtain ⟨hmy, hmx⟩ := mid_bounds hyx p0 p1
      set m := y + p * (x - y) with hm
      rcases le_total m (c 1) with h | h
      · have A := P.slope_range 0 (σ 0) (σ 0) 1 (by omega) (by omega) (fun j a b => by
          interval_cases j; exact ⟨le_rfl, le_rfl⟩) y m hy.1 hmy h
        have B := P.slope_range 0 0 (σ 0) 2 (by omega) (by omega) (fun j a b => by
          interval_cases j <;> constructor <;> linarith) m x (le_trans hy.1 hmy) hmx hx.2
        exact chi_le_of_bounds hu hy hx hyx p0 p1 s0 one_pos (by linarith) A.1 B.2
      · have A := P.slope_range 0 (σ 1) (σ 0) 2 (by omega) (by omega) (fun j a b => by
          interval_cases j <;> constructor <;> linarith) y m hy.1 hmy (le_trans hmx hx.2)
        have B := P.slope_range 1 (σ 1) (σ 1) 2 (by omega) (by omega) (fun j a b => by
          interval_cases j; exact ⟨le_rfl, le_rfl⟩) m x h hmx hx.2
        exact chi_le_of_bounds hu hy hx hyx p0 p1 s1 one_pos (by linarith) A.1 B.2
    · refine ⟨c 0, ⟨le_rfl, P.mono_c 0 2 (by omega) le_rfl⟩, c 1, ⟨P.mono_c 0 1 (by omega) (by omega),
        P.mono_c 1 2 (by omega) le_rfl⟩, c01, ?_⟩
      rw [chi_one]
      unfold Rr
      have m1 : c 0 + p * (c 1 - c 0) ∈ Set.Icc (c 0) (c 1) := ⟨by nlinarith, by nlinarith⟩
      rw [P.aff 0 (by omega) _ m1, P.aff 0 (by omega) (c 1) ⟨c01.le, le_rfl⟩]
      have : 0 < σ 0 * (c 1 - c 0) := mul_pos s0 (by linarith)
      field_simp
      ring
  · refine phi_eq_chi hI p0 p1 (fun y hy x hx hyx => ?_) (by simpa using P.window (j := 1) (by omega) (by omega) p0 p1) hu
    obtain ⟨hmy, hmx⟩ := mid_bounds hyx p0 p1
    have hs : 0 < σ 1 / σ 0 := div_pos s1 s0
    have A := P.slope_range 0 (σ 0) (σ 1) 2 (by omega) (by omega) (fun j a b => by
      interval_cases j <;> constructor <;> linarith) y (y + p * (x - y)) hy.1 hmy (le_trans hmx hx.2)
    have B := P.slope_range 0 (σ 0) (σ 1) 2 (by omega) (by omega) (fun j a b => by
      interval_cases j <;> constructor <;> linarith) (y + p * (x - y)) x (le_trans hy.1 hmy) hmx hx.2
    exact chi_le_of_bounds hu hy hx hyx p0 p1 s0 hs (by rw [div_mul_cancel₀ _ s0.ne']) A.1 B.2

/-- **rdu:wpieces (b)** -/
theorem wpieces_b {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) :
    (σ 0 < σ 1 → σ 2 < σ 1 → phi (Set.Icc (c 0) (c 3)) u p = chi (σ 1 / σ 0) p) ∧
    (σ 1 < σ 0 → σ 1 < σ 2 → phi (Set.Icc (c 0) (c 3)) u p = chi (σ 2 / σ 1) p) := by
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) :=
    IsInterval.Icc (lt_of_lt_of_le c01 (P.mono_c 1 3 (by omega) le_rfl))
  have hu := P.strictMonoOn
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  have s2 := P.slope_pos 2 (by omega)
  refine ⟨fun l0 l2 => ?_, fun n0 n2 => ?_⟩
  · refine phi_eq_chi hI p0 p1 (fun y hy x hx hyx => ?_) (by simpa using P.window (j := 1) (by omega) (by omega) p0 p1) hu
    obtain ⟨hmy, hmx⟩ := mid_bounds hyx p0 p1
    set m := y + p * (x - y) with hm
    have hs : 0 < σ 1 / σ 0 := div_pos s1 s0
    have hge : 1 ≤ σ 1 / σ 0 := by rw [le_div_iff₀ s0]; linarith
    have hB : u x - u m ≤ σ 1 * (x - m) := (P.slope_range 0 0 (σ 1) 3 (by omega) (by omega) (fun j a b => by
      interval_cases j <;> constructor <;> linarith) m x (le_trans hy.1 hmy) hmx hx.2).2
    rcases le_total m (c 2) with h | h
    · have A := P.slope_range 0 (σ 0) (σ 1) 2 (by omega) (by omega) (fun j a b => by
        interval_cases j <;> constructor <;> linarith) y m hy.1 hmy h
      exact chi_le_of_bounds hu hy hx hyx p0 p1 s0 hs (by rw [div_mul_cancel₀ _ s0.ne']) A.1 hB
    · have B := P.slope_range 2 (σ 2) (σ 2) 3 (by omega) (by omega) (fun j a b => by
        interval_cases j; exact ⟨le_rfl, le_rfl⟩) m x h hmx hx.2
      have A := P.slope_range 0 (min (σ 0) (σ 2)) (σ 1) 3 (by omega) (by omega) (fun j a b => by
        interval_cases j
        · exact ⟨min_le_left _ _, by linarith⟩
        · exact ⟨le_trans (min_le_left _ _) l0.le, le_rfl⟩
        · exact ⟨min_le_right _ _, by linarith⟩) y m hy.1 hmy (le_trans hmx hx.2)
      have hmin : 0 < min (σ 0) (σ 2) := lt_min s0 s2
      refine chi_le_of_bounds (hi := σ 2) hu hy hx hyx p0 p1 hmin hs ?_ A.1 B.2
      rcases min_cases (σ 0) (σ 2) with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e, div_mul_cancel₀ _ s0.ne']; linarith
      · rw [e]; nlinarith
  · refine phi_eq_chi hI p0 p1 (fun y hy x hx hyx => ?_) (by simpa using P.window (j := 2) (by omega) (by omega) p0 p1) hu
    obtain ⟨hmy, hmx⟩ := mid_bounds hyx p0 p1
    set m := y + p * (x - y) with hm
    have hs : 0 < σ 2 / σ 1 := div_pos s2 s1
    have hge : 1 ≤ σ 2 / σ 1 := by rw [le_div_iff₀ s1]; linarith
    rcases le_total m (c 1) with h | h
    · have A := P.slope_range 0 (σ 0) (σ 0) 1 (by omega) (by omega) (fun j a b => by
        interval_cases j; exact ⟨le_rfl, le_rfl⟩) y m hy.1 hmy h
      have B := P.slope_range 0 0 (max (σ 0) (σ 2)) 3 (by omega) (by omega) (fun j a b => by
        interval_cases j
        · exact ⟨s0.le, le_max_left _ _⟩
        · exact ⟨s1.le, le_trans n0.le (le_max_left _ _)⟩
        · exact ⟨s2.le, le_max_right _ _⟩) m x (le_trans hy.1 hmy) hmx hx.2
      refine chi_le_of_bounds hu hy hx hyx p0 p1 s0 hs ?_ A.1 B.2
      rcases max_cases (σ 0) (σ 2) with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e]; nlinarith
      · rw [e, div_mul_eq_mul_div, le_div_iff₀ s1]; nlinarith
    · have B := P.slope_range 1 (σ 1) (σ 2) 3 (by omega) (by omega) (fun j a b => by
        interval_cases j <;> constructor <;> linarith) m x h hmx hx.2
      have A := P.slope_range 0 (σ 1) (max (σ 0) (σ 2)) 3 (by omega) (by omega) (fun j a b => by
        interval_cases j
        · exact ⟨n0.le, le_max_left _ _⟩
        · exact ⟨le_rfl, le_trans n0.le (le_max_left _ _)⟩
        · exact ⟨n2.le, le_max_right _ _⟩) y m hy.1 hmy (le_trans hmx hx.2)
      exact chi_le_of_bounds hu hy hx hyx p0 p1 s1 hs (by rw [div_mul_cancel₀ _ s1.ne']) A.1 B.2

/-- In all the cases of rdu:wpieces `φ_u` is convex on `[0,1]`. -/
theorem wpieces_convex_a {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 2 c σ) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (phi (Set.Icc (c 0) (c 2)) u) := by
  have hI : IsInterval (Set.Icc (c 0) (c 2)) :=
    IsInterval.Icc (lt_of_lt_of_le (P.inc 0 (by omega)) (P.mono_c 1 2 (by omega) le_rfl))
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  rcases le_or_gt (σ 1) (σ 0) with h | h
  · exact phi_convex_of_chi hI (s := 1) le_rfl (fun p p0 p1 => by
      rw [chi_one]; exact (wpieces_a P p0 p1).1 h)
  · exact phi_convex_of_chi hI (s := σ 1 / σ 0) (by rw [le_div_iff₀ s0]; linarith) (fun p p0 p1 =>
      (wpieces_a P p0 p1).2 h)

theorem wpieces_convex_b {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (h : (σ 0 < σ 1 ∧ σ 2 < σ 1) ∨ (σ 1 < σ 0 ∧ σ 1 < σ 2)) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) (phi (Set.Icc (c 0) (c 3)) u) := by
  have c01 := P.inc 0 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) :=
    IsInterval.Icc (lt_of_lt_of_le c01 (P.mono_c 1 3 (by omega) le_rfl))
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  have s2 := P.slope_pos 2 (by omega)
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact phi_convex_of_chi hI (s := σ 1 / σ 0) (by rw [le_div_iff₀ s0]; linarith) (fun p p0 p1 =>
      (wpieces_b P p0 p1).1 a b)
  · exact phi_convex_of_chi hI (s := σ 2 / σ 1) (by rw [le_div_iff₀ s1]; linarith) (fun p p0 p1 =>
      (wpieces_b P p0 p1).2 a b)

end LPB1

namespace LPB1

lemma affine_convexOn {s : Set ℝ} (hs : Convex ℝ s) (α β : ℝ) :
    ConvexOn ℝ s (fun t : ℝ => α + β * t) := by
  refine ⟨hs, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
  have : b = 1 - a := by linarith
  subst this
  simp only [smul_eq_mul]; ring

namespace PLdata
variable {u : ℝ → ℝ} {c σ : ℕ → ℝ}

lemma convex3 (P : PLdata u 3 c σ) (h01 : σ 0 ≤ σ 1) (h12 : σ 1 ≤ σ 2) :
    ConvexOn ℝ (Set.Icc (c 0) (c 3)) u := by
  have a0 := P.aff 0 (by omega)
  have a1 := P.aff 1 (by omega)
  have a2 := P.aff 2 (by omega)
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have e1 : u (c 1) = u (c 0) + σ 0 * (c 1 - c 0) := a0 (c 1) ⟨c01.le, le_rfl⟩
  have e2 : u (c 2) = u (c 1) + σ 1 * (c 2 - c 1) := a1 (c 2) ⟨c12.le, le_rfl⟩
  have key : ∀ t ∈ Set.Icc (c 0) (c 3), u t = max (u (c 0) + σ 0 * (t - c 0))
      (max (u (c 1) + σ 1 * (t - c 1)) (u (c 2) + σ 2 * (t - c 2))) := by
    intro t ht
    rcases le_total t (c 1) with h | h
    · rw [a0 t ⟨ht.1, h⟩]
      have i1 : u (c 1) + σ 1 * (t - c 1) ≤ u (c 0) + σ 0 * (t - c 0) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 h)]
      have i2 : u (c 2) + σ 2 * (t - c 2) ≤ u (c 0) + σ 0 * (t - c 0) := by
        nlinarith [mul_nonneg (sub_nonneg.2 (le_trans h01 h12)) (sub_nonneg.2 h),
          mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 c12.le)]
      rw [max_eq_left (max_le i1 i2)]
    rcases le_total t (c 2) with h' | h'
    · rw [a1 t ⟨h, h'⟩]
      have i0 : u (c 0) + σ 0 * (t - c 0) ≤ u (c 1) + σ 1 * (t - c 1) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 h)]
      have i2 : u (c 2) + σ 2 * (t - c 2) ≤ u (c 1) + σ 1 * (t - c 1) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 h')]
      rw [max_eq_left i2, max_eq_right i0]
    · rw [a2 t ⟨h', ht.2⟩]
      have i1 : u (c 1) + σ 1 * (t - c 1) ≤ u (c 2) + σ 2 * (t - c 2) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 h')]
      have i0 : u (c 0) + σ 0 * (t - c 0) ≤ u (c 1) + σ 1 * (t - c 1) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h01) (sub_nonneg.2 h)]
      rw [max_eq_right i1, max_eq_right (le_trans i0 i1)]
  have hs : Convex ℝ (Set.Icc (c 0) (c 3)) := convex_Icc _ _
  have hF : ConvexOn ℝ (Set.Icc (c 0) (c 3)) (fun t => max (u (c 0) + σ 0 * (t - c 0))
      (max (u (c 1) + σ 1 * (t - c 1)) (u (c 2) + σ 2 * (t - c 2)))) := by
    have f0 : ConvexOn ℝ (Set.Icc (c 0) (c 3)) (fun t => u (c 0) + σ 0 * (t - c 0)) := by
      have := affine_convexOn hs (u (c 0) - σ 0 * c 0) (σ 0)
      refine this.congr (fun t _ => ?_); ring
    have f1 : ConvexOn ℝ (Set.Icc (c 0) (c 3)) (fun t => u (c 1) + σ 1 * (t - c 1)) := by
      have := affine_convexOn hs (u (c 1) - σ 1 * c 1) (σ 1)
      refine this.congr (fun t _ => ?_); ring
    have f2 : ConvexOn ℝ (Set.Icc (c 0) (c 3)) (fun t => u (c 2) + σ 2 * (t - c 2)) := by
      have := affine_convexOn hs (u (c 2) - σ 2 * c 2) (σ 2)
      refine this.congr (fun t _ => ?_); ring
    exact f0.sup (f1.sup f2)
  exact hF.congr (fun t ht => (key t ht).symm)

end PLdata

/-- Chord slope bound for a convex function: `ch(y,x) ≤ ch(a,b)` for `y ≤ a`, `x ≤ b`. -/
lemma chord_le {u : ℝ → ℝ} {s : Set ℝ} (hc : ConvexOn ℝ s u) {y x a b : ℝ} (hy : y ∈ s) (hx : x ∈ s)
    (ha : a ∈ s) (hb : b ∈ s) (hyx : y < x) (hya : y ≤ a) (hxb : x ≤ b) (hab : a < b) :
    (u x - u y) / (x - y) ≤ (u b - u a) / (b - a) := by
  have h1 := hc.secant_mono hy hx hb (ne_of_gt hyx) (ne_of_gt (lt_of_lt_of_le hyx hxb)) hxb
  have h2 := hc.secant_mono hb hy ha (ne_of_lt (lt_of_lt_of_le hyx hxb)) (ne_of_lt hab) hya
  have e : ∀ f g p q : ℝ, (f - g) / (p - q) = (g - f) / (q - p) := fun f g p q => by
    rw [← neg_sub g f, ← neg_sub q p, neg_div_neg_eq]
  have h3 : (u b - u y) / (b - y) = (u y - u b) / (y - b) := e _ _ _ _
  have h4 : (u a - u b) / (a - b) = (u b - u a) / (b - a) := e _ _ _ _
  linarith [h1, h2, h3, h4]


/-- The linear lower bound `φ_u(t) ≥ t L` of rdu:wfam(a). -/
lemma fam_phi_lower {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (h01 : σ 0 < σ 1) (h12 : σ 1 < σ 2)
    {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    t * min (σ 0 * (c 3 - c 1) / (u (c 3) - u (c 1))) (σ 1 / σ 2) ≤ phi (Set.Icc (c 0) (c 3)) u t := by
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  have s2 := P.slope_pos 2 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) := IsInterval.Icc (lt_trans (lt_trans c01 c12) c23)
  have hu := P.strictMonoOn
  have hconv := P.convex3 h01.le h12.le
  have m1 : c 1 ∈ Set.Icc (c 0) (c 3) := ⟨c01.le, by linarith⟩
  have m3 : c 3 ∈ Set.Icc (c 0) (c 3) := ⟨by linarith, le_rfl⟩
  have d31 : 0 < u (c 3) - u (c 1) := sub_pos.2 (hu m1 m3 (by linarith))
  set L1 := σ 0 * (c 3 - c 1) / (u (c 3) - u (c 1)) with hL1def
  set L := min L1 (σ 1 / σ 2) with hLdef
  have hL1pos : 0 < L1 := div_pos (mul_pos s0 (by linarith)) d31
  have hL0 : 0 < L := lt_min hL1pos (div_pos s1 s2)
  have hLle1 : L ≤ σ 1 / σ 2 := min_le_right _ _
  have hLle2 : L ≤ L1 := min_le_left _ _
  have hL1 : L ≤ 1 := le_trans hLle1 (by rw [div_le_one s2]; linarith)
  refine le_phi hI t0 t1 (fun y hy x hx hyx => ?_)
  obtain ⟨hmy, hmx⟩ := mid_bounds hyx t0 t1
  set m := y + t * (x - y) with hm
  have hD : 0 < x - y := sub_pos.2 hyx
  have hden : 0 < u x - u y := sub_pos.2 (hu hy hx hyx)
  have em : m - y = t * (x - y) := by rw [hm]; ring
  unfold Rr
  rw [← hm, le_div_iff₀ hden]
  rcases lt_or_ge y (c 1) with hy1 | hy1
  · have A := P.slope_range 0 (σ 0) (σ 2) 3 (by omega) (by omega) (fun j _ _ => by
      interval_cases j <;> constructor <;> linarith) y m hy.1 hmy (le_trans hmx hx.2)
    have hch := chord_le hconv hy hx m1 m3 hyx hy1.le hx.2 (by linarith)
    have h4 : u x - u y ≤ (u (c 3) - u (c 1)) / (c 3 - c 1) * (x - y) := by
      have := (div_le_iff₀ hD).1 hch; linarith
    have h5 : L1 * (u x - u y) ≤ σ 0 * (x - y) := by
      calc L1 * (u x - u y) ≤ L1 * ((u (c 3) - u (c 1)) / (c 3 - c 1) * (x - y)) :=
            mul_le_mul_of_nonneg_left h4 hL1pos.le
      _ = σ 0 * (x - y) := by
            rw [hL1def]
            have : c 3 - c 1 ≠ 0 := by linarith
            field_simp
    calc t * L * (u x - u y) ≤ t * L1 * (u x - u y) := by
          apply mul_le_mul_of_nonneg_right _ hden.le
          exact mul_le_mul_of_nonneg_left hLle2 t0.le
    _ = t * (L1 * (u x - u y)) := by ring
    _ ≤ t * (σ 0 * (x - y)) := mul_le_mul_of_nonneg_left h5 t0.le
    _ = σ 0 * (m - y) := by rw [em]; ring
    _ ≤ u m - u y := A.1
  · rcases lt_or_ge y (c 2) with hy2 | hy2
    · have A := P.slope_range 1 (σ 1) (σ 2) 3 (by omega) (by omega) (fun j _ _ => by
        interval_cases j <;> constructor <;> linarith) y m hy1 hmy (le_trans hmx hx.2)
      have B := P.slope_range 0 0 (σ 2) 3 (by omega) (by omega) (fun j _ _ => by
        interval_cases j <;> constructor <;> linarith) y x hy.1 hyx.le hx.2
      calc t * L * (u x - u y) ≤ t * (σ 1 / σ 2) * (u x - u y) := by
            apply mul_le_mul_of_nonneg_right _ hden.le
            exact mul_le_mul_of_nonneg_left hLle1 t0.le
      _ ≤ t * (σ 1 / σ 2) * (σ 2 * (x - y)) :=
            mul_le_mul_of_nonneg_left B.2 (by positivity)
      _ = σ 1 * (t * (x - y)) := by field_simp
      _ = σ 1 * (m - y) := by rw [em]
      _ ≤ u m - u y := A.1
    · have A := P.slope_range 2 (σ 2) (σ 2) 3 (by omega) (by omega) (fun j _ b => by
        have : j = 2 := by omega
        subst this; exact ⟨le_rfl, le_rfl⟩) y m hy2 hmy (le_trans hmx hx.2)
      have B := P.slope_range 2 (σ 2) (σ 2) 3 (by omega) (by omega) (fun j _ b => by
        have : j = 2 := by omega
        subst this; exact ⟨le_rfl, le_rfl⟩) y x hy2 hyx.le hx.2
      calc t * L * (u x - u y) ≤ t * 1 * (u x - u y) := by
            apply mul_le_mul_of_nonneg_right _ hden.le
            exact mul_le_mul_of_nonneg_left hL1 t0.le
      _ ≤ t * (σ 2 * (x - y)) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left B.2 t0.le
      _ = σ 2 * (m - y) := by rw [em]; ring
      _ ≤ u m - u y := A.1

end LPB1

namespace LPB1

set_option maxHeartbeats 2000000 in
theorem wfam_a {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (hc0 : c 0 = 0) (hu0 : u 0 = 0)
    (h01 : σ 0 < σ 1) (h12 : σ 1 < σ 2)
    (hφ : phi (Set.Icc (c 0) (c 3)) u (c 1 / c 2) = u (c 1) / u (c 2))
    (hmain : σ 1 * c 2 * (u (c 3) - u (c 1)) < σ 2 * u (c 2) * (c 3 - c 1)) :
    ∃ t0 : ℝ, 0 < t0 ∧ t0 < c 1 / c 2 ∧ ∀ t : ℝ, 0 < t → t < t0 →
      ∃ hv : IsVec 3 (v3 0 ((c 1 - t * c 3) / (c 1 / c 2 - t)) (c 3))
          (v3 (1 - c 1 / c 2) (c 1 / c 2 - t) t),
        c 1 < (c 1 - t * c 3) / (c 1 / c 2 - t) ∧ (c 1 - t * c 3) / (c 1 / c 2 - t) < c 2 ∧
        (ofVec 3 _ _ hv).mean = c 1 ∧
        u (c 1) < V u (phi (Set.Icc (c 0) (c 3)) u) (ofVec 3 _ _ hv) := by
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  have s2 := P.slope_pos 2 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) := IsInterval.Icc (lt_trans (lt_trans c01 c12) c23)
  have hu := P.strictMonoOn
  set x1 := c 1 with hx1
  set x2 := c 2 with hx2
  set x3 := c 3 with hx3
  have x1pos : 0 < x1 := by linarith
  have x2pos : 0 < x2 := by linarith
  have e1 : u x1 = σ 0 * x1 := by
    have := P.aff 0 (by omega) x1 ⟨c01.le, le_rfl⟩
    have h0 : u (c 0) = 0 := by rw [hc0]; exact hu0
    rw [this, h0, hc0]; ring
  have e2 : u x2 = u x1 + σ 1 * (x2 - x1) := P.aff 1 (by omega) x2 ⟨c12.le, le_rfl⟩
  have e3 : u x3 = u x2 + σ 2 * (x3 - x2) := P.aff 2 (by omega) x3 ⟨c23.le, le_rfl⟩
  have u1pos : 0 < u x1 := by rw [e1]; positivity
  have u2pos : 0 < u x2 := by rw [e2]; nlinarith
  have u21 : u x2 - σ 0 * x2 = (σ 1 - σ 0) * (x2 - x1) := by rw [e2, e1]; ring
  set κ := x1 / x2 with hκ
  have κpos : 0 < κ := div_pos x1pos x2pos
  have κ1 : κ < 1 := by rw [hκ, div_lt_one x2pos]; exact c12
  have κx : κ * x2 = x1 := by rw [hκ]; field_simp
  -- the bound L
  set L1 := σ 0 * (x3 - x1) / (u x3 - u x1) with hL1
  set L := min L1 (σ 1 / σ 2) with hL
  have d31 : 0 < u x3 - u x1 := by rw [e3, e2]; nlinarith
  have hL1pos : 0 < L1 := div_pos (mul_pos s0 (by linarith)) d31
  have hL0 : 0 < L := lt_min hL1pos (div_pos s1 s2)
  -- f at 0 is positive
  have hC0 : u x1 * σ 1 / (u x2 * κ) = σ 0 * σ 1 * x2 / u x2 := by
    rw [e1, hκ]; field_simp
  have hAC : σ 0 * σ 1 * x2 / u x2 < σ 2 * L1 := by
    rw [hL1, mul_div_assoc', div_lt_div_iff₀ u2pos d31]
    nlinarith [mul_lt_mul_of_pos_left hmain s0]
  have hBC : σ 0 * σ 1 * x2 / u x2 < σ 1 := by
    rw [div_lt_iff₀ u2pos]
    nlinarith [mul_pos s1 (mul_pos (sub_pos.2 h01) (sub_pos.2 c12)), u21]
  have hσL : σ 0 * σ 1 * x2 / u x2 < σ 2 * L := by
    rcases min_cases L1 (σ 1 / σ 2) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [hL, e]; exact hAC
    · rw [hL, e, mul_div_cancel₀ _ s2.ne']; exact hBC
  set f : ℝ → ℝ := fun t => σ 2 * L - u x1 * σ 1 / (u x2 * (κ - t)) with hf
  have hf0 : 0 < f 0 := by
    simp only [hf, sub_zero]; rw [hC0]; linarith
  have hfc : ContinuousAt f 0 := by
    refine continuousAt_const.sub (ContinuousAt.div continuousAt_const
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) ?_)
    simp only [sub_zero]; exact (mul_pos u2pos κpos).ne'
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff.1 (hfc.eventually (lt_mem_nhds hf0))
  have hx31 : 0 < x3 - x1 := by linarith
  set t0 := min (min (κ / 2) (x1 * (1 - κ) / (2 * (x3 - x1)))) ε with ht0
  have t0pos : 0 < t0 := lt_min (lt_min (by positivity) (div_pos (mul_pos x1pos (by linarith)) (by positivity))) hε
  have t0κ : t0 < κ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  refine ⟨t0, t0pos, t0κ, fun t ht0 ht1 => ?_⟩
  have htκ2 : t < κ / 2 := lt_of_lt_of_le ht1 (le_trans (min_le_left _ _) (min_le_left _ _))
  have htx : t < x1 * (1 - κ) / (2 * (x3 - x1)) :=
    lt_of_lt_of_le ht1 (le_trans (min_le_left _ _) (min_le_right _ _))
  have htε : t < ε := lt_of_lt_of_le ht1 (min_le_right _ _)
  have d0 : 0 < κ - t := by linarith
  set d := κ - t with hd
  set z := (x1 - t * x3) / d with hz
  have hzd : z * d = x1 - t * x3 := by rw [hz]; field_simp
  have htx' : t * (x3 - x1) < x1 * (1 - κ) / 2 := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 * (x3 - x1))] at htx; nlinarith
  have hz1 : x1 < z := by
    rw [hz, lt_div_iff₀ d0]
    nlinarith [mul_pos x1pos (sub_pos.2 κ1)]
  have hz2 : z < x2 := by
    rw [hz, div_lt_iff₀ d0]
    have : x2 * d = x1 - x2 * t := by rw [hd]; nlinarith [κx]
    nlinarith
  have hw : x2 - z = t * (x3 - x2) / d := by
    rw [eq_div_iff d0.ne']
    nlinarith [κx]
  have hsum : (1 - κ) + (κ - t) + t = 1 := by ring
  have hv : IsVec 3 (v3 0 z x3) (v3 (1 - κ) (κ - t) t) :=
    v3_isVec (by linarith) (by linarith) (by linarith) (by linarith) ht0.le hsum
  refine ⟨hv, hz1, hz2, ?_, ?_⟩
  · rw [v3_mean]
    nlinarith [hzd]
  · rw [v3_V hv u _ hsum]
    have hφ1 : phi (Set.Icc (c 0) (c 3)) u 1 = 1 := phi_one _ _
    have hφ0 : phi (Set.Icc (c 0) (c 3)) u 0 = 0 := phi_zero _ _
    rw [show (κ - t) + t = κ by ring, hφ1, hφ0, hu0, hφ]
    have ht1' : t < 1 := by linarith
    have hlow := fam_phi_lower P h01 h12 ht0 ht1'
    have hΦ0 : 0 ≤ phi (Set.Icc (c 0) (c 3)) u t := phi_nonneg hI hu ht0.le ht1'.le
    set Φ := phi (Set.Icc (c 0) (c 3)) u t with hΦ
    have hLeq : t * L ≤ Φ := hlow
    have uz : u z = u x2 - σ 1 * (x2 - z) := by
      have := P.aff 1 (by omega) z ⟨hz1.le, hz2.le⟩
      rw [this, e2]; ring
    have hwpos : 0 ≤ x2 - z := by linarith
    have hf_t : 0 < f t := hεf (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htε)
    have e_w : u x1 / u x2 * σ 1 * (x2 - z) = u x1 * σ 1 / (u x2 * d) * (t * (x3 - x2)) := by
      rw [hw]; field_simp
    have hu3z : σ 2 * (x3 - x2) ≤ u x3 - u z := by
      rw [uz, e3]; nlinarith [mul_nonneg s1.le hwpos]
    have hprod : t * L * (σ 2 * (x3 - x2)) ≤ Φ * (u x3 - u z) :=
      mul_le_mul hLeq hu3z (by positivity) hΦ0
    have key : u x1 < u x1 / u x2 * u z - Φ * u z + Φ * u x3 := by
      have h1 : u x1 / u x2 * u z = u x1 - u x1 / u x2 * σ 1 * (x2 - z) := by
        rw [uz]; field_simp
      have hft : 0 < t * (x3 - x2) * (σ 2 * L - u x1 * σ 1 / (u x2 * d)) :=
        mul_pos (mul_pos ht0 (by linarith)) hf_t
      nlinarith [hprod, e_w, h1, hft]
    nlinarith [key]

/-- `rdu:wfam (a)`, last sentence: the strong form fails. -/
theorem wfam_a_not_strong {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (hc0 : c 0 = 0) (hu0 : u 0 = 0)
    (h01 : σ 0 < σ 1) (h12 : σ 1 < σ 2)
    (hφ : phi (Set.Icc (c 0) (c 3)) u (c 1 / c 2) = u (c 1) / u (c 2))
    (hmain : σ 1 * c 2 * (u (c 3) - u (c 1)) < σ 2 * u (c 2) * (c 3 - c 1)) :
    ¬ StrongForm (Set.Icc (c 0) (c 3)) u := by
  intro hsf
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) := IsInterval.Icc (lt_trans (lt_trans c01 c12) c23)
  obtain ⟨t0, ht0, ht0κ, H⟩ := wfam_a P hc0 hu0 h01 h12 hφ hmain
  obtain ⟨hv, hz1, hz2, hmean, hV⟩ := H (t0 / 2) (by linarith) (by linarith)
  have hW := ((strongForm_iff hI P.strictMonoOn).1 hsf)
  have hc03 : c 0 < c 3 := lt_trans (lt_trans c01 c12) c23
  have hin : (ofVec 3 _ _ hv).InI (c 0) (c 3) :=
    v3_in hv ⟨by rw [hc0], by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
  have := hW _ hin
  unfold gap at this
  rw [hmean] at this
  linarith

end LPB1

namespace LPB1

/-- The bound `1 - φ_u(1-t) ≤ t D` of rdu:wfam(b), `D = max(σ_2/σ_1, σ_3 x_2/u_2)` (0-indexed). -/
lemma fam_phi_upper {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (hc0 : c 0 = 0) (hu0 : u 0 = 0)
    (h01 : σ 0 < σ 1) (h12 : σ 1 < σ 2) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    1 - t * max (σ 1 / σ 0) (σ 2 * c 2 / u (c 2)) ≤ phi (Set.Icc (c 0) (c 3)) u (1 - t) := by
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  have s2 := P.slope_pos 2 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) := IsInterval.Icc (lt_trans (lt_trans c01 c12) c23)
  have hu := P.strictMonoOn
  have hconv := P.convex3 h01.le h12.le
  have x1pos : 0 < c 1 := by linarith
  have e1 : u (c 1) = σ 0 * c 1 := by
    have := P.aff 0 (by omega) (c 1) ⟨c01.le, le_rfl⟩
    have h0 : u (c 0) = 0 := by rw [hc0]; exact hu0
    rw [this, h0, hc0]; ring
  have e2 : u (c 2) = u (c 1) + σ 1 * (c 2 - c 1) := P.aff 1 (by omega) (c 2) ⟨c12.le, le_rfl⟩
  have u2pos : 0 < u (c 2) := by rw [e2, e1]; nlinarith
  have u2le : u (c 2) ≤ σ 2 * c 2 := by rw [e2, e1]; nlinarith
  set D := max (σ 1 / σ 0) (σ 2 * c 2 / u (c 2)) with hD
  have hD1 : σ 1 / σ 0 ≤ D := le_max_left _ _
  have hD2 : σ 2 * c 2 / u (c 2) ≤ D := le_max_right _ _
  have hDpos : 0 < D := lt_of_lt_of_le (div_pos s1 s0) hD1
  have hc0m : c 0 ∈ Set.Icc (c 0) (c 3) := ⟨le_rfl, by linarith⟩
  have hp : 0 < 1 - t := by linarith
  have hlt : 1 - t < 1 := by linarith
  refine le_phi hI hp hlt (fun y hy x hx hyx => ?_)
  obtain ⟨hmy, hmx⟩ := mid_bounds hyx hp hlt
  set m := y + (1 - t) * (x - y) with hm
  have hD' : 0 < x - y := sub_pos.2 hyx
  have hden : 0 < u x - u y := sub_pos.2 (hu hy hx hyx)
  have em : x - m = t * (x - y) := by rw [hm]; ring
  have x0 : 0 < x := by linarith [hy.1]
  have hxI : x ∈ Set.Icc (c 0) (c 3) := hx
  have hch := chord_le hconv hc0m hx hy hx (by linarith [hy.1]) hy.1 le_rfl hyx
  have hu0' : u (c 0) = 0 := by rw [hc0]; exact hu0
  rw [hu0', hc0, sub_zero, sub_zero] at hch
  have hden_ge : u x / x * (x - y) ≤ u x - u y := (le_div_iff₀ hD').1 hch
  have hux0 : 0 ≤ u x := by
    have := hu.monotoneOn hc0m hx (by linarith [hy.1] : c 0 ≤ x); rwa [hu0'] at this
  have comb : ∀ σj : ℝ, σj ≤ D * (u x / x) → σj * (t * (x - y)) ≤ t * D * (u x - u y) := by
    intro σj hq
    have h1 : t * D * (u x / x * (x - y)) ≤ t * D * (u x - u y) :=
      mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have h2 : t * σj * (x - y) ≤ t * (D * (u x / x)) * (x - y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq t0.le) hD'.le
    calc σj * (t * (x - y)) = t * σj * (x - y) := by ring
      _ ≤ t * (D * (u x / x)) * (x - y) := h2
      _ = t * D * (u x / x * (x - y)) := by ring
      _ ≤ t * D * (u x - u y) := h1
  have hq_of : ∀ σj : ℝ, σj * x ≤ D * u x → σj ≤ D * (u x / x) := by
    intro σj h
    rw [← mul_div_assoc, le_div_iff₀ x0]; exact h
  unfold Rr
  rw [← hm, le_div_iff₀ hden]
  have finish : ∀ σj : ℝ, u x - u m ≤ σj * (x - m) → σj * x ≤ D * u x →
      (1 - t * D) * (u x - u y) ≤ u m - u y := by
    intro σj hb hpc
    have := comb σj (hq_of σj hpc)
    rw [em] at hb
    have e : (1 - t * D) * (u x - u y) = (u x - u y) - t * D * (u x - u y) := by ring
    rw [e]
    linarith
  have hmI : c 0 ≤ m := le_trans hy.1 hmy
  rcases le_or_gt x (c 1) with hx1 | hx1
  · have B := P.slope_range 0 0 (σ 0) 1 (by omega) (by omega) (fun j _ b => by
      have : j = 0 := by omega
      subst this; exact ⟨s0.le, le_rfl⟩) m x hmI hmx hx1
    have ux : u x = σ 0 * x := by
      have := P.aff 0 (by omega) x ⟨hx.1, hx1⟩
      rw [this, hu0', hc0]; ring
    refine finish (σ 0) B.2 ?_
    rw [ux]
    have h1 : 1 ≤ D := by
      have : 1 ≤ σ 1 / σ 0 := by rw [le_div_iff₀ s0]; linarith
      linarith
    nlinarith [mul_nonneg s0.le x0.le]
  · rcases le_or_gt x (c 2) with hx2 | hx2
    · have B := P.slope_range 0 0 (σ 1) 2 (by omega) (by omega) (fun j _ b => by
        interval_cases j
        · exact ⟨s0.le, h01.le⟩
        · exact ⟨s1.le, le_rfl⟩) m x hmI hmx hx2
      have ux : u x = u (c 1) + σ 1 * (x - c 1) := P.aff 1 (by omega) x ⟨hx1.le, hx2⟩
      refine finish (σ 1) B.2 ?_
      have h1 : σ 0 * x ≤ u x := by
        rw [ux, e1]; nlinarith [mul_nonneg (sub_nonneg.2 h01.le) (sub_nonneg.2 hx1.le)]
      calc σ 1 * x = (σ 1 / σ 0) * (σ 0 * x) := by field_simp
        _ ≤ (σ 1 / σ 0) * u x := mul_le_mul_of_nonneg_left h1 (div_pos s1 s0).le
        _ ≤ D * u x := mul_le_mul_of_nonneg_right hD1 hux0
    · have B := P.slope_range 0 0 (σ 2) 3 (by omega) (by omega) (fun j _ b => by
        interval_cases j
        · exact ⟨s0.le, by linarith⟩
        · exact ⟨s1.le, h12.le⟩
        · exact ⟨s2.le, le_rfl⟩) m x hmI hmx hx.2
      have ux : u x = u (c 2) + σ 2 * (x - c 2) := P.aff 2 (by omega) x ⟨hx2.le, hx.2⟩
      refine finish (σ 2) B.2 ?_
      have h1 : σ 2 * x * u (c 2) ≤ σ 2 * c 2 * u x := by
        rw [ux]
        nlinarith [mul_nonneg (mul_nonneg s2.le (sub_nonneg.2 hx2.le)) (sub_nonneg.2 u2le)]
      calc σ 2 * x ≤ (σ 2 * c 2 / u (c 2)) * u x := by
            rw [div_mul_eq_mul_div, le_div_iff₀ u2pos]; exact h1
        _ ≤ D * u x := mul_le_mul_of_nonneg_right hD2 hux0


set_option maxHeartbeats 2000000 in
theorem wfam_b {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (hc0 : c 0 = 0) (hu0 : u 0 = 0)
    (h01 : σ 0 < σ 1) (h12 : σ 1 < σ 2)
    (hφ : phi (Set.Icc (c 0) (c 3)) u ((c 2 - c 1) / (c 3 - c 1)) =
      (u (c 2) - u (c 1)) / (u (c 3) - u (c 1)))
    (hmain : σ 0 * c 2 * (u (c 3) - u (c 1)) < σ 1 * u (c 2) * (c 3 - c 1)) :
    ∃ t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t < t0 →
      ∃ hv : IsVec 3 (v3 0 (c 1 * (1 - (c 2 - c 1) / (c 3 - c 1)) / (1 - (c 2 - c 1) / (c 3 - c 1) - t)) (c 3))
          (v3 t (1 - (c 2 - c 1) / (c 3 - c 1) - t) ((c 2 - c 1) / (c 3 - c 1))),
        c 1 < c 1 * (1 - (c 2 - c 1) / (c 3 - c 1)) / (1 - (c 2 - c 1) / (c 3 - c 1) - t) ∧
        c 1 * (1 - (c 2 - c 1) / (c 3 - c 1)) / (1 - (c 2 - c 1) / (c 3 - c 1) - t) < c 2 ∧
        (ofVec 3 _ _ hv).mean = c 2 ∧
        u (c 2) < V u (phi (Set.Icc (c 0) (c 3)) u) (ofVec 3 _ _ hv) := by
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have s0 := P.slope_pos 0 (by omega)
  have s1 := P.slope_pos 1 (by omega)
  have s2 := P.slope_pos 2 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) := IsInterval.Icc (lt_trans (lt_trans c01 c12) c23)
  have hu := P.strictMonoOn
  set x1 := c 1 with hx1
  set x2 := c 2 with hx2
  set x3 := c 3 with hx3
  have x1pos : 0 < x1 := by linarith
  have x31 : 0 < x3 - x1 := by linarith
  have e1 : u x1 = σ 0 * x1 := by
    have := P.aff 0 (by omega) x1 ⟨c01.le, le_rfl⟩
    have h0 : u (c 0) = 0 := by rw [hc0]; exact hu0
    rw [this, h0, hc0]; ring
  have e2 : u x2 = u x1 + σ 1 * (x2 - x1) := P.aff 1 (by omega) x2 ⟨c12.le, le_rfl⟩
  have e3 : u x3 = u x2 + σ 2 * (x3 - x2) := P.aff 2 (by omega) x3 ⟨c23.le, le_rfl⟩
  have u1pos : 0 < u x1 := by rw [e1]; positivity
  have u2pos : 0 < u x2 := by rw [e2]; nlinarith
  have d31 : 0 < u x3 - u x1 := by rw [e3, e2]; nlinarith
  set π := (x2 - x1) / (x3 - x1) with hπ
  have hπ0 : 0 < π := div_pos (by linarith) x31
  have h1π : 1 - π = (x3 - x2) / (x3 - x1) := by rw [hπ]; field_simp; ring
  have h1πpos : 0 < 1 - π := by rw [h1π]; exact div_pos (by linarith) x31
  set D := max (σ 1 / σ 0) (σ 2 * x2 / u x2) with hD
  set ψ := (u x3 - u x2) / (u x3 - u x1) with hψ
  have hψ' : ψ = σ 2 * (x3 - x2) / (u x3 - u x1) := by rw [hψ, e3]; ring_nf
  -- f(0) > 0
  set A := σ 1 * σ 2 * (x3 - x1) / (u x3 - u x1) with hA
  have hA1 : σ 1 < A := by
    rw [hA, lt_div_iff₀ d31]
    rw [e3, e2]; nlinarith [mul_pos s1 (mul_pos (sub_pos.2 h12) (sub_pos.2 c12))]
  have hA2 : σ 0 * σ 2 * x2 / u x2 < A := by
    rw [hA, div_lt_div_iff₀ u2pos d31]
    nlinarith [mul_lt_mul_of_pos_left hmain s2]
  have hDσ : D * σ 0 < A := by
    rcases max_cases (σ 1 / σ 0) (σ 2 * x2 / u x2) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [hD, e, div_mul_cancel₀ _ s0.ne']; exact hA1
    · rw [hD, e, mul_comm, ← mul_div_assoc]
      calc σ 0 * (σ 2 * x2) / u x2 = σ 0 * σ 2 * x2 / u x2 := by ring
        _ < A := hA2
  have hψπ : ψ / (1 - π) = σ 2 * (x3 - x1) / (u x3 - u x1) := by
    rw [hψ', h1π]; field_simp
  set f : ℝ → ℝ := fun t => ψ * σ 1 * x1 / (1 - π - t) - D * (u x1 + σ 1 * x1 * t / (1 - π - t)) with hf
  have hf0 : 0 < f 0 := by
    simp only [hf, sub_zero, mul_zero, zero_div, add_zero]
    have : ψ * σ 1 * x1 / (1 - π) = σ 1 * x1 * (ψ / (1 - π)) := by ring
    have h5 : σ 1 * x1 * (σ 2 * (x3 - x1) / (u x3 - u x1)) = x1 * A := by rw [hA]; ring
    rw [this, hψπ, h5, e1]
    nlinarith [mul_pos x1pos (sub_pos.2 hDσ)]
  have hfc : ContinuousAt f 0 := by
    have hd : ContinuousAt (fun t : ℝ => 1 - π - t) 0 := continuousAt_const.sub continuousAt_id
    have hne : (1 - π - 0 : ℝ) ≠ 0 := by simpa using h1πpos.ne'
    exact (continuousAt_const.div hd hne).sub (continuousAt_const.mul
      (continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div hd hne)))
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff.1 (hfc.eventually (lt_mem_nhds hf0))
  set t0 := min (min ((1 - π) / 2) ((x2 - x1) * (1 - π) / (2 * x2))) ε with ht0
  have x2pos : 0 < x2 := by linarith
  have t0pos : 0 < t0 := lt_min (lt_min (by positivity)
    (div_pos (mul_pos (by linarith) h1πpos) (by positivity))) hε
  refine ⟨t0, t0pos, fun t ht0' ht1 => ?_⟩
  have htπ : t < (1 - π) / 2 := lt_of_lt_of_le ht1 (le_trans (min_le_left _ _) (min_le_left _ _))
  have htz : t < (x2 - x1) * (1 - π) / (2 * x2) :=
    lt_of_lt_of_le ht1 (le_trans (min_le_left _ _) (min_le_right _ _))
  have htε : t < ε := lt_of_lt_of_le ht1 (min_le_right _ _)
  have e0 : 0 < 1 - π - t := by linarith
  set e := 1 - π - t with he
  set z := x1 * (1 - π) / e with hz
  have hze : z * e = x1 * (1 - π) := by rw [hz]; field_simp
  have hw : z - x1 = x1 * t / e := by
    rw [eq_div_iff e0.ne']
    nlinarith [hze]
  have hz1 : x1 < z := by
    have : 0 < x1 * t / e := by positivity
    linarith
  have hz2 : z < x2 := by
    rw [hz, div_lt_iff₀ e0]
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 * x2)] at htz
    nlinarith
  have hsum : t + e + π = 1 := by rw [he]; ring
  have hv : IsVec 3 (v3 0 z x3) (v3 t e π) :=
    v3_isVec (by linarith) (by linarith) ht0'.le e0.le hπ0.le hsum
  refine ⟨hv, hz1, hz2, ?_, ?_⟩
  · rw [v3_mean]
    have : π * x3 = x2 - x1 + π * x1 := by
      rw [hπ]; field_simp; ring
    nlinarith [hze]
  · rw [v3_V hv u _ hsum]
    have hφ1 : phi (Set.Icc (c 0) (c 3)) u 1 = 1 := phi_one _ _
    have hφ0 : phi (Set.Icc (c 0) (c 3)) u 0 = 0 := phi_zero _ _
    rw [show e + π = 1 - t by rw [he]; ring, hφ1, hφ0, hu0, hφ]
    have ht1' : t < 1 := by linarith
    have hup := fam_phi_upper P hc0 hu0 h01 h12 ht0' ht1'
    set Ψ := phi (Set.Icc (c 0) (c 3)) u (1 - t) with hΨ
    have uz : u z = u x1 + σ 1 * (z - x1) := P.aff 1 (by omega) z ⟨hz1.le, hz2.le⟩
    have uzpos : 0 ≤ u z := by rw [uz]; nlinarith [mul_nonneg s1.le (sub_nonneg.2 hz1.le)]
    have hf_t : 0 < f t := hεf (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0']; exact htε)
    -- G ≥ ψ σ1 (z - x1) - t D u z
    have hΦπ : (u x2 - u x1) / (u x3 - u x1) = 1 - ψ := by
      have : (u x2 - u x1) / (u x3 - u x1) + ψ = 1 := by
        rw [hψ, ← add_div, div_eq_one_iff_eq d31.ne']; ring
      linarith
    rw [hΦπ]
    have hlow : t * D * u z ≥ (1 - Ψ) * u z := mul_le_mul_of_nonneg_right (by linarith) uzpos
    have e5 : u x3 - u x2 = ψ * (u x3 - u x1) := by rw [hψ]; field_simp
    have key : ψ * σ 1 * (z - x1) - t * D * u z = t * f t := by
      simp only [hf]
      rw [uz, hw]
      ring
    have hft : 0 < t * f t := mul_pos ht0' hf_t
    nlinarith [hlow, hft, key, e5]

/-- `rdu:wfam (b)`, last sentence: the strong form fails. -/
theorem wfam_b_not_strong {u : ℝ → ℝ} {c σ : ℕ → ℝ} (P : PLdata u 3 c σ) (hc0 : c 0 = 0) (hu0 : u 0 = 0)
    (h01 : σ 0 < σ 1) (h12 : σ 1 < σ 2)
    (hφ : phi (Set.Icc (c 0) (c 3)) u ((c 2 - c 1) / (c 3 - c 1)) =
      (u (c 2) - u (c 1)) / (u (c 3) - u (c 1)))
    (hmain : σ 0 * c 2 * (u (c 3) - u (c 1)) < σ 1 * u (c 2) * (c 3 - c 1)) :
    ¬ StrongForm (Set.Icc (c 0) (c 3)) u := by
  intro hsf
  have c01 := P.inc 0 (by omega)
  have c12 := P.inc 1 (by omega)
  have c23 := P.inc 2 (by omega)
  have hI : IsInterval (Set.Icc (c 0) (c 3)) := IsInterval.Icc (lt_trans (lt_trans c01 c12) c23)
  obtain ⟨t0, ht0, H⟩ := wfam_b P hc0 hu0 h01 h12 hφ hmain
  obtain ⟨hv, hz1, hz2, hmean, hV⟩ := H (t0 / 2) (by linarith) (by linarith)
  have hW := ((strongForm_iff hI P.strictMonoOn).1 hsf)
  have hc03 : c 0 < c 3 := lt_trans (lt_trans c01 c12) c23
  have hin : (ofVec 3 _ _ hv).InI (c 0) (c 3) :=
    v3_in hv ⟨by rw [hc0], by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
  have := hW _ hin
  unfold gap at this
  rw [hmean] at this
  linarith

end LPB1

#print axioms LPB1.wfam_a
#print axioms LPB1.wfam_a_not_strong
#print axioms LPB1.wfam_b
#print axioms LPB1.wfam_b_not_strong
