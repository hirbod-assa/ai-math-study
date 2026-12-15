
namespace LPB1
namespace Cert

/-! ## Convex and concave parts of a piecewise-linear utility -/

/-- slopes non-decreasing (`conv = true`) or non-increasing (`conv = false`), on naturals. -/
def slopeMono (conv : Bool) : List Pt → Bool
  | a :: b :: c :: t =>
      (if conv then decide ((b.2 - a.2) * (c.1 - b.1) ≤ (c.2 - b.2) * (b.1 - a.1))
       else decide ((c.2 - b.2) * (b.1 - a.1) ≤ (b.2 - a.2) * (c.1 - b.1))) &&
      slopeMono conv (b :: c :: t)
  | _ => true

variable {Dc Du : ℕ} {u : ℝ → ℝ}

lemma slope_le_of (hDc : 0 < Dc) {a b c : Pt} (h1 : a.1 < b.1) (h2 : b.1 < c.1) (h3 : a.2 ≤ b.2)
    (h4 : b.2 ≤ c.2) :
    ((b.2 - a.2) * (c.1 - b.1) ≤ (c.2 - b.2) * (b.1 - a.1) → slope Dc Du a b ≤ slope Dc Du b c) ∧
    ((c.2 - b.2) * (b.1 - a.1) ≤ (b.2 - a.2) * (c.1 - b.1) → slope Dc Du b c ≤ slope Dc Du a b) := by
  have c1 : (0:ℝ) < rc Dc b - rc Dc a := sub_pos.2 (rc_lt hDc h1)
  have c2 : (0:ℝ) < rc Dc c - rc Dc b := sub_pos.2 (rc_lt hDc h2)
  have hDcr : (0:ℝ) < Dc := by exact_mod_cast hDc
  have e1 : (rv Du b - rv Du a) * (rc Dc c - rc Dc b)
      = (((b.2 - a.2) * (c.1 - b.1) : ℕ) : ℝ) / (Du * Dc) := by
    unfold rv rc
    push_cast [h3, h2.le]
    rw [div_sub_div_same, div_sub_div_same, div_mul_div_comm]
  have e2 : (rv Du c - rv Du b) * (rc Dc b - rc Dc a)
      = (((c.2 - b.2) * (b.1 - a.1) : ℕ) : ℝ) / (Du * Dc) := by
    unfold rv rc
    push_cast [h4, h1.le]
    rw [div_sub_div_same, div_sub_div_same, div_mul_div_comm]
  constructor <;> intro h <;> unfold slope
  · rw [div_le_div_iff₀ c1 c2, e1, e2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · rw [div_le_div_iff₀ c2 c1, e1, e2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- Every point has a supporting line (below for `σ = 1`, above for `σ = -1`). -/
lemma support_lines (hDc : 0 < Dc) (conv : Bool) (σ : ℝ) (hσ : σ = if conv then 1 else -1) :
    ∀ (t : List Pt) (a b : Pt), PLon u Dc Du (a :: b :: t) → slopeMono conv (a :: b :: t) = true →
      ∀ y ∈ Set.Icc (rc Dc a) ((lastC (a :: b :: t) : ℝ) / Dc),
        ∃ s : ℝ, σ * slope Dc Du a b ≤ σ * s ∧
          ∀ x ∈ Set.Icc (rc Dc a) ((lastC (a :: b :: t) : ℝ) / Dc),
            σ * (u y + s * (x - y)) ≤ σ * u x := by
  intro t
  induction t with
  | nil =>
    intro a b hp _ y hy
    have e : ((lastC [a, b] : ℕ) : ℝ) / Dc = rc Dc b := rfl
    rw [e] at hy ⊢
    refine ⟨slope Dc Du a b, le_rfl, fun x hx => le_of_eq ?_⟩
    rw [hp.2.2.1 x hx, hp.2.2.1 y hy]; ring
  | cons c t ih =>
    intro a b hp hs y hy
    rw [slopeMono, Bool.and_eq_true] at hs
    have hp' := hp.2.2.2
    have hab := hp.1
    have hbc := hp'.1
    have hsl : σ * slope Dc Du a b ≤ σ * slope Dc Du b c := by
      have h := slope_le_of (Du := Du) hDc hab hbc hp.2.1 hp'.2.1
      cases conv
      · simp only [Bool.false_eq_true, if_false, decide_eq_true_eq] at hs hσ
        rw [hσ]; have := h.2 hs.1; linarith
      · simp only [if_true, decide_eq_true_eq] at hs hσ
        rw [hσ]; have := h.1 hs.1; linarith
    have elast : lastC (a :: b :: c :: t) = lastC (b :: c :: t) := rfl
    rw [elast] at hy ⊢
    set L := ((lastC (b :: c :: t) : ℕ) : ℝ) / Dc with hL
    have habr : rc Dc a ≤ rc Dc b := rc_le hab.le
    have hbL : rc Dc b ≤ L :=
      rc_le (a := b) (b := (lastC (b :: c :: t), 0)) (lastC_ge b _ hp')
    have hbmem : rc Dc b ∈ Set.Icc (rc Dc b) L := ⟨le_rfl, hbL⟩
    have haff := hp.2.2.1
    have ub : u (rc Dc b) = rv Du b := PLon_head _ _ hp'
    have line1 : ∀ x ∈ Set.Icc (rc Dc a) (rc Dc b),
        u x = u (rc Dc b) + slope Dc Du a b * (x - rc Dc b) := by
      intro x hx
      rw [haff x hx, haff _ ⟨habr, le_rfl⟩]; ring
    -- supporting line at a point of the first piece
    have first : ∀ x ∈ Set.Icc (rc Dc a) L,
        σ * (u (rc Dc b) + slope Dc Du a b * (x - rc Dc b)) ≤ σ * u x := by
      intro x hx
      rcases le_total x (rc Dc b) with h | h
      · rw [← line1 x ⟨hx.1, h⟩]
      · obtain ⟨s, hs1, hs2⟩ := ih b c hp' hs.2 (rc Dc b) hbmem
        have h2 := hs2 x ⟨h, hx.2⟩
        have h3 := mul_le_mul_of_nonneg_right (le_trans hsl hs1) (sub_nonneg.2 h)
        linarith
    rcases le_total y (rc Dc b) with h | h
    · refine ⟨slope Dc Du a b, le_rfl, fun x hx => ?_⟩
      have e : u y + slope Dc Du a b * (x - y) = u (rc Dc b) + slope Dc Du a b * (x - rc Dc b) := by
        rw [line1 y ⟨hy.1, h⟩]; ring
      rw [e]; exact first x hx
    · obtain ⟨s, hs1, hs2⟩ := ih b c hp' hs.2 y ⟨h, hy.2⟩
      refine ⟨s, le_trans hsl hs1, fun x hx => ?_⟩
      rcases le_total x (rc Dc b) with hxb | hxb
      · have h2 := hs2 (rc Dc b) hbmem
        have h3 := mul_le_mul_of_nonpos_right (le_trans hsl hs1) (sub_nonpos.2 hxb)
        have h4 := first x hx
        linarith
      · exact hs2 x ⟨hxb, hx.2⟩

lemma convexOn_of_lines {S : Set ℝ} (hS : Convex ℝ S) (f : ℝ → ℝ)
    (h : ∀ y ∈ S, ∃ s : ℝ, ∀ x ∈ S, f y + s * (x - y) ≤ f x) : ConvexOn ℝ S f := by
  refine ⟨hS, fun x hx z hz a b ha hb hab => ?_⟩
  have hy := hS hx hz ha hb hab
  obtain ⟨s, hs⟩ := h _ hy
  have h1 := mul_le_mul_of_nonneg_left (hs x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hs z hz) hb
  simp only [smul_eq_mul] at h1 h2 ⊢
  have hb' : b = 1 - a := by linarith
  subst hb'
  linarith

lemma PL_convex (hDc : 0 < Dc) (t : List Pt) (a b : Pt) (hp : PLon u Dc Du (a :: b :: t))
    (hs : slopeMono true (a :: b :: t) = true) :
    ConvexOn ℝ (Set.Icc (rc Dc a) ((lastC (a :: b :: t) : ℝ) / Dc)) u := by
  refine convexOn_of_lines (convex_Icc _ _) _ (fun y hy => ?_)
  obtain ⟨s, _, h⟩ := support_lines hDc true 1 rfl t a b hp hs y hy
  exact ⟨s, fun x hx => by simpa using h x hx⟩

lemma PL_concave (hDc : 0 < Dc) (t : List Pt) (a b : Pt) (hp : PLon u Dc Du (a :: b :: t))
    (hs : slopeMono false (a :: b :: t) = true) :
    ConcaveOn ℝ (Set.Icc (rc Dc a) ((lastC (a :: b :: t) : ℝ) / Dc)) u := by
  refine neg_convexOn_iff.1 (convexOn_of_lines (convex_Icc _ _) _ (fun y hy => ?_))
  obtain ⟨s, _, h⟩ := support_lines hDc false (-1) rfl t a b hp hs y hy
  refine ⟨-s, fun x hx => ?_⟩
  have := h x hx
  simp only [Pi.neg_apply]
  linarith

lemma PLon_take : ∀ (l : List Pt) (m : ℕ), PLon u Dc Du l → PLon u Dc Du (l.take (m+1)) := by
  intro l
  induction l with
  | nil => intro m h; exact h.elim
  | cons a t ih =>
    intro m h
    cases m with
    | zero =>
      show u (rc Dc a) = rv Du a
      exact PLon_head a t h
    | succ m =>
      cases t with
      | nil => exact h
      | cons b t =>
        refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
        exact ih m h.2.2.2

lemma PLon_drop : ∀ (m : ℕ) (l : List Pt), PLon u Dc Du l → m < l.length →
    PLon u Dc Du (l.drop m) := by
  intro m
  induction m with
  | zero => intro l h _; exact h
  | succ m ih =>
    intro l h hm
    cases l with
    | nil => exact h.elim
    | cons a t =>
      cases t with
      | nil => simp at hm
      | cons b t => exact ih _ h.2.2.2 (by simpa using hm)

/-- `u` is convex on `[a,c]` and concave on `[c,b]` for some `c` (`sShape = true`), or the other
way round (`sShape = false`), certified at the knot with index `m`. -/
def shapeOk (sShape : Bool) (K : List Pt) (m : ℕ) : Bool :=
  decide (1 ≤ m ∧ m + 2 ≤ K.length) && slopeMono sShape (K.take (m+1)) && slopeMono (!sShape) (K.drop m)

/-- S-shaped on `[0,1]` (CREDIT: convex on `[0,c]`, concave on `[c,1]`). -/
def SShaped (u : ℝ → ℝ) : Prop :=
  ∃ c ∈ Set.Icc (0:ℝ) 1, ConvexOn ℝ (Set.Icc 0 c) u ∧ ConcaveOn ℝ (Set.Icc c 1) u

/-- Reverse-S on `[0,1]`. -/
def RSShaped (u : ℝ → ℝ) : Prop :=
  ∃ c ∈ Set.Icc (0:ℝ) 1, ConcaveOn ℝ (Set.Icc 0 c) u ∧ ConvexOn ℝ (Set.Icc c 1) u

lemma lastC_drop : ∀ (m : ℕ) (l : List Pt), m < l.length → lastC (l.drop m) = lastC l := by
  intro m
  induction m with
  | zero => intro l _; rfl
  | succ m ih =>
    intro l hm
    cases l with
    | nil => simp at hm
    | cons a t =>
      cases t with
      | nil => simp at hm
      | cons b t => exact ih (b :: t) (by simpa using hm)

lemma shape_parts (hDc : 0 < Dc) {sShape : Bool} {K : List Pt} {m : ℕ} (hp : PLon u Dc Du K)
    (h : shapeOk sShape K m = true) :
    ∃ a0 c : Pt, K.head? = some a0 ∧ rc Dc a0 ≤ rc Dc c ∧ rc Dc c ≤ (lastC K : ℝ) / Dc ∧
      (if sShape then ConvexOn ℝ (Set.Icc (rc Dc a0) (rc Dc c)) u ∧
        ConcaveOn ℝ (Set.Icc (rc Dc c) ((lastC K : ℝ) / Dc)) u
       else ConcaveOn ℝ (Set.Icc (rc Dc a0) (rc Dc c)) u ∧
        ConvexOn ℝ (Set.Icc (rc Dc c) ((lastC K : ℝ) / Dc)) u) := by
  unfold shapeOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm1, hm2⟩, h1⟩, h2⟩ := h
  have hmK : m < K.length := by omega
  have hP1 := PLon_take K m hp
  have hP2 := PLon_drop m K hp hmK
  have hlast := lastC_drop m K hmK
  obtain ⟨c, c', rest, hdrop⟩ : ∃ c c' rest, K.drop m = c :: c' :: rest := by
    have : 2 ≤ (K.drop m).length := by rw [List.length_drop]; omega
    match hd : K.drop m, this with
    | c :: c' :: rest, _ => exact ⟨c, c', rest, rfl⟩
  obtain ⟨a0, a1, rest1, htake⟩ : ∃ a0 a1 rest1, K.take (m+1) = a0 :: a1 :: rest1 := by
    have : 2 ≤ (K.take (m+1)).length := by rw [List.length_take]; omega
    match hd : K.take (m+1), this with
    | a0 :: a1 :: rest1, _ => exact ⟨a0, a1, rest1, rfl⟩
  have hlt : lastC (K.take (m+1)) = c.1 := by
    have : ∀ (j : ℕ) (l : List Pt) (d : Pt) (r : List Pt), l.drop j = d :: r →
        lastC (l.take (j+1)) = d.1 := by
      intro j
      induction j with
      | zero => intro l d r e; rw [List.drop_zero] at e; rw [e]; rfl
      | succ j ih =>
        intro l d r e
        cases l with
        | nil => simp at e
        | cons a t =>
          rw [List.drop_succ_cons] at e
          have := ih t d r e
          cases t with
          | nil => simp at e
          | cons b t => exact this
    exact this m K c _ hdrop
  have hhead : K.head? = some a0 := by
    have := congrArg List.head? htake
    rw [List.head?_take] at this
    simpa using this
  rw [htake] at h1 hP1 hlt
  rw [hdrop] at h2 hP2 hlast
  have hac : rc Dc a0 ≤ rc Dc c := by
    have := lastC_ge a0 _ hP1
    rw [hlt] at this
    exact rc_le this
  have hcl : rc Dc c ≤ (lastC K : ℝ) / Dc := by
    have := lastC_ge c _ hP2
    rw [hlast] at this
    exact rc_le (a := c) (b := (lastC K, 0)) this
  have e1 : ((lastC (a0 :: a1 :: rest1) : ℕ) : ℝ) / Dc = rc Dc c := by rw [hlt]; rfl
  refine ⟨a0, c, hhead, hac, hcl, ?_⟩
  cases sShape
  · simp only [Bool.false_eq_true, if_false, Bool.not_false] at h1 h2 ⊢
    have A := PL_concave hDc _ _ _ hP1 h1
    have B := PL_convex hDc _ _ _ hP2 h2
    rw [e1] at A; rw [hlast] at B
    exact ⟨A, B⟩
  · simp only [if_true, Bool.not_true] at h1 h2 ⊢
    have A := PL_convex hDc _ _ _ hP1 h1
    have B := PL_concave hDc _ _ _ hP2 h2
    rw [e1] at A; rw [hlast] at B
    exact ⟨A, B⟩

namespace Inst
variable {I : Inst}

lemma shape (F : I.Facts) {sShape : Bool} {m : ℕ} (h : shapeOk sShape I.K m = true) :
    if sShape then SShaped I.u else RSShaped I.u := by
  obtain ⟨a0, c, hh, h1, h2, h3⟩ := shape_parts F.Dc (u_PLon F) h
  have ha : a0 = I.a0 := by simpa using hh.symm
  have e0 : rc I.Dc a0 = 0 := by rw [ha]; simp [rc, F.a0]
  have eL : ((lastC I.K : ℕ) : ℝ) / I.Dc = 1 := by
    rw [F.last, div_self]; exact_mod_cast F.Dc.ne'
  rw [e0] at h1 h3
  rw [eL] at h2 h3
  cases sShape
  · exact ⟨rc I.Dc c, ⟨h1, h2⟩, by simpa using h3⟩
  · exact ⟨rc I.Dc c, ⟨h1, h2⟩, by simpa using h3⟩

end Inst
end Cert
end LPB1

namespace LPB1
namespace Cert

/-- The step weighting is right-continuous. -/
lemma Inst.rightCont (I : Inst) (s : ℝ) : ContinuousWithinAt I.h (Set.Ici s) s := by
  unfold Inst.h
  refine tendsto_finset_sum _ (fun i _ => ?_)
  by_cases h : I.level i ≤ s
  · refine Filter.Tendsto.congr' (f₁ := fun _ => I.jump i) ?_ (by rw [if_pos h]; exact tendsto_const_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [if_pos (le_trans h hx)]
  · refine Filter.Tendsto.congr' (f₁ := fun _ => (0:ℝ)) ?_ (by rw [if_neg h]; exact tendsto_const_nhds)
    have : ∀ᶠ x in nhdsWithin s (Set.Ici s), x < I.level i :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 h))
    filter_upwards [this] with x hx
    rw [if_neg (not_le.2 hx)]

/-- `u ∈ U_r` on `[0,1]`: `r+1` consecutive closed intervals, `u` convex or concave on each. -/
def InU (r : ℕ) (u : ℝ → ℝ) : Prop :=
  ∃ d : ℕ → ℝ, Monotone d ∧ d 0 = 0 ∧ d (r+1) = 1 ∧
    ∀ l ≤ r, ConvexOn ℝ (Set.Icc (d l) (d (l+1))) u ∨ ConcaveOn ℝ (Set.Icc (d l) (d (l+1))) u

lemma InU_of_two {u : ℝ → ℝ} {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (r : ℕ) (hr : 1 ≤ r)
    (h1 : ConvexOn ℝ (Set.Icc 0 c) u ∨ ConcaveOn ℝ (Set.Icc 0 c) u)
    (h2 : ConvexOn ℝ (Set.Icc c 1) u ∨ ConcaveOn ℝ (Set.Icc c 1) u) : InU r u := by
  refine ⟨fun l => if l = 0 then 0 else if l = 1 then c else 1, ?_, rfl, ?_, ?_⟩
  · refine monotone_nat_of_le_succ (fun l => ?_)
    rcases l with _ | _ | l
    · simpa using hc.1
    · simpa using hc.2
    · simp
  · simp [show r ≠ 0 by omega]
  · intro l _
    rcases l with _ | _ | l
    · simpa using h1
    · simpa using h2
    · left
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_eq_right]
      exact ⟨convex_Icc _ _, fun x hx y hy a b _ _ hab => by
        have hx1 : x = 1 := le_antisymm hx.2 hx.1
        have hy1 : y = 1 := le_antisymm hy.2 hy.1
        rw [hx1, hy1, ← add_smul, ← add_smul, hab, one_smul, one_smul]⟩

lemma InU_of_SShaped {u : ℝ → ℝ} (h : SShaped u) (r : ℕ) (hr : 1 ≤ r) : InU r u := by
  obtain ⟨c, hc, h1, h2⟩ := h
  exact InU_of_two hc r hr (Or.inl h1) (Or.inr h2)

lemma InU_of_RSShaped {u : ℝ → ℝ} (h : RSShaped u) (r : ℕ) (hr : 1 ≤ r) : InU r u := by
  obtain ⟨c, hc, h1, h2⟩ := h
  exact InU_of_two hc r hr (Or.inr h1) (Or.inl h2)

lemma kWRA_mono {k k' : ℕ} (h : k' ≤ k) {a b : ℝ} {u w : ℝ → ℝ} (hk : kWRA k a b u w) :
    kWRA k' a b u w := fun X hX hc => hk X hX (le_trans hc h)

end Cert
end LPB1
