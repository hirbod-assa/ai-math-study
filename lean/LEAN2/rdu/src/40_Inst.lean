
namespace LPB1
namespace Cert

/-! ## Instances: piecewise-linear utility, step weighting, `k`-WRA from `k` certificates -/

/-- The piecewise-linear interpolation of the knots `(C/Dc, U/Du)`. -/
noncomputable def plOf (Dc Du : ℕ) : List Pt → ℝ → ℝ
  | a :: b :: t, x =>
      if t = [] ∨ x ≤ rc Dc b then rv Du a + slope Dc Du a b * (x - rc Dc a)
      else plOf Dc Du (b :: t) x
  | [a], _ => rv Du a
  | [], _ => 0

/-- Both coordinates strictly increase. -/
def incr : List Pt → Bool
  | a :: b :: t => decide (a.1 < b.1 ∧ a.2 < b.2) && incr (b :: t)
  | _ => true

variable {Dc Du : ℕ}

lemma PLon_congr (hDc : 0 < Dc) (u v : ℝ → ℝ) : ∀ (t : List Pt) (a : Pt),
    (∀ x, rc Dc a ≤ x → u x = v x) → PLon u Dc Du (a :: t) → PLon v Dc Du (a :: t) := by
  intro t
  induction t with
  | nil =>
    intro a h hp
    show v (rc Dc a) = rv Du a
    rw [← h _ le_rfl]; exact hp
  | cons b t ih =>
    intro a h hp
    refine ⟨hp.1, hp.2.1, fun x hx => ?_, ih b (fun x hx => h x ?_) hp.2.2.2⟩
    · rw [← h x hx.1]; exact hp.2.2.1 x hx
    · exact le_trans (rc_le hp.1.le) hx

lemma slope_end (hDc : 0 < Dc) {a b : Pt} (h : a.1 < b.1) :
    rv Du a + slope Dc Du a b * (rc Dc b - rc Dc a) = rv Du b := by
  have : rc Dc b - rc Dc a ≠ 0 := (sub_pos.2 (rc_lt hDc h)).ne'
  unfold slope
  field_simp
  ring

lemma PLon_plOf (hDc : 0 < Dc) : ∀ (t : List Pt) (a : Pt), incr (a :: t) = true →
    PLon (plOf Dc Du (a :: t)) Dc Du (a :: t) := by
  intro t
  induction t with
  | nil => intro a _; rfl
  | cons b t ih =>
    intro a h
    rw [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, h2.le, fun x hx => ?_, ?_⟩
    · rw [plOf, if_pos (Or.inr hx.2)]
    · cases t with
      | nil =>
        show plOf Dc Du [a, b] (rc Dc b) = rv Du b
        rw [plOf, if_pos (Or.inl rfl), slope_end hDc h1]
      | cons c t =>
        refine PLon_congr hDc (plOf Dc Du (b :: c :: t)) _ (c :: t) b (fun x hx => ?_) (ih b h3)
        conv_rhs => rw [plOf]
        split
        · next h' =>
          rcases h' with h' | h'
          · exact absurd h' (List.cons_ne_nil _ _)
          · have e : x = rc Dc b := le_antisymm h' hx
            have hbc : b.1 < c.1 := by
              rw [incr, Bool.and_eq_true, decide_eq_true_eq] at h3
              exact h3.1.1
            rw [e, slope_end hDc h1, plOf, if_pos (Or.inr (rc_le hbc.le))]
            ring
        · rfl

lemma PLon_strictMono (hDc : 0 < Dc) (hDu : 0 < Du) (u : ℝ → ℝ) : ∀ (t : List Pt) (a : Pt),
    incr (a :: t) = true → PLon u Dc Du (a :: t) →
    StrictMonoOn u (Set.Icc (rc Dc a) ((lastC (a :: t) : ℝ) / Dc)) := by
  intro t
  induction t with
  | nil =>
    intro a _ _ x hx y hy hxy
    have e : ((lastC [a] : ℕ) : ℝ) / Dc = rc Dc a := rfl
    rw [e] at hx hy
    exact absurd hxy (not_lt.2 (le_trans hy.2 hx.1))
  | cons b t ih =>
    intro a h hp
    rw [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hab : rc Dc a ≤ rc Dc b := rc_le h1.le
    have hbl : rc Dc b ≤ ((lastC (b :: t) : ℕ) : ℝ) / Dc :=
      rc_le (a := b) (b := (lastC (b :: t), 0)) (lastC_ge b t hp.2.2.2)
    have m1 : StrictMonoOn u (Set.Icc (rc Dc a) (rc Dc b)) := by
      intro x hx y hy hxy
      rw [hp.2.2.1 x hx, hp.2.2.1 y hy]
      have hs : 0 < slope Dc Du a b := by
        unfold slope
        refine div_pos (sub_pos.2 ?_) (sub_pos.2 (rc_lt hDc h1))
        unfold rv
        exact div_lt_div_of_pos_right (by exact_mod_cast h2) (by exact_mod_cast hDu)
      have := mul_lt_mul_of_pos_left (sub_lt_sub_right hxy (rc Dc a)) hs
      linarith
    have m2 := ih b h3 hp.2.2.2
    have := m1.union m2 (c := rc Dc b) (isGreatest_Icc hab) (isLeast_Icc hbl)
    rwa [Set.Icc_union_Icc_eq_Icc hab hbl] at this

/-- Instance data: knots and the list `(γ-numerator, Δ-numerator)` in increasing order of the
lottery's values. -/
structure Inst where
  a0 : Pt
  kt : List Pt
  Dc : ℕ
  Du : ℕ
  Dg : ℕ
  Dp : ℕ
  rem : List Pt

namespace Inst
variable (I : Inst)

abbrev K : List Pt := I.a0 :: I.kt
abbrev J : ℕ := I.rem.length
def r (i : ℕ) : Pt := I.rem.getD i (0,0)

/-- the utility -/
noncomputable def u : ℝ → ℝ := plOf I.Dc I.Du I.K
/-- the `i`-th mass of the bad lottery -/
noncomputable def mass (i : ℕ) : ℝ := ((I.r i).2 : ℝ) / I.Dp
noncomputable def jump (i : ℕ) : ℝ := ((I.r i).1 : ℝ) / I.Dg
/-- the `i`-th jump point -/
noncomputable def level (i : ℕ) : ℝ := sig I.mass I.J i
/-- the right-continuous step weighting -/
noncomputable def h (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range I.J, if I.level i ≤ s then I.jump i else 0

/-- The data conditions (all decidable on naturals). -/
def ok : Bool :=
  incr I.K && decide (I.a0.1 = 0 ∧ lastC I.K = I.Dc ∧ 0 < I.Dc ∧ 0 < I.Du ∧ 0 < I.Dg ∧ 0 < I.Dp ∧
    (I.rem.map Prod.fst).sum = I.Dg ∧ (I.rem.map Prod.snd).sum = I.Dp) &&
  I.rem.all (fun a => decide (0 < a.2))

/-- Merge the entries `i` and `i+1`. -/
def merged (i : ℕ) : List Pt :=
  (List.range' 0 (I.J - 1)).map (fun j =>
    if j < i then I.r j else if j = i then ((I.r i).1 + (I.r (i+1)).1, (I.r i).2 + (I.r (i+1)).2)
    else I.r (j+1))

noncomputable def mergedOk (i : ℕ) : Bool := check I.K I.Dg I.Dp (I.merged i)

lemma sum_r (f : Pt → ℕ) : ∑ i ∈ Finset.range I.J, f (I.r i) = (I.rem.map f).sum := by
  unfold r J
  induction I.rem with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, add_comm]

structure Facts : Prop where
  incr : Cert.incr I.K = true
  a0 : I.a0.1 = 0
  last : lastC I.K = I.Dc
  Dc : 0 < I.Dc
  Du : 0 < I.Du
  Dg : 0 < I.Dg
  Dp : 0 < I.Dp
  sg : ∑ i ∈ Finset.range I.J, (I.r i).1 = I.Dg
  sp : ∑ i ∈ Finset.range I.J, (I.r i).2 = I.Dp
  pos : ∀ i < I.J, 0 < (I.r i).2

lemma facts (hok : I.ok = true) : I.Facts := by
  unfold ok at hok
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10⟩ := hok
  refine ⟨h1, h2, h3, h4, h5, h6, h7, by rw [I.sum_r]; exact h8, by rw [I.sum_r]; exact h9, ?_⟩
  intro i hi
  have := List.all_eq_true.1 h10 (I.r i) (by
    unfold r
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi)
  simpa using this

variable {I}

lemma mass_pos (F : I.Facts) {i : ℕ} (hi : i < I.J) : 0 < I.mass i :=
  div_pos (by exact_mod_cast F.pos i hi) (by exact_mod_cast F.Dp)

lemma mass_total (F : I.Facts) : ∑ i ∈ Finset.range I.J, I.mass i = 1 := by
  unfold mass
  rw [← Finset.sum_div, ← Nat.cast_sum, F.sp, div_self]
  exact_mod_cast F.Dp.ne'

lemma jump_nonneg (i : ℕ) : 0 ≤ I.jump i := by unfold jump; positivity

lemma jump_total (F : I.Facts) : ∑ i ∈ Finset.range I.J, I.jump i = 1 := by
  unfold jump
  rw [← Finset.sum_div, ← Nat.cast_sum, F.sg, div_self]
  exact_mod_cast F.Dg.ne'

lemma J_pos (F : I.Facts) : 0 < I.J := by
  by_contra h
  have h0 : I.J = 0 := by omega
  have := mass_total F
  rw [h0] at this
  simp at this

lemma level_zero (F : I.Facts) : I.level 0 = 1 := by
  unfold level sig
  rw [← Finset.range_eq_Ico]; exact mass_total F

lemma level_J : I.level I.J = 0 := by simp [level, sig]

lemma level_succ {i : ℕ} (hi : i < I.J) : I.level i = I.mass i + I.level (i+1) := by
  unfold level sig
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]

lemma level_antitone (F : I.Facts) {i j : ℕ} (hij : i ≤ j) : I.level j ≤ I.level i := by
  unfold level sig
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hij le_rfl)
  intro m hm _
  exact (mass_pos F (Finset.mem_Ico.1 hm).2).le

lemma level_pos (F : I.Facts) {i : ℕ} (hi : i < I.J) : 0 < I.level i := by
  unfold level sig
  refine Finset.sum_pos (fun m hm => mass_pos F (Finset.mem_Ico.1 hm).2) ⟨i, ?_⟩
  rw [Finset.mem_Ico]; omega

lemma level_le_one (F : I.Facts) (i : ℕ) : I.level i ≤ 1 := by
  rw [← level_zero F]; exact level_antitone F (Nat.zero_le _)

lemma isWeighting (F : I.Facts) : IsWeighting I.h := by
  have hmono : ∀ s t, s ≤ t → I.h s ≤ I.h t := by
    intro s t hst
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases h : I.level i ≤ s
    · rw [if_pos h, if_pos (le_trans h hst)]
    · rw [if_neg h]; split
      · exact jump_nonneg i
      · exact le_rfl
  have h0 : I.h 0 = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [if_neg (not_le.2 (level_pos F (Finset.mem_range.1 hi)))]
  have h1 : I.h 1 = 1 := by
    have : I.h 1 = ∑ i ∈ Finset.range I.J, I.jump i :=
      Finset.sum_congr rfl (fun i _ => if_pos (level_le_one F i))
    rw [this, jump_total F]
  refine ⟨fun s _ t _ hst => hmono s t hst, h0, h1, fun s hs => ?_⟩
  exact ⟨h0 ▸ hmono 0 s hs.1, h1 ▸ hmono s 1 hs.2⟩

lemma u_PLon (F : I.Facts) : PLon I.u I.Dc I.Du I.K := PLon_plOf F.Dc _ _ F.incr

lemma Icc01 (F : I.Facts) : Set.Icc (rc I.Dc I.a0) ((lastC I.K : ℝ) / I.Dc) = Set.Icc (0:ℝ) 1 := by
  have e1 : rc I.Dc I.a0 = 0 := by simp [rc, F.a0]
  have e2 : ((lastC I.K : ℕ) : ℝ) / I.Dc = 1 := by
    rw [F.last, div_self]; exact_mod_cast F.Dc.ne'
  rw [e1, e2]

lemma isUtility (F : I.Facts) : IsUtility 0 1 I.u := by
  refine ⟨?_, ?_⟩
  · have := PLon_cont F.Dc _ _ (u_PLon F)
    rwa [Icc01 F] at this
  · have := PLon_strictMono F.Dc F.Du I.u _ _ F.incr (u_PLon F)
    rwa [Icc01 F] at this

/-- **`k`-WRA** from the `k` certificates (`J = k+1` jumps). -/
theorem kWRA_of (hok : I.ok = true) (k : ℕ) (hk : I.J = k+1)
    (hm : ∀ i < k, I.mergedOk i = true) : kWRA k 0 1 I.u I.h := by
  have F := I.facts hok
  intro X hX hcard
  -- ascending quantiles
  set w : ℕ → ℝ := fun i => X.quant (I.level i) with hw
  have hlev : ∀ i, I.level i ≤ 1 := level_le_one F
  have hwsupp : ∀ i, w i ∈ X.supp := fun i => (X.quant_spec (hlev i)).1
  have hwmono : ∀ i j, i ≤ j → w i ≤ w j := fun i j hij =>
    X.quant_antitone (level_antitone F hij) (hlev i)
  have hV : V I.u I.h X = ∑ i ∈ Finset.range (k+1), I.jump i * I.u (w i) := by
    rw [← hk]
    exact V_step I.u I.h X I.J I.level I.jump
      (fun i hi => ⟨level_pos F hi, hlev i⟩) (fun s => rfl)
  have hmean : ∑ i ∈ Finset.range (k+1), I.mass i * w i ≤ X.mean := by
    set τ : ℕ → ℝ := fun j => I.level (k+1-j) with hτ
    have := mean_quant X (k+1) τ (by simp only [hτ, Nat.sub_zero]; rw [← hk, level_J])
      (by simp only [hτ, Nat.sub_self]; exact level_zero F)
      (fun j _ => level_antitone F (by omega)) (fun j _ => hlev _)
    refine le_trans (le_of_eq ?_) this
    rw [← Finset.sum_range_reflect (fun j => (τ (j+1) - τ j) * X.quant (τ (j+1))) (k+1)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    have e1 : τ (k+1-1-i+1) = I.level i := by simp only [hτ]; congr 1; omega
    have e2 : τ (k+1-1-i) = I.level (i+1) := by simp only [hτ]; congr 1; omega
    have e3 : I.level i - I.level (i+1) = I.mass i := by
      rw [level_succ (by omega : i < I.J)]; ring
    rw [e1, e2, e3]
  -- two adjacent quantiles coincide
  have hpig : ∃ i < k, w i = w (i+1) := by
    by_contra hc
    push Not at hc
    have hstrict : StrictMonoOn w (Finset.range (k+1)) := by
      intro a _ b hb hab
      have hb' : b < k+1 := by simpa using hb
      have h1 : w a < w (a+1) := lt_of_le_of_ne (hwmono _ _ (Nat.le_succ _)) (hc a (by omega))
      exact lt_of_lt_of_le h1 (hwmono _ _ hab)
    have := Finset.card_le_card_of_injOn w (s := Finset.range (k+1)) (t := X.supp)
      (fun i _ => hwsupp i) hstrict.injOn
    rw [Finset.card_range] at this
    omega
  obtain ⟨i, hik, hwi⟩ := hpig
  -- the merged problem
  set σ : ℕ → ℕ := fun j => if j ≤ i then j else j+1 with hσ
  set rm : ℕ → Pt := fun j =>
    if j < i then I.r j else if j = i then ((I.r i).1 + (I.r (i+1)).1, (I.r i).2 + (I.r (i+1)).2)
    else I.r (j+1) with hrm
  have hmerge : ∀ (f : ℕ → ℝ) (g : ℕ → ℝ), g i = g (i+1) →
      ∑ j ∈ Finset.range (k+1), f j * g j = ∑ j ∈ Finset.range k,
        (if j < i then f j else if j = i then f i + f (i+1) else f (j+1)) * g (σ j) := by
    intro f g hg
    have hsplit : ∀ (a : ℕ → ℝ) (n : ℕ), i < n → ∑ j ∈ Finset.range n, a j
        = (∑ j ∈ Finset.range i, a j) + a i + ∑ j ∈ Finset.Ico (i+1) n, a j := by
      intro a n hn
      rw [← Finset.sum_range_succ, Finset.sum_range_add_sum_Ico a (Nat.succ_le_of_lt hn)]
    rw [hsplit _ (k+1) (by omega), hsplit _ k hik]
    have e1 : ∑ j ∈ Finset.range i,
        (if j < i then f j else if j = i then f i + f (i+1) else f (j+1)) * g (σ j)
          = ∑ j ∈ Finset.range i, f j * g j := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have := Finset.mem_range.1 hj
      simp only [hσ, if_pos this, if_pos this.le]
    have e2 : ∑ j ∈ Finset.Ico (i+1) (k+1), f j * g j
        = f (i+1) * g (i+1) + ∑ j ∈ Finset.Ico (i+1) k,
            (if j < i then f j else if j = i then f i + f (i+1) else f (j+1)) * g (σ j) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i+1 < k+1),
        ← Finset.sum_Ico_add' (fun j => f j * g j) (i+1) k 1]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have := (Finset.mem_Ico.1 hj).1
      simp only [hσ, if_neg (show ¬ j < i by omega), if_neg (show ¬ j = i by omega),
        if_neg (show ¬ j ≤ i by omega)]
    rw [e1, e2]
    simp only [hσ, lt_irrefl, if_false, le_refl, if_true]
    rw [← hg]; ring
  have hsumN : ∀ f : Pt → ℕ, (∀ a b : Pt, f (a.1 + b.1, a.2 + b.2) = f a + f b) →
      ∑ j ∈ Finset.range k, f (rm j) = ∑ j ∈ Finset.range (k+1), f (I.r j) := by
    intro f hf
    have := hmerge (fun j => (f (I.r j) : ℝ)) (fun _ => 1) rfl
    simp only [mul_one] at this
    have h2 : ∀ j, (if j < i then (f (I.r j) : ℝ) else if j = i then (f (I.r i) : ℝ) + f (I.r (i+1))
        else f (I.r (j+1))) = ((f (rm j) : ℕ) : ℝ) := by
      intro j
      simp only [hrm]
      split
      · rfl
      · split
        · rw [hf]; push_cast; ring
        · rfl
    simp only [h2] at this
    exact_mod_cast this.symm
  have hmo : check I.K I.Dg I.Dp ((List.range' 0 k).map rm) = true := by
    have := hm i hik
    unfold mergedOk merged at this
    rw [hk] at this
    exact this
  have hsg : ∑ j ∈ Finset.range k, (rm j).1 = I.Dg := by
    rw [hsumN Prod.fst (fun _ _ => rfl), ← hk, F.sg]
  have hsp : ∑ j ∈ Finset.range k, (rm j).2 = I.Dp := by
    rw [hsumN Prod.snd (fun _ _ => rfl), ← hk, F.sp]
  have hσmono : ∀ a b, a ≤ b → σ a ≤ σ b := by
    intro a b hab
    simp only [hσ]; split <;> split <;> omega
  have hwI : ∀ j, w j ∈ Set.Icc (0:ℝ) 1 := fun j => hX _ (hwsupp j)
  have key := check_sound (u := I.u) (Dg := I.Dg) (Dp := I.Dp) F.Dc F.Du F.Dg F.Dp I.a0 I.kt
    (u_PLon F) rm k hsg hsp hmo (fun j => w (σ j))
    (fun a b hab _ => hwmono _ _ (hσmono a b hab))
    (fun j _ => by rw [Icc01 F]; exact hwI _)
  have conv1 : ∑ j ∈ Finset.range k, ((rm j).1 : ℝ) / I.Dg * I.u (w (σ j))
      = ∑ j ∈ Finset.range (k+1), I.jump j * I.u (w j) := by
    rw [hmerge I.jump (fun j => I.u (w j)) (by simp only [hwi])]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    simp only [hrm, jump]
    split
    · rfl
    · split
      · push_cast; ring
      · rfl
  have conv2 : ∑ j ∈ Finset.range k, ((rm j).2 : ℝ) / I.Dp * w (σ j)
      = ∑ j ∈ Finset.range (k+1), I.mass j * w j := by
    rw [hmerge I.mass w hwi]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    simp only [hrm, mass]
    split
    · rfl
    · split
      · push_cast; ring
      · rfl
  rw [conv1, conv2] at key
  have hmI : ∑ j ∈ Finset.range (k+1), I.mass j * w j ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg (fun j hj => mul_nonneg
        (mass_pos F (hk ▸ Finset.mem_range.1 hj)).le (hwI j).1)
    · rw [← mass_total F, hk]
      exact Finset.sum_le_sum (fun j hj => mul_le_of_le_one_right
        (mass_pos F (hk ▸ Finset.mem_range.1 hj)).le (hwI j).2)
  have hXm : X.mean ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg (fun x hx => mul_nonneg (X.p_nonneg hx) (hX x hx).1)
    · calc X.mean ≤ ∑ x ∈ X.supp, X.p x :=
            Finset.sum_le_sum (fun x hx => mul_le_of_le_one_right (X.p_nonneg hx) (hX x hx).2)
        _ = 1 := X.total
  have hmono := (isUtility F).2.monotoneOn hmI hXm hmean
  unfold gap
  rw [hV]
  linarith

/-- The bad lottery with values `z i` (increasing) and the masses of the instance. -/
theorem bad (hok : I.ok = true) (k : ℕ) (hk : I.J = k+1) (z : ℕ → ℝ)
    (hz : ∀ i j, i < j → j < I.J → z i < z j) (hzI : ∀ i < I.J, z i ∈ Set.Icc (0:ℝ) 1) :
    ∃ X : Lottery, X.InI 0 1 ∧ X.supp.card = k+1 ∧
      X.mean = ∑ i ∈ Finset.range I.J, I.mass i * z i ∧
      gap I.u I.h X = (∑ i ∈ Finset.range I.J, I.jump i * I.u (z i))
        - I.u (∑ i ∈ Finset.range I.J, I.mass i * z i) := by
  have F := I.facts hok
  have hvec : IsVec I.J z I.mass := by
    refine ⟨fun i j hij hj => ?_, fun i hi => (mass_pos F hi).le, mass_total F⟩
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hz i j h hj).le
  refine ⟨ofVec I.J z I.mass hvec, ofVec_InI hvec hzI, ?_, ofVec_mean hvec, ?_⟩
  · have e : (ofVec I.J z I.mass hvec).supp = (Finset.range I.J).image z := by
      show ((Finset.range I.J).filter (fun i => 0 < I.mass i)).image z = _
      rw [Finset.filter_true_of_mem (fun i hi => mass_pos F (Finset.mem_range.1 hi))]
    rw [e, Finset.card_image_of_injOn, Finset.card_range, hk]
    intro a ha b hb hab
    have ha' : a < I.J := by simpa using ha
    have hb' : b < I.J := by simpa using hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (hz a b h hb').ne
    · exact h
    · exact absurd hab (hz b a h ha').ne'
  · unfold gap
    rw [ofVec_mean hvec, ofVec_V hvec]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    congr 1
    show I.h (I.level i) - I.h (I.level (i+1)) = I.jump i
    unfold Inst.h
    rw [← Finset.sum_sub_distrib]
    have hlt : ∀ a b, a < b → b ≤ I.J → I.level b < I.level a := by
      intro a b hab hb
      calc I.level b ≤ I.level (a+1) := level_antitone F hab
        _ < I.level a := by
          rw [level_succ (show a < I.J by omega)]
          linarith [mass_pos F (show a < I.J by omega)]
    have hiff : ∀ m ∈ Finset.range I.J,
        ((if I.level m ≤ I.level i then I.jump m else 0)
          - if I.level m ≤ I.level (i+1) then I.jump m else 0) = if m = i then I.jump i else 0 := by
      intro m hm
      have hm' := Finset.mem_range.1 hm
      rcases lt_trichotomy m i with h | h | h
      · have a := hlt m i h hi'.le
        rw [if_neg (not_le.2 a), if_neg (not_le.2 (lt_of_le_of_lt (level_antitone F (Nat.le_succ i)) a)),
          if_neg h.ne, sub_zero]
      · subst h
        rw [if_pos le_rfl, if_neg (not_le.2 (hlt m (m+1) (Nat.lt_succ_self _) hi')), if_pos rfl,
          sub_zero]
      · rw [if_pos (level_antitone F h.le), if_pos (level_antitone F h), if_neg h.ne', sub_self]
    rw [Finset.sum_congr rfl hiff, Finset.sum_ite_eq' (Finset.range I.J), if_pos hi]

end Inst
end Cert
end LPB1
