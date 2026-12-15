/-
Claim ins:thm:C2 (identical reinsurers), claims/ins.tex l.327-345.
(a) Statement in words: g1=g2=g, r1=r2=r, tie rule split-retain.  W(θ)={i : (1+θ)g_i < f_i},
  Π(θ)=Σ_{i∈W(θ)} D_i[(1+θ)g_i - r_i].
  (a) (θ*,θ*) is an SPNE iff Π(θ*)>=0 and Π(θ*) >= 2 sup{Π(t): t∈Θ, t<θ*}.
  (b) (θa,θb), θa<θb, is an SPNE iff Π(θa)=0, Π<=0 on Θ∩(-∞,θb), Π(θb)<=0.
  (c) with θ1=inf{t:Π(t)>0} finite, (θ1,θ1) is an SPNE with profit Π(θ1)/2 each.
  (e) if f/g and r/g are nonincreasing in s and θ1>θmin then Π(θ1)=0.
  (f) if g=r, θmin<=0 and W(0)≠∅ then (0,0) is the unique SPNE, zero profit, and the insurer
      pays Σ D min(f,r).   Example (1): unique SPNE (3/5,3/5) with profit 1/200 each.
  (d) and (f)'s "zero profit does not imply efficiency" are existence statements of examples; (d)
  is witnessed by example (1) (positive profit, floor binds); the inefficient example (2) is also done.
(b) Definitions.  Layers `ι` (Fintype), D_i>0, f_i=f(s_i), g_i>0, r_i; Θ=[θmin,∞), θmin>-1.
  The game is built from the insurer's split-retain response: price P_j=(1+θ_j)g_i; layer i is ceded
  iff the cheaper price is strictly below f_i (retention at an f-tie); a tie between reinsurers is
  split in halves.  Payoff U_j = Σ_i D_i w_ji (P_ji - r_i) (`w1`, `w2`, `U1`, `U2`).  `Pi` as in the
  document.  Loadings of a deviation range over Θ.  "sup{Π(t)<θ*}" is expressed as
  ∀ t∈Θ, t<θ* → 2Π(t) ≤ Π(θ*) (equivalent; sup ∅ = -∞).
(c) Differences: "existence depends on the tie rule" (end of (c)) is not formalised (it is an
  existence-of-example remark; the split-cede computation of example (1) is not done).  (d) is
  shown by example (1) only.  (e) is stated with s_i data and "nonincreasing" read as
  s_i<=s_j → f_j/g_j <= f_i/g_i (and the same for r/g).
-/
import Mathlib

namespace InsC2

open Set Filter Topology

variable {ι : Type*} [Fintype ι]

structure Game (ι : Type*) where
  D : ι → ℝ
  f : ι → ℝ
  g : ι → ℝ
  r : ι → ℝ
  θmin : ℝ
  Dpos : ∀ i, 0 < D i
  gpos : ∀ i, 0 < g i
  θmin_gt : -1 < θmin

variable (G : Game ι)

def Θ : Set ℝ := Ici G.θmin
def price (t : ℝ) (i : ι) : ℝ := (1 + t) * G.g i

open Classical in
/-- split-retain shares -/
noncomputable def w1 (t1 t2 : ℝ) (i : ι) : ℝ :=
  if price G t1 i < price G t2 i then (if price G t1 i < G.f i then 1 else 0)
  else if price G t1 i = price G t2 i then (if price G t1 i < G.f i then 1/2 else 0) else 0
open Classical in
noncomputable def w2 (t1 t2 : ℝ) (i : ι) : ℝ :=
  if price G t2 i < price G t1 i then (if price G t2 i < G.f i then 1 else 0)
  else if price G t1 i = price G t2 i then (if price G t2 i < G.f i then 1/2 else 0) else 0

noncomputable def U1 (t1 t2 : ℝ) : ℝ := ∑ i, G.D i * w1 G t1 t2 i * (price G t1 i - G.r i)
noncomputable def U2 (t1 t2 : ℝ) : ℝ := ∑ i, G.D i * w2 G t1 t2 i * (price G t2 i - G.r i)

open Classical in
noncomputable def Pi (t : ℝ) : ℝ :=
  ∑ i, if price G t i < G.f i then G.D i * (price G t i - G.r i) else 0

def IsSPNE (t1 t2 : ℝ) : Prop :=
  t1 ∈ Θ G ∧ t2 ∈ Θ G ∧ (∀ t ∈ Θ G, U1 G t t2 ≤ U1 G t1 t2) ∧ (∀ t ∈ Θ G, U2 G t1 t ≤ U2 G t1 t2)

lemma price_lt_iff (a b : ℝ) (i : ι) : price G a i < price G b i ↔ a < b := by
  unfold price; have := G.gpos i
  constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

lemma price_eq_iff (a b : ℝ) (i : ι) : price G a i = price G b i ↔ a = b := by
  unfold price; have := G.gpos i
  constructor
  · intro h
    have h' : (a - b) * G.g i = 0 := by linarith
    rcases mul_eq_zero.mp h' with h | h
    · linarith
    · exact absurd h this.ne'
  · intro h; rw [h]

lemma Pi_half (t : ℝ) : Pi G t / 2 =
    ∑ i, (if price G t i < G.f i then G.D i * (price G t i - G.r i) else 0) / 2 := by
  unfold Pi; rw [Finset.sum_div]

lemma U1_eq (t1 t2 : ℝ) :
    U1 G t1 t2 = if t1 < t2 then Pi G t1 else if t1 = t2 then Pi G t1 / 2 else 0 := by
  by_cases h1 : t1 < t2
  · rw [if_pos h1]; unfold U1 Pi
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have := (price_lt_iff G t1 t2 i).mpr h1
    simp only [w1, this, if_true]
    split_ifs <;> ring
  · by_cases h2 : t1 = t2
    · rw [if_neg h1, if_pos h2, Pi_half]; subst h2; unfold U1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [w1, lt_irrefl, if_false, if_true, not_true_eq_false]
      split_ifs <;> ring
    · rw [if_neg h1, if_neg h2]; unfold U1
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have a : ¬ price G t1 i < price G t2 i := fun h => h1 ((price_lt_iff G t1 t2 i).mp h)
      have b : ¬ price G t1 i = price G t2 i := fun h => h2 ((price_eq_iff G t1 t2 i).mp h)
      simp [w1, a, b]

lemma U2_eq (t1 t2 : ℝ) :
    U2 G t1 t2 = if t2 < t1 then Pi G t2 else if t1 = t2 then Pi G t2 / 2 else 0 := by
  by_cases h1 : t2 < t1
  · rw [if_pos h1]; unfold U2 Pi
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have := (price_lt_iff G t2 t1 i).mpr h1
    simp only [w2, this, if_true]
    split_ifs <;> ring
  · by_cases h2 : t1 = t2
    · rw [if_neg h1, if_pos h2, Pi_half]; subst h2; unfold U2
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [w2, lt_irrefl, if_false, if_true]
      split_ifs <;> ring
    · rw [if_neg h1, if_neg h2]; unfold U2
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have a : ¬ price G t2 i < price G t1 i := fun h => h1 ((price_lt_iff G t2 t1 i).mp h)
      have b : ¬ price G t1 i = price G t2 i := fun h => h2 ((price_eq_iff G t1 t2 i).mp h)
      simp [w2, a, b]

/-- (a) -/
theorem part_a (θ : ℝ) (hθ : θ ∈ Θ G) :
    IsSPNE G θ θ ↔ 0 ≤ Pi G θ ∧ ∀ t ∈ Θ G, t < θ → 2 * Pi G t ≤ Pi G θ := by
  have hθ' : G.θmin ≤ θ := hθ
  have hT : θ + 1 ∈ Θ G := show G.θmin ≤ θ + 1 by linarith
  have u1 : ∀ t, U1 G t θ = if t < θ then Pi G t else if t = θ then Pi G t / 2 else 0 :=
    fun t => U1_eq G t θ
  have u2 : ∀ t, U2 G θ t = if t < θ then Pi G t else if θ = t then Pi G t / 2 else 0 :=
    fun t => U2_eq G θ t
  have e1 : U1 G θ θ = Pi G θ / 2 := by rw [u1]; simp
  have e2 : U2 G θ θ = Pi G θ / 2 := by rw [u2]; simp
  constructor
  · rintro ⟨_, _, d1, _⟩
    have a := d1 (θ + 1) hT
    rw [u1, e1] at a
    have n1 : ¬ θ + 1 < θ := by linarith
    have n2 : θ + 1 ≠ θ := by linarith
    simp only [n1, n2, if_false] at a
    refine ⟨by linarith, fun s hs hsθ => ?_⟩
    have b := d1 s hs
    rw [u1, e1] at b
    simp only [hsθ, if_true] at b
    linarith
  · rintro ⟨h0, h1⟩
    refine ⟨hθ, hθ, fun t ht => ?_, fun t ht => ?_⟩
    · rw [u1, e1]
      by_cases a : t < θ
      · simp only [a, if_true]; linarith [h1 t ht a]
      · by_cases b : t = θ
        · simp [a, b]
        · simp only [a, b, if_false]; linarith
    · rw [u2, e2]
      by_cases a : t < θ
      · simp only [a, if_true]; linarith [h1 t ht a]
      · by_cases b : θ = t
        · simp [a, b]
        · simp only [a, b, if_false]; linarith

/-- (b) -/
theorem part_b (θa θb : ℝ) (ha : θa ∈ Θ G) (hb : θb ∈ Θ G) (hab : θa < θb) :
    IsSPNE G θa θb ↔ Pi G θa = 0 ∧ (∀ t ∈ Θ G, t < θb → Pi G t ≤ 0) ∧ Pi G θb ≤ 0 := by
  have U1v : U1 G θa θb = Pi G θa := by rw [U1_eq, if_pos hab]
  have U2v : U2 G θa θb = 0 := by
    rw [U2_eq, if_neg (not_lt.mpr hab.le), if_neg (ne_of_lt hab)]
  have hb' : G.θmin ≤ θb := hb
  constructor
  · rintro ⟨_, _, d1, d2⟩
    have z : Pi G θa = 0 := by
      have a := d1 (θb + 1) (show G.θmin ≤ θb + 1 by linarith)
      rw [U1v, U1_eq] at a
      have n1 : ¬ θb + 1 < θb := by linarith
      have n2 : θb + 1 ≠ θb := by linarith
      simp only [n1, n2, if_false] at a
      have c := d2 θa ha
      rw [U2v, U2_eq] at c
      simp only [lt_irrefl, if_false, if_true] at c
      have : ¬ θa < θa := lt_irrefl _
      linarith
    refine ⟨z, fun t ht hlt => ?_, ?_⟩
    · have a := d1 t ht
      rw [U1v, U1_eq] at a
      simp only [hlt, if_true] at a
      linarith
    · have a := d1 θb hb
      rw [U1v, U1_eq] at a
      simp only [lt_irrefl, if_false, if_true] at a
      linarith
  · rintro ⟨z, h1, h2⟩
    refine ⟨ha, hb, fun t ht => ?_, fun t ht => ?_⟩
    · rw [U1v, z, U1_eq]
      by_cases a : t < θb
      · simp only [a, if_true]; exact h1 t ht a
      · by_cases b : t = θb
        · subst b; simp only [lt_irrefl, if_false, if_true]; linarith
        · simp only [a, b, if_false]; exact le_rfl
    · rw [U2v, U2_eq]
      by_cases a : t < θa
      · simp only [a, if_true]; exact h1 t ht (lt_trans a hab)
      · by_cases b : θa = t
        · subst b; simp only [lt_irrefl, if_false, if_true]; linarith
        · simp only [a, b, if_false]; exact le_rfl

/-- right-continuity of the indicator pieces -/
lemma Pi_rc (x : ℝ) : ContinuousWithinAt (Pi G) (Ici x) x := by
  classical
  unfold Pi
  show Tendsto _ _ (𝓝 (∑ i, _))
  refine tendsto_finset_sum _ (fun i _ => ?_)
  have hg := G.gpos i
  have hlt : ∀ t, price G t i < G.f i ↔ t < G.f i / G.g i - 1 := by
    intro t; unfold price
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hg]; constructor <;> intro h <;> linarith
  have hc : Continuous (fun t => G.D i * (price G t i - G.r i)) := by
    unfold price; fun_prop
  by_cases hx : x < G.f i / G.g i - 1
  · have : ∀ᶠ t in 𝓝[Ici x] x, price G t i < G.f i :=
      eventually_nhdsWithin_of_eventually_nhds
        (Filter.mem_of_superset (Iio_mem_nhds hx) (fun t ht => (hlt t).mpr ht))
    refine (hc.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp [(hlt x).mpr hx])
    filter_upwards [this] with t ht using by simp [ht]
  · have : ∀ᶠ t in 𝓝[Ici x] x, ¬ price G t i < G.f i :=
      eventually_nhdsWithin_of_forall (fun t ht => by
        rw [hlt]; exact not_lt.mpr (le_trans (not_lt.mp hx) ht))
    refine (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq ?_ (by simp [(hlt x), hx])
    filter_upwards [this] with t ht using by simp [ht]


/-- (c) -/
theorem part_c (hne : {t | t ∈ Θ G ∧ 0 < Pi G t}.Nonempty) :
    let θ1 := sInf {t | t ∈ Θ G ∧ 0 < Pi G t}
    IsSPNE G θ1 θ1 ∧ 0 ≤ Pi G θ1 ∧ U1 G θ1 θ1 = Pi G θ1 / 2 ∧ U2 G θ1 θ1 = Pi G θ1 / 2 := by
  intro θ1
  have bdd : BddBelow {t | t ∈ Θ G ∧ 0 < Pi G t} := ⟨G.θmin, fun t ht => ht.1⟩
  have hmem : θ1 ∈ Θ G := le_csInf hne (fun t ht => ht.1)
  have below : ∀ t ∈ Θ G, t < θ1 → Pi G t ≤ 0 := by
    intro t ht hlt
    by_contra h; push Not at h
    exact absurd (csInf_le bdd ⟨ht, h⟩) (not_le.mpr hlt)
  have h0 : 0 ≤ Pi G θ1 := by
    by_contra h; push Not at h
    have hev := (Pi_rc G θ1).eventually (gt_mem_nhds h)
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
    obtain ⟨t, ⟨ht, hpos⟩, htlt⟩ := exists_lt_of_csInf_lt hne (show θ1 < u from hu)
    have hge : θ1 ≤ t := csInf_le bdd ⟨ht, hpos⟩
    have := hsub ⟨hge, htlt⟩
    simp only [mem_setOf_eq] at this
    linarith
  have hspne : IsSPNE G θ1 θ1 :=
    (part_a G θ1 hmem).mpr ⟨h0, fun t ht hlt => by linarith [below t ht hlt]⟩
  refine ⟨hspne, h0, ?_, ?_⟩
  · rw [U1_eq]; simp
  · rw [U2_eq]; simp

/-! ### (f): `g = r` -/

section fcase


lemma Pi_gr (hgr : ∀ i, G.r i = G.g i) (t : ℝ) : Pi G t = t * ∑ i, if price G t i < G.f i then G.D i * G.g i else 0 := by
  classical
  unfold Pi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs
  · unfold price; rw [hgr i]; ring
  · ring

lemma W_mono {t s : ℝ} (h : t ≤ s) (i : ι) (hi : price G s i < G.f i) : price G t i < G.f i := by
  have := (price_lt_iff G t s i).mpr
  rcases h.lt_or_eq with h | h
  · exact lt_trans (this h) hi
  · rw [h]; exact hi

lemma Ssum_mono {t s : ℝ} (h : t ≤ s) :
    (∑ i, if price G s i < G.f i then G.D i * G.g i else 0)
      ≤ ∑ i, if price G t i < G.f i then G.D i * G.g i else 0 := by
  classical
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases hs : price G s i < G.f i
  · rw [if_pos hs, if_pos (W_mono G h i hs)]
  · rw [if_neg hs]; split_ifs
    · exact (mul_pos (G.Dpos i) (G.gpos i)).le
    · exact le_rfl

lemma Ssum_nonneg (t : ℝ) : 0 ≤ ∑ i, if price G t i < G.f i then G.D i * G.g i else 0 := by
  classical
  exact Finset.sum_nonneg (fun i _ => by split_ifs; exact (mul_pos (G.Dpos i) (G.gpos i)).le; exact le_rfl)

lemma Ssum_pos {t : ℝ} {i : ι} (hi : price G t i < G.f i) :
    0 < ∑ i, if price G t i < G.f i then G.D i * G.g i else 0 := by
  classical
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => if price G t i < G.f i then G.D i * G.g i else 0)
    (fun j _ => by split_ifs; exact (mul_pos (G.Dpos j) (G.gpos j)).le; exact le_rfl) (Finset.mem_univ i))
  simp only [if_pos hi]; exact mul_pos (G.Dpos i) (G.gpos i)

/-- there is a positive profit at some loading below any positive `θb` -/
lemma exists_pos (hgr : ∀ i, G.r i = G.g i) (i0 : ι) (hi0 : price G 0 i0 < G.f i0) {θb : ℝ} (hθb : 0 < θb)
    (hθ : G.θmin ≤ 0) : ∃ t ∈ Θ G, t < θb ∧ 0 < Pi G t := by
  classical
  have hg := G.gpos i0
  set B := G.f i0 / G.g i0 - 1 with hB
  have hlt : ∀ t, price G t i0 < G.f i0 ↔ t < B := by
    intro t; unfold price
    rw [hB, lt_sub_iff_add_lt, lt_div_iff₀ hg]; constructor <;> intro h <;> linarith
  have B0 : 0 < B := by
    have := (hlt 0).mp hi0; exact this
  refine ⟨min θb B / 2, show G.θmin ≤ _ by
    have : 0 < min θb B := lt_min hθb B0
    linarith, ?_, ?_⟩
  · have := min_le_left θb B; have : 0 < min θb B := lt_min hθb B0
    linarith
  · have hp : 0 < min θb B := lt_min hθb B0
    have hmin : min θb B / 2 < B := by have := min_le_right θb B; linarith
    rw [Pi_gr G hgr]
    exact mul_pos (by linarith) (Ssum_pos G (i := i0) ((hlt _).mpr hmin))

end fcase


lemma swap_SPNE {t1 t2 : ℝ} : IsSPNE G t1 t2 ↔ IsSPNE G t2 t1 := by
  have e1 : ∀ a b, U1 G a b = U2 G b a := by
    intro a b; rw [U1_eq, U2_eq]
    by_cases h : a < b
    · simp [h]
    · by_cases h' : a = b
      · subst h'; simp
      · simp [h, h', Ne.symm h']
  have e2 : ∀ a b, U2 G a b = U1 G b a := by
    intro a b; rw [e1 b a]
  have one : ∀ a b, IsSPNE G a b → IsSPNE G b a := by
    rintro a b ⟨ha, hb, c, d⟩
    exact ⟨hb, ha, fun t ht => by rw [e1 t a, e1 b a]; exact d t ht,
      fun t ht => by rw [e2 b t, e2 b a]; exact c t ht⟩
  exact ⟨one _ _, one _ _⟩

open Classical in
/-- total payment of the insurer under the split-retain response -/
noncomputable def insCost (t1 t2 : ℝ) : ℝ :=
  ∑ i, G.D i * ((1 - w1 G t1 t2 i - w2 G t1 t2 i) * G.f i + w1 G t1 t2 i * price G t1 i
    + w2 G t1 t2 i * price G t2 i)

/-- social cost of a split with shares `a0,a1,a2` (retention at `f`, reinsurers at risk cost `r`) -/
noncomputable def socCost (a1 a2 : ι → ℝ) : ℝ :=
  ∑ i, G.D i * ((1 - a1 i - a2 i) * G.f i + a1 i * G.r i + a2 i * G.r i)

theorem part_f (hgr : ∀ i, G.r i = G.g i) (hθ : G.θmin ≤ 0) (i0 : ι)
    (hi0 : price G 0 i0 < G.f i0) :
    IsSPNE G 0 0 ∧ Pi G 0 = 0 ∧ (∀ t1 t2, IsSPNE G t1 t2 → t1 = 0 ∧ t2 = 0) ∧
    insCost G 0 0 = ∑ i, G.D i * min (G.f i) (G.r i) ∧
    socCost G (w1 G 0 0) (w2 G 0 0) = ∑ i, G.D i * min (G.f i) (G.r i) ∧
    (∀ a1 a2 : ι → ℝ, (∀ i, 0 ≤ a1 i ∧ 0 ≤ a2 i ∧ a1 i + a2 i ≤ 1) →
      ∑ i, G.D i * min (G.f i) (G.r i) ≤ socCost G a1 a2) := by
  classical
  have h0 : (0:ℝ) ∈ Θ G := hθ
  have Pi0 : Pi G 0 = 0 := by rw [Pi_gr G hgr]; simp
  have neg : ∀ t, t < 0 → G.θmin ≤ t → Pi G t < 0 := by
    intro t ht _
    rw [Pi_gr G hgr]
    have : 0 < ∑ i, if price G t i < G.f i then G.D i * G.g i else 0 :=
      Ssum_pos G (i := i0) (W_mono G ht.le i0 hi0)
    exact mul_neg_of_neg_of_pos ht this
  have spne : IsSPNE G 0 0 := by
    refine (part_a G 0 h0).mpr ⟨by rw [Pi0], fun t ht hlt => ?_⟩
    rw [Pi0]; linarith [neg t hlt ht]
  have uniq : ∀ t1 t2, IsSPNE G t1 t2 → t1 = 0 ∧ t2 = 0 := by
    have key : ∀ t1 t2, t1 < t2 → ¬ IsSPNE G t1 t2 := by
      intro t1 t2 hlt hs
      have m1 : t1 ∈ Θ G := hs.1
      have m2 : t2 ∈ Θ G := hs.2.1
      obtain ⟨z, h1, _⟩ := (part_b G t1 t2 m1 m2 hlt).mp hs
      rcases le_or_gt t2 0 with c | c
      · have := neg t1 (by linarith) m1; linarith
      · obtain ⟨t, ht, htl, hp⟩ := exists_pos G hgr i0 hi0 c hθ
        linarith [h1 t ht htl]
    have sym : ∀ θ, IsSPNE G θ θ → θ = 0 := by
      intro θ hs
      have hθΘ : θ ∈ Θ G := hs.1
      obtain ⟨hnn, hh⟩ := (part_a G θ hθΘ).mp hs
      rcases lt_trichotomy θ 0 with c | c | c
      · linarith [neg θ c hθΘ]
      · exact c
      · exfalso
        rw [Pi_gr G hgr] at hnn hh
        set S0 := ∑ i, if price G θ i < G.f i then G.D i * G.g i else 0 with hS0
        rcases (Ssum_nonneg G θ).lt_or_eq with hp | hz
        · have ht : (3/4 * θ) ∈ Θ G := show G.θmin ≤ _ by linarith
          have := hh _ ht (by linarith)
          rw [Pi_gr G hgr] at this
          have hm := Ssum_mono G (t := 3/4 * θ) (s := θ) (by linarith)
          nlinarith [mul_pos c hp]
        · obtain ⟨t, ht, htl, hp⟩ := exists_pos G hgr i0 hi0 c hθ
          have := hh t ht htl
          have hz' : S0 = 0 := hz.symm
          rw [hz'] at this
          rw [Pi_gr G hgr] at hp this
          nlinarith [mul_zero θ]
    intro t1 t2 hs
    rcases lt_trichotomy t1 t2 with c | c | c
    · exact absurd hs (key t1 t2 c)
    · subst c; have := sym t1 hs; exact ⟨this, this⟩
    · exact absurd ((swap_SPNE G).mp hs) (key t2 t1 c)
  have lay : ∀ i, G.D i * ((1 - w1 G 0 0 i - w2 G 0 0 i) * G.f i + w1 G 0 0 i * price G 0 i
      + w2 G 0 0 i * price G 0 i) = G.D i * min (G.f i) (G.r i) := by
    intro i
    congr 1
    simp only [w1, w2, lt_irrefl, if_false, if_true]
    have : price G 0 i = G.r i := by unfold price; rw [hgr i]; ring
    rw [this]
    by_cases h : G.r i < G.f i
    · simp [h, min_eq_right h.le]; ring
    · simp [h, min_eq_left (not_lt.mp h)]
  have soc : ∀ i, G.D i * ((1 - w1 G 0 0 i - w2 G 0 0 i) * G.f i + w1 G 0 0 i * G.r i
      + w2 G 0 0 i * G.r i) = G.D i * min (G.f i) (G.r i) := by
    intro i
    congr 1
    simp only [w1, w2, lt_irrefl, if_false, if_true]
    have : price G 0 i = G.r i := by unfold price; rw [hgr i]; ring
    rw [this]
    by_cases h : G.r i < G.f i
    · simp [h, min_eq_right h.le]; ring
    · simp [h, min_eq_left (not_lt.mp h)]
  refine ⟨spne, Pi0, uniq, ?_, ?_, ?_⟩
  · unfold insCost; exact Finset.sum_congr rfl (fun i _ => lay i)
  · unfold socCost; exact Finset.sum_congr rfl (fun i _ => soc i)
  · intro a1 a2 ha
    unfold socCost
    refine Finset.sum_le_sum (fun i _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (G.Dpos i).le
    obtain ⟨h1, h2, h3⟩ := ha i
    have hm1 : min (G.f i) (G.r i) ≤ G.f i := min_le_left _ _
    have hm2 : min (G.f i) (G.r i) ≤ G.r i := min_le_right _ _
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr hm2), mul_nonneg h2 (sub_nonneg.mpr hm2),
      mul_nonneg (show 0 ≤ 1 - a1 i - a2 i by linarith) (sub_nonneg.mpr hm1)]


/-! ### Example (1) -/

noncomputable def ex1 : Game (Fin 2) where
  D := fun _ => 1
  f := ![4/5, 3/10]
  g := ![1/2, 1/10]
  r := ![9/10, 3/20]
  θmin := 0
  Dpos := fun _ => one_pos
  gpos := fun i => by fin_cases i <;> norm_num
  θmin_gt := by norm_num

open Classical in
lemma ex1_Pi (t : ℝ) : Pi ex1 t =
    (if (1+t) * (1/2) < 4/5 then (1+t) * (1/2) - 9/10 else 0)
    + (if (1+t) * (1/10) < 3/10 then (1+t) * (1/10) - 3/20 else 0) := by
  classical
  simp [Pi, Fin.sum_univ_two, price, ex1]
  congr

lemma ex1_Pi_lo {t : ℝ} (h : t < 3/5) : Pi ex1 t = 3/5 * (1+t) - 21/20 := by
  rw [ex1_Pi, if_pos (by linarith), if_pos (by linarith)]; ring
lemma ex1_Pi_mid {t : ℝ} (h1 : 3/5 ≤ t) (h2 : t < 2) : Pi ex1 t = (1+t)/10 - 3/20 := by
  rw [ex1_Pi, if_neg (by linarith), if_pos (by linarith)]; ring
lemma ex1_Pi_hi {t : ℝ} (h : 2 ≤ t) : Pi ex1 t = 0 := by
  rw [ex1_Pi, if_neg (by linarith), if_neg (by linarith)]; simp

theorem ex1_unique (t1 t2 : ℝ) : IsSPNE ex1 t1 t2 ↔ t1 = 3/5 ∧ t2 = 3/5 := by
  have Θ_iff : ∀ t, t ∈ Θ ex1 ↔ 0 ≤ t := fun t => Iff.rfl
  have key : ∀ t1 t2, t1 < t2 → ¬ IsSPNE ex1 t1 t2 := by
    intro t1 t2 hlt hs
    obtain ⟨z, h1, _⟩ := (part_b ex1 t1 t2 hs.1 hs.2.1 hlt).mp hs
    have ht1 : 0 ≤ t1 := hs.1
    have : 2 ≤ t1 := by
      by_contra h; push Not at h
      rcases lt_or_ge t1 (3/5) with c | c
      · rw [ex1_Pi_lo c] at z; linarith
      · rw [ex1_Pi_mid c h] at z; linarith
    have := h1 1 (by rw [Θ_iff]; norm_num) (by linarith)
    rw [ex1_Pi_mid (by norm_num) (by norm_num)] at this
    norm_num at this
  have sym : ∀ θ, IsSPNE ex1 θ θ ↔ θ = 3/5 := by
    intro θ
    constructor
    · intro hs
      have hθ : 0 ≤ θ := hs.1
      obtain ⟨hnn, hh⟩ := (part_a ex1 θ hs.1).mp hs
      by_contra hne
      rcases lt_or_ge θ (3/5) with c | c
      · rw [ex1_Pi_lo c] at hnn; linarith
      · have c' : 3/5 < θ := lt_of_le_of_ne c (Ne.symm hne)
        rcases lt_or_ge θ 2 with d | d
        · have := hh ((θ + 3/5)/2) (by rw [Θ_iff]; linarith) (by linarith)
          rw [ex1_Pi_mid (by linarith) (by linarith), ex1_Pi_mid c d] at this
          linarith
        · have := hh 1 (by rw [Θ_iff]; norm_num) (by linarith)
          rw [ex1_Pi_hi d, ex1_Pi_mid (by norm_num) (by norm_num)] at this
          norm_num at this
    · rintro rfl
      refine (part_a ex1 _ (by rw [Θ_iff]; norm_num)).mpr ⟨?_, fun t ht hlt => ?_⟩
      · rw [ex1_Pi_mid (by norm_num) (by norm_num)]; norm_num
      · rw [ex1_Pi_lo hlt, ex1_Pi_mid (by norm_num) (by norm_num)]
        norm_num; linarith
  constructor
  · intro hs
    rcases lt_trichotomy t1 t2 with c | c | c
    · exact absurd hs (key _ _ c)
    · subst c; have := (sym t1).mp hs; exact ⟨this, this⟩
    · exact absurd ((swap_SPNE ex1).mp hs) (key _ _ c)
  · rintro ⟨rfl, rfl⟩; exact (sym _).mpr rfl

theorem ex1_values :
    U1 ex1 (3/5) (3/5) = 1/200 ∧ U2 ex1 (3/5) (3/5) = 1/200 ∧
    insCost ex1 (3/5) (3/5) = 24/25 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [U1_eq]; simp only [lt_irrefl, if_false, if_true]
    rw [ex1_Pi_mid (by norm_num) (by norm_num)]; norm_num
  · rw [U2_eq]; simp only [lt_irrefl, if_false, if_true]
    rw [ex1_Pi_mid (by norm_num) (by norm_num)]; norm_num
  · classical
    simp [insCost, Fin.sum_univ_two, w1, w2, price, ex1]
    norm_num

#print axioms part_a
#print axioms part_b
#print axioms part_c
#print axioms part_f
#print axioms ex1_unique
#print axioms ex1_values

end InsC2
