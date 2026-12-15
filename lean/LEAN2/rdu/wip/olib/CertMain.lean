import Mathlib
import Cert

open Finset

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
noncomputable def check (K : List Pt) (Dg Dp : ℕ) (rem : List Pt) : Bool :=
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
    have hI1 : ∀ j ∈ Finset.Ico 0 b0, j < n ∧ xn j = rc Dc (A j) ∧ u (xn j) = rv Du (A j) := by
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
    have hfq := finish_mem _ _ _ _ _ _ _ _ _ _ hfin q hq
    obtain ⟨V, hV⟩ : ∃ V, V = ∑ j ∈ Finset.Ico 0 b0, (r j).1 * (A j).2
        + ∑ j ∈ Finset.Ico (b1+1) (b1+1+(n-b1-1)), (r j).1 * (A j).2 := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = ∑ j ∈ Finset.Ico 0 b0, (r j).2 * (A j).1
        + ∑ j ∈ Finset.Ico (b1+1) (b1+1+(n-b1-1)), (r j).2 * (A j).1 := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = (r b0).1 + ∑ j ∈ Finset.Ico (b0+1) (b0+1+(b1-b0)), (r j).1 := ⟨_, rfl⟩
    obtain ⟨P, hPdef⟩ : ∃ P, P = (r b0).2 + ∑ j ∈ Finset.Ico (b0+1) (b0+1+(b1-b0)), (r j).2 := ⟨_, rfl⟩
    have eV : 0 + sV ((List.range' 0 b0).map r) ((List.range' 0 b0).map A)
        + sV ((List.range' (b1+1) (n-b1-1)).map r) ((List.range' (b1+1) (n-b1-1)).map A) = V := by
      rw [hV, sV_range, sV_range, Nat.zero_add, Nat.zero_add]
    have eM : 0 + sM ((List.range' 0 b0).map r) ((List.range' 0 b0).map A)
        + sM ((List.range' (b1+1) (n-b1-1)).map r) ((List.range' (b1+1) (n-b1-1)).map A) = M := by
      rw [hM, sM_range, sM_range, Nat.zero_add, Nat.zero_add]
    have eG : (r b0).1 + sG ((List.range' (b0+1) (b1-b0)).map r) = G := by rw [hG, sG_range]
    have eP : (r b0).2 + sP ((List.range' (b0+1) (b1-b0)).map r) = P := by rw [hPdef, sP_range]
    rw [eV, eM, eG, eP] at hfq
    have hfq' : finQ K Dg Dp V M G P lo hi q = true := hfq
    have hblk : ∀ g : ℕ → ℕ, g b0 + ∑ j ∈ Finset.Ico (b0+1) (b0+1+(b1-b0)), g j
        = ∑ j ∈ Finset.Ico b0 (b1+1), g j := by
      intro g
      rw [show b0+1+(b1-b0) = b1+1 by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega : b0 < b1+1)]
    have hdecomp : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.range n, g j
        = (∑ j ∈ Finset.Ico 0 b0, g j) + (∑ j ∈ Finset.Ico b0 (b1+1), g j)
          + ∑ j ∈ Finset.Ico (b1+1) (b1+1+(n-b1-1)), g j := by
      intro g
      rw [show b1+1+(n-b1-1) = n by omega, Finset.range_eq_Ico,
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
      rw [hmr, hdecomp, hMsum _ hI1, hMsum _ hI3, hMblk, hM, Nat.cast_add]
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
      rw [hdecomp, hVsum _ hI1, hVsum _ hI3, hVblk, hV, Nat.cast_add]
      ring
    rw [hfx, hsumV, hum]
    linarith

end Cert
end LPB1
