
namespace AggKink
open AggRDU Finset

noncomputable def w1 (s : ℝ) : ℝ := if s ≤ 1/2 then s / 2 else (3/2) * s - 1/2
noncomputable def w2 (s : ℝ) : ℝ := if s ≤ 1/2 then (3/2) * s else s / 2 + 1/2
def wid : ℝ → ℝ := fun t => t

def u1 : Fin 4 → ℝ := ![15, 12, 1, 0]
def u2 : Fin 4 → ℝ := ![5, 4, 3, 0]
def u0 : Fin 4 → ℝ := ![20, 16, 4, 0]

noncomputable def A (a b : ℝ) : ℝ := 2 * a + (2/3) * b
noncomputable def B (a b : ℝ) : ℝ := (2/3) * a + 2 * b

/-- the identity `V0 = min(A,B)` in decumulative coordinates -/
lemma min_identity (x y z : ℝ) (hxy : x ≤ y) (hyz : y ≤ z) :
    4 * x + 12 * y + 4 * z
      = min (A (3 * w1 x + 11 * w1 y + w1 z) (w2 x + w2 y + 3 * w2 z))
            (B (3 * w1 x + 11 * w1 y + w1 z) (w2 x + w2 y + 3 * w2 z)) := by
  have key : ∀ a b v : ℝ, (v = A a b ∧ a ≤ b) ∨ (v = B a b ∧ b ≤ a) → v = min (A a b) (B a b) := by
    rintro a b v (⟨h, hab⟩ | ⟨h, hab⟩)
    · rw [min_eq_left (by unfold A B; linarith), h]
    · rw [min_eq_right (by unfold A B; linarith), h]
  apply key
  unfold w1 w2 A B
  rcases le_or_gt y (1/2) with hy | hy
  · left
    have hx : x ≤ 1/2 := le_trans hxy hy
    rcases le_or_gt z (1/2) with hz | hz
    · simp only [hx, hy, hz, if_true]
      constructor <;> linarith
    · simp only [hx, hy, not_le.mpr hz, if_true, if_false]
      constructor <;> linarith
  · right
    have hz : ¬ z ≤ 1/2 := not_le.mpr (lt_of_lt_of_le hy hyz)
    rcases le_or_gt x (1/2) with hx | hx
    · simp only [hx, not_le.mpr hy, hz, if_true, if_false]
      constructor <;> linarith
    · simp only [not_le.mpr hx, not_le.mpr hy, hz, if_false]
      constructor <;> linarith

lemma Phi_strict (a b c d : ℝ) (h1 : c ≤ a) (h2 : d ≤ b) (h : c < a ∨ d < b) :
    min (A c d) (B c d) < min (A a b) (B a b) := by
  apply min_lt_min <;> simp only [A, B] <;> rcases h with h | h <;> linarith

lemma anti4 (a b c d : ℝ) (h1 : b ≤ a) (h2 : c ≤ b) (h3 : d ≤ c) :
    Antitone (![a, b, c, d] : Fin 4 → ℝ) := by
  rw [Fin.antitone_iff_succ_le]
  intro i; fin_cases i <;> simpa

def X (p : Fin 4 → ℝ) : ℝ := p 0
def Y (p : Fin 4 → ℝ) : ℝ := p 0 + p 1
def Z (p : Fin 4 → ℝ) : ℝ := p 0 + p 1 + p 2

lemma val (a b c : ℝ) (h1 : b ≤ a) (h2 : c ≤ b) (h3 : 0 ≤ c) (w : ℝ → ℝ) (h0 : w 0 = 0)
    (h1' : w 1 = 1) (p : Fin 4 → ℝ) (hp : IsLottery p) :
    V ![a, b, c, 0] w p = (a - b) * w (X p) + (b - c) * w (Y p) + c * w (Z p) := by
  rw [V_gaps _ (anti4 a b c 0 h1 h2 h3) w h0 h1' p hp.2, Fin.sum_univ_three]
  have e0 : univ.filter (· ≤ (0 : Fin 3).castSucc) = ({0} : Finset (Fin 4)) := by decide
  have e1 : univ.filter (· ≤ (1 : Fin 3).castSucc) = ({0, 1} : Finset (Fin 4)) := by decide
  have e2 : univ.filter (· ≤ (2 : Fin 3).castSucc) = ({0, 1, 2} : Finset (Fin 4)) := by decide
  have s2 : ∑ j ∈ ({0, 1} : Finset (Fin 4)), p j = Y p := sum_pair (by decide)
  have s3 : ∑ j ∈ ({0, 1, 2} : Finset (Fin 4)), p j = Z p := by
    rw [sum_insert (by decide), sum_pair (by decide)]; unfold Z; ring
  rw [e0, e1, e2, sum_singleton, s2, s3]
  show (0:ℝ) + ((a - b) * w (X p) + (b - c) * w (Y p) + (c - 0) * w (Z p)) = _
  ring

lemma chamber (p : Fin 4 → ℝ) (hp : IsLottery p) :
    0 ≤ X p ∧ X p ≤ Y p ∧ Y p ≤ Z p ∧ Z p ≤ 1 := by
  have h := hp.2; rw [Fin.sum_univ_four] at h
  have := hp.1 0; have := hp.1 1; have := hp.1 2; have := hp.1 3
  unfold X Y Z
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- values with all three weighting functions composed with a map `θ` of `[0,1]` -/
lemma sp_core (θ : ℝ → ℝ) (hθ : StrictMonoOn θ (Set.Icc 0 1)) (θ0 : θ 0 = 0) (θ1 : θ 1 = 1) :
    (∀ p, IsLottery p → V u0 (wid ∘ θ) p
        = min (A (V u1 (w1 ∘ θ) p) (V u2 (w2 ∘ θ) p)) (B (V u1 (w1 ∘ θ) p) (V u2 (w2 ∘ θ) p))) ∧
    (∀ p q, IsLottery p → IsLottery q →
      (V u1 (w1 ∘ θ) p = V u1 (w1 ∘ θ) q → V u2 (w2 ∘ θ) p = V u2 (w2 ∘ θ) q →
        V u0 (wid ∘ θ) p = V u0 (wid ∘ θ) q) ∧
      (V u1 (w1 ∘ θ) q ≤ V u1 (w1 ∘ θ) p → V u2 (w2 ∘ θ) q ≤ V u2 (w2 ∘ θ) p →
        (V u1 (w1 ∘ θ) q < V u1 (w1 ∘ θ) p ∨ V u2 (w2 ∘ θ) q < V u2 (w2 ∘ θ) p) →
        V u0 (wid ∘ θ) q < V u0 (wid ∘ θ) p)) := by
  have id : ∀ p, IsLottery p → V u0 (wid ∘ θ) p
        = min (A (V u1 (w1 ∘ θ) p) (V u2 (w2 ∘ θ) p)) (B (V u1 (w1 ∘ θ) p) (V u2 (w2 ∘ θ) p)) := by
    intro p hp
    obtain ⟨c0, c1, c2, c3⟩ := chamber p hp
    have mx : X p ∈ Set.Icc (0:ℝ) 1 := ⟨c0, by linarith⟩
    have my : Y p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have mz : Z p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, c3⟩
    have v1 : V u1 (w1 ∘ θ) p = 3 * w1 (θ (X p)) + 11 * w1 (θ (Y p)) + w1 (θ (Z p)) := by
      rw [u1, val 15 12 1 (by norm_num) (by norm_num) (by norm_num) _
        (by norm_num [θ0, w1]) (by norm_num [θ1, w1]) p hp]
      simp only [Function.comp]; ring
    have v2 : V u2 (w2 ∘ θ) p = w2 (θ (X p)) + w2 (θ (Y p)) + 3 * w2 (θ (Z p)) := by
      rw [u2, val 5 4 3 (by norm_num) (by norm_num) (by norm_num) _
        (by norm_num [θ0, w2]) (by norm_num [θ1, w2]) p hp]
      simp only [Function.comp]; ring
    have v0 : V u0 (wid ∘ θ) p = 4 * θ (X p) + 12 * θ (Y p) + 4 * θ (Z p) := by
      rw [u0, val 20 16 4 (by norm_num) (by norm_num) (by norm_num) _
        (by simp [θ0, wid]) (by simp [θ1, wid]) p hp]
      simp only [Function.comp, wid]; ring
    rw [v0, v1, v2]
    exact min_identity _ _ _ (hθ.monotoneOn mx my c1) (hθ.monotoneOn my mz c2)
  refine ⟨id, fun p q hp hq => ⟨fun a b => ?_, fun a b c => ?_⟩⟩
  · rw [id p hp, id q hq, a, b]
  · rw [id p hp, id q hq]; exact Phi_strict _ _ _ _ a b c

/-- gap vector of step `k` -/
def gap (k : Fin 3) : Fin 2 → ℝ := ![u1 k.castSucc - u1 k.succ, u2 k.castSucc - u2 k.succ]

/-- condition (R) -/
lemma condR : ∀ k : Fin 3, ∀ y : Fin 2 → ℝ, ∃ c : Fin 3 → ℝ, c k = 0 ∧ ∑ j, c j • gap j = y := by
  have g0 : gap 0 = ![3, 1] := by funext i; fin_cases i <;> simp [gap, u1, u2] <;> norm_num
  have g1 : gap 1 = ![11, 1] := by funext i; fin_cases i <;> simp [gap, u1, u2] <;> norm_num
  have g2 : gap 2 = ![1, 3] := by
    funext i; fin_cases i <;> simp [gap, u1, u2, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] <;> norm_num
  intro k y
  have sol : ∀ c0 c1 c2 : ℝ, 3 * c0 + 11 * c1 + c2 = y 0 → c0 + c1 + 3 * c2 = y 1 →
      ∑ j, (![c0, c1, c2] : Fin 3 → ℝ) j • gap j = y := by
    intro c0 c1 c2 h1 h2
    rw [Fin.sum_univ_three, g0, g1, g2]
    funext i
    fin_cases i
    · simp; linarith
    · simp; linarith
  fin_cases k
  · exact ⟨![0, (3 * y 0 - y 1) / 32, (11 * y 1 - y 0) / 32], rfl, sol _ _ _ (by ring) (by ring)⟩
  · exact ⟨![(3 * y 0 - y 1) / 8, 0, (3 * y 1 - y 0) / 8], rfl, sol _ _ _ (by ring) (by ring)⟩
  · exact ⟨![(11 * y 1 - y 0) / 8, (y 0 - 3 * y 1) / 8, 0], rfl, sol _ _ _ (by ring) (by ring)⟩

lemma unique_rep (a1 a2 b : ℝ) (h : ∀ x, u0 x = a1 * u1 x + a2 * u2 x + b) :
    a1 = 1 ∧ a2 = 1 ∧ b = 0 := by
  have e1 := h 1; have e2 := h 2; have e3 := h 3
  simp [u0, u1, u2] at e1 e2 e3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- agg:prop:kink (i) -/
theorem kink_i :
    (∀ k : Fin 3, ∀ y : Fin 2 → ℝ, ∃ c : Fin 3 → ℝ, c k = 0 ∧ ∑ j, c j • gap j = y) ∧
    (∀ p, IsLottery p → V u0 wid p
      = min (2 * V u1 w1 p + (2/3) * V u2 w2 p) ((2/3) * V u1 w1 p + 2 * V u2 w2 p)) ∧
    (∀ p q, IsLottery p → IsLottery q →
      (V u1 w1 p = V u1 w1 q → V u2 w2 p = V u2 w2 q → V u0 wid p = V u0 wid q) ∧
      (V u1 w1 q ≤ V u1 w1 p → V u2 w2 q ≤ V u2 w2 p →
        (V u1 w1 q < V u1 w1 p ∨ V u2 w2 q < V u2 w2 p) → V u0 wid q < V u0 wid p)) ∧
    (∀ x, u0 x = u1 x + u2 x) ∧
    (∀ a1 a2 b : ℝ, (∀ x, u0 x = a1 * u1 x + a2 * u2 x + b) → a1 = 1 ∧ a2 = 1 ∧ b = 0) ∧
    (∃ t ∈ Set.Icc (0:ℝ) 1, wid t ≠ w1 t) ∧ (∃ t ∈ Set.Icc (0:ℝ) 1, wid t ≠ w2 t) := by
  obtain ⟨a, b⟩ := sp_core (fun t => t) (fun x _ y _ h => h) rfl rfl
  refine ⟨condR, a, b, ?_, unique_rep, ⟨1/2, by norm_num, by norm_num [wid, w1]⟩,
    ⟨1/2, by norm_num, by norm_num [wid, w2]⟩⟩
  intro x; fin_cases x <;> simp [u0, u1, u2] <;> norm_num

/-! ### part (ii) -/

noncomputable def θ (t : ℝ) : ℝ := 1/2 + 4 * (t - 1/2) ^ 3
noncomputable def θ' (t : ℝ) : ℝ := 12 * (t - 1/2) ^ 2

lemma θ_strict : StrictMono θ := by
  intro a b h
  have : (a - 1/2) ^ 3 < (b - 1/2) ^ 3 :=
    (show Odd 3 by decide).strictMono_pow (by linarith)
  unfold θ; linarith

lemma θ_deriv (t : ℝ) : HasDerivAt θ (θ' t) t := by
  have h := ((((hasDerivAt_id t).sub_const (1/2 : ℝ)).pow 3).const_mul 4).const_add (1/2 : ℝ)
  refine (h.congr_deriv ?_)
  unfold θ'; simp only [id_eq]; push_cast; ring

lemma θ_half (t : ℝ) : θ t ≤ 1/2 ↔ t ≤ 1/2 := by
  have h : θ (1/2) = 1/2 := by norm_num [θ]
  conv_lhs => rw [← h]
  exact θ_strict.le_iff_le

lemma θ'_pos (t : ℝ) (h : t ≠ 1/2) : 0 < θ' t := by
  have : t - 1/2 ≠ 0 := sub_ne_zero.mpr h
  unfold θ'; positivity

lemma glue {f g f' g' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (c : ℝ) (h : f c = g c) (h' : f' c = g' c) (t : ℝ) :
    HasDerivAt (fun s => if s ≤ c then f s else g s) (if t ≤ c then f' t else g' t) t := by
  rcases lt_trichotomy t c with ht | ht | ht
  · rw [if_pos ht.le]
    refine (hf t).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ht] with s hs using if_pos hs.le
  · subst ht
    rw [if_pos le_rfl]
    have l : HasDerivWithinAt (fun s => if s ≤ t then f s else g s) (f' t) (Set.Iic t) t :=
      (hf t).hasDerivWithinAt.congr (fun s hs => if_pos hs) (if_pos le_rfl)
    have r : HasDerivWithinAt (fun s => if s ≤ t then f s else g s) (f' t) (Set.Ici t) t := by
      rw [h']
      refine (hg t).hasDerivWithinAt.congr (fun s hs => ?_) (by rw [if_pos le_rfl, h])
      rcases eq_or_lt_of_le (show t ≤ s from hs) with e | e
      · subst e; rw [if_pos le_rfl, h]
      · exact if_neg (not_le.mpr e)
    have := l.union r
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [if_neg (not_le.mpr ht)]
    refine (hg t).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht] with s hs using if_neg (not_le.mpr hs)

/-- a `C¹` function on the line with derivative zero exactly at `1/2` -/
def Good (w : ℝ → ℝ) : Prop :=
  ∃ w' : ℝ → ℝ, (∀ t, HasDerivAt w (w' t) t) ∧ Continuous w' ∧ w' (1/2) = 0 ∧
    (∀ t, t ≠ 1/2 → 0 < w' t) ∧ StrictMonoOn w (Set.Icc 0 1) ∧ w 0 = 0 ∧ w 1 = 1

lemma good_piece (m1 b1 m2 b2 : ℝ) (hm1 : 0 < m1) (hm2 : 0 < m2) (hc : m1 / 2 + b1 = m2 / 2 + b2)
    (w : ℝ → ℝ) (hw : ∀ s, w s = if s ≤ 1/2 then m1 * s + b1 else m2 * s + b2)
    (hmono : StrictMono w) (h0 : w (θ 0) = 0) (h1 : w (θ 1) = 1) : Good (w ∘ θ) := by
  refine ⟨fun t => if t ≤ 1/2 then m1 * θ' t else m2 * θ' t, ?_, ?_, ?_, ?_,
    (hmono.comp θ_strict).strictMonoOn _, h0, h1⟩
  · intro t
    have e : (w ∘ θ) = fun s => if s ≤ 1/2 then m1 * θ s + b1 else m2 * θ s + b2 := by
      funext s; simp only [Function.comp, hw, θ_half]
    rw [e]
    refine glue (fun t => ((θ_deriv t).const_mul m1).add_const b1)
      (fun t => ((θ_deriv t).const_mul m2).add_const b2) (1/2) ?_ ?_ t
    · have : θ (1/2) = 1/2 := by norm_num [θ]
      rw [this]; linarith
    · norm_num [θ']
  · have cθ : Continuous θ' := by unfold θ'; fun_prop
    refine Continuous.if_le (continuous_const.mul cθ) (continuous_const.mul cθ) continuous_id
      continuous_const (fun x hx => ?_)
    have hx' : x = 1/2 := hx
    rw [hx']; norm_num [θ']
  · norm_num [θ']
  · intro t ht
    beta_reduce
    split_ifs
    exacts [mul_pos hm1 (θ'_pos t ht), mul_pos hm2 (θ'_pos t ht)]

lemma w1_mono : StrictMono w1 := by
  intro a b h
  unfold w1; split_ifs <;> linarith

lemma w2_mono : StrictMono w2 := by
  intro a b h
  unfold w2; split_ifs <;> linarith

lemma θ0 : θ 0 = 0 := by norm_num [θ]
lemma θ1 : θ 1 = 1 := by norm_num [θ]

/-- agg:prop:kink (ii) -/
theorem kink_ii :
    Good (wid ∘ θ) ∧ Good (w1 ∘ θ) ∧ Good (w2 ∘ θ) ∧
    (∀ p q, IsLottery p → IsLottery q →
      (V u1 (w1 ∘ θ) p = V u1 (w1 ∘ θ) q → V u2 (w2 ∘ θ) p = V u2 (w2 ∘ θ) q →
        V u0 (wid ∘ θ) p = V u0 (wid ∘ θ) q) ∧
      (V u1 (w1 ∘ θ) q ≤ V u1 (w1 ∘ θ) p → V u2 (w2 ∘ θ) q ≤ V u2 (w2 ∘ θ) p →
        (V u1 (w1 ∘ θ) q < V u1 (w1 ∘ θ) p ∨ V u2 (w2 ∘ θ) q < V u2 (w2 ∘ θ) p) →
        V u0 (wid ∘ θ) q < V u0 (wid ∘ θ) p)) ∧
    (∃ t ∈ Set.Icc (0:ℝ) 1, (wid ∘ θ) t ≠ (w1 ∘ θ) t) ∧
    (∃ t ∈ Set.Icc (0:ℝ) 1, (wid ∘ θ) t ≠ (w2 ∘ θ) t) := by
  refine ⟨?_, ?_, ?_, (sp_core θ (θ_strict.strictMonoOn _) θ0 θ1).2,
    ⟨1/2, by norm_num, by norm_num [wid, w1, θ]⟩, ⟨1/2, by norm_num, by norm_num [wid, w2, θ]⟩⟩
  · exact good_piece 1 0 1 0 one_pos one_pos rfl wid (fun s => by simp [wid]) (fun a b h => h)
      (by simp [wid, θ0]) (by simp [wid, θ1])
  · refine good_piece (1/2) 0 (3/2) (-(1/2)) (by norm_num) (by norm_num) (by norm_num) w1
      (fun s => ?_) w1_mono (by rw [θ0]; norm_num [w1]) (by rw [θ1]; norm_num [w1])
    unfold w1; split_ifs <;> ring
  · refine good_piece (3/2) 0 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) w2
      (fun s => ?_) w2_mono (by rw [θ0]; norm_num [w2]) (by rw [θ1]; norm_num [w2])
    unfold w2; split_ifs <;> ring

end AggKink

#print axioms AggKink.kink_i
#print axioms AggKink.kink_ii
