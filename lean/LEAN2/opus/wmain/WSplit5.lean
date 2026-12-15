/-
rdu:wmain, splitting criterion part 5: attainment of `max F/W` over lists with `k` points, and the
splitting criterion (Step 2-5): for every `k ≥ n₀` there is a list with `k+1` points whose ratio
exceeds the maximal ratio over lists with `k` points.
-/
import WSplit4

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain
open LPB1

section crit
variable {B p ts γ η cs L δ0 : ℝ} {g gd : ℝ → ℝ}
  (hd : ∀ x, HasDerivAt g (gd x) x)
  (hlip : ∀ x ∈ Set.Icc 0 B, ∀ y ∈ Set.Icc 0 B, |gd x - gd y| ≤ L * |x - y|)
  (hB : 0 ≤ B) (hp : 0 < p) (hpts : p < ts) (hts : ts < 1) (hγ : 0 < γ) (hη : 0 < η)
  (hcs : 0 < cs) (hδ0 : 0 < δ0) (hL : 0 ≤ L)
  (H0 : ∀ x y, 0 ≤ x → x ≤ y → y ≤ B → g y - g x - gd x * (y - x) ≤ (γ - δ0) * (y - x))
include hd hlip hB hp hpts hts hγ hη hcs hδ0 hL H0

theorem attain (k : ℕ) {x0 S0 : ℕ → ℝ} (h0 : IsLR B (Tset p ts) k x0 S0)
    (hF0 : 0 < Ff g (chat γ η cs ts) k x0 S0) :
    ∃ xh Sh, IsLR B (Tset p ts) k xh Sh ∧ 0 < Wf k xh Sh ∧ 0 < Ff g (chat γ η cs ts) k xh Sh ∧
      ∀ x S, IsLR B (Tset p ts) k x S →
        Ff g (chat γ η cs ts) k x S * Wf k xh Sh ≤ Ff g (chat γ η cs ts) k xh Sh * Wf k x S := by
  have hts0 : 0 < ts := by linarith
  set κ := min δ0 (cs / ts) with hκ
  have hκ0 : 0 < κ := lt_min hδ0 (div_pos hcs hts0)
  set Cq := L * (3 / (2 * ts) + 1 / 2) with hCq
  have hCq0 : 0 ≤ Cq := mul_nonneg hL (by positivity)
  set w1 := κ / (Cq + 1) with hw1
  have hw10 : 0 < w1 := div_pos hκ0 (by linarith)
  have hsmall : ∀ x S, IsLR B (Tset p ts) k x S → Wf k x S ≤ w1 →
      Ff g (chat γ η cs ts) k x S ≤ 0 := by
    intro x S h hW
    have hnd := nd_general hd hlip hp hpts hts hγ hη.le hcs hδ0 hL H0 h
    rw [← hκ, ← hCq] at hnd
    have hW0 := W_nonneg hp hpts hts h
    have h1 : (Cq + 1) * Wf k x S ≤ κ := by
      rw [hw1, le_div_iff₀ (by linarith)] at hW; linarith
    have h2 : Cq * Wf k x S ^ 2 ≤ κ * Wf k x S := by
      have h3 : (Cq + 1) * Wf k x S * Wf k x S ≤ κ * Wf k x S := mul_le_mul_of_nonneg_right h1 hW0
      nlinarith [sq_nonneg (Wf k x S)]
    linarith
  have hk := h0.pos
  have hW0big : w1 < Wf k x0 S0 := by
    by_contra hc; push_neg at hc; linarith [hsmall x0 S0 h0 hc]
  have hTc : IsClosed (Tset p ts) := isClosed_Icc.union isClosed_singleton
  have hKc := isCompact_Kset hB hTc (Tset_sub hp hpts hts) k hk w1
  have memK : ∀ x S, IsLR B (Tset p ts) k x S → w1 ≤ Wf k x S →
      (nrm k x, nrm k S) ∈ Kset B (Tset p ts) k w1 := by
    intro x S h hW
    obtain ⟨h', -, hW'⟩ := nrm_props g (chat γ η cs ts) h
    refine ⟨h'.xmem, h'.xmono, h'.S0, h'.Smem, h'.Santi, ?_, ?_, ?_⟩
    · intro i hi; show nrm k x i = 0; unfold nrm; rw [if_neg (by omega)]
    · intro i hi; show nrm k S i = 0; unfold nrm; rw [if_neg (by omega)]
    · show w1 ≤ Wf k (nrm k x) (nrm k S); rw [hW']; exact hW
  have LRofK : ∀ q ∈ Kset B (Tset p ts) k w1, IsLR B (Tset p ts) k q.1 q.2 := by
    intro q hq; exact ⟨hk, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩
  set r : (ℕ → ℝ) × (ℕ → ℝ) → ℝ :=
    fun q => Ff g (chatC p γ η cs ts) k q.1 q.2 / Wf k q.1 q.2 with hrdef
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hrc : ContinuousOn r (Kset B (Tset p ts) k w1) := by
    apply ContinuousOn.div (Ff_cont g _ hgc (chatC_cont p γ η cs ts) k).continuousOn
      (Wf_cont k).continuousOn
    intro q hq; exact ne_of_gt (lt_of_lt_of_le hw10 hq.2.2.2.2.2.2.2)
  obtain ⟨qh, hqhK, hmax⟩ := hKc.exists_isMaxOn ⟨_, memK x0 S0 h0 hW0big.le⟩ hrc
  have hmax' := isMaxOn_iff.mp hmax
  have hFeq : ∀ x S, IsLR B (Tset p ts) k x S →
      Ff g (chatC p γ η cs ts) k x S = Ff g (chat γ η cs ts) k x S :=
    fun x S h => Ff_congr_e g _ _ (chatC_eq hpts) h
  have hqh := LRofK qh hqhK
  have hWh : w1 ≤ Wf k qh.1 qh.2 := hqhK.2.2.2.2.2.2.2
  have hWh0 : 0 < Wf k qh.1 qh.2 := lt_of_lt_of_le hw10 hWh
  have hrq : r qh = Ff g (chat γ η cs ts) k qh.1 qh.2 / Wf k qh.1 qh.2 := by
    simp only [hrdef]; rw [hFeq _ _ hqh]
  have hrx : ∀ x S, IsLR B (Tset p ts) k x S →
      r (nrm k x, nrm k S) = Ff g (chat γ η cs ts) k x S / Wf k x S := by
    intro x S h
    obtain ⟨-, hFn, hWn⟩ := nrm_props g (chatC p γ η cs ts) h
    simp only [hrdef]; rw [hFn, hWn, hFeq x S h]
  have hW0pos : 0 < Wf k x0 S0 := lt_trans hw10 hW0big
  have hFh : 0 < Ff g (chat γ η cs ts) k qh.1 qh.2 := by
    have h1 := hmax' _ (memK x0 S0 h0 hW0big.le)
    rw [hrx x0 S0 h0, hrq] at h1
    have : 0 < Ff g (chat γ η cs ts) k x0 S0 / Wf k x0 S0 := div_pos hF0 hW0pos
    have := lt_of_lt_of_le this h1
    rwa [div_pos_iff_of_pos_right hWh0] at this
  refine ⟨qh.1, qh.2, hqh, hWh0, hFh, ?_⟩
  intro x S h
  by_cases hW : w1 ≤ Wf k x S
  · have hm := hmax' _ (memK x S h hW)
    rw [hrx x S h, hrq] at hm
    have hWx : 0 < Wf k x S := lt_of_lt_of_le hw10 hW
    rw [div_le_div_iff₀ hWx hWh0] at hm
    exact hm
  · push_neg at hW
    have h1 := hsmall x S h hW.le
    have hWx := W_nonneg hp hpts hts h
    have h2 : Ff g (chat γ η cs ts) k x S * Wf k qh.1 qh.2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 hWh0.le
    have h3 : 0 ≤ Ff g (chat γ η cs ts) k qh.1 qh.2 * Wf k x S := mul_nonneg hFh.le hWx
    linarith

end crit

/-- padding to any larger number of points -/
lemma padN {B p ts : ℝ} (hp : 0 < p) (hpts : p < ts) (hts : ts < 1) (g e : ℝ → ℝ) (he : e 0 = 0) :
    ∀ d m (x S : ℕ → ℝ), IsLR B (Tset p ts) m x S → ∃ x' S', IsLR B (Tset p ts) (m+d) x' S' ∧
      Ff g e (m+d) x' S' = Ff g e m x S ∧ Wf (m+d) x' S' = Wf m x S := by
  intro d
  induction d with
  | zero => intro m x S h; exact ⟨x, S, h, rfl, rfl⟩
  | succ d ih =>
    intro m x S h
    obtain ⟨x', S', h', hF, hW⟩ := ih m x S h
    have hm := h'.pos
    obtain ⟨h'', hF', hW'⟩ := pad_props g e he (Or.inl ⟨le_rfl, hp.le⟩)
      (fun s hs => (Tset_sub hp hpts hts hs).1) h' (x' (m + d - 1)) le_rfl
      (h'.xmem _ (by omega)).2
    exact ⟨_, _, by rw [← add_assoc]; exact h'', by rw [← add_assoc, hF', hF],
      by rw [← add_assoc, hW', hW]⟩

end WMain
