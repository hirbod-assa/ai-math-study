/-
rdu:wmain, splitting criterion part 4: reduction to the band-from-index-2 form, the general
near-degenerate bound, attainment of the supremum of `F/W` over lists with `k` points
(compactness), the minimal strict maximiser, the blocked-atom analysis and the splitting
criterion: `ρ_{k+1} > ρ_k` for every `k ≥ n₀`.
-/
import WSplit3

open Finset
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace WMain
open LPB1

section setting
variable {B p ts γ η cs L δ0 : ℝ} {g gd : ℝ → ℝ}

lemma S_le_S2 (hp : 0 < p) (hpts : p < ts) (hts : ts < 1) {n : ℕ} {x S : ℕ → ℝ}
    (h : IsLR B (Tset p ts) n x S) : ∀ i, 2 ≤ i → i < n → S i ≤ S 2 := by
  intro i hi hin
  induction i, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih => exact le_trans (h.Santi i (by omega) hin) (ih (by omega))

/-- every list is equivalent (same `F`, `W`) to one whose levels from index 2 lie in the band -/
lemma band_reduce (hp : 0 < p) (hpts : p < ts) (hts : ts < 1) (e : ℝ → ℝ) (he : e 0 = 0) :
    ∀ n (x S : ℕ → ℝ), IsLR B (Tset p ts) n x S → ∃ m x' S', IsLR B (Tset p ts) m x' S' ∧
      Ff g e m x' S' = Ff g e n x S ∧ Wf m x' S' = Wf n x S ∧ ∀ i, 2 ≤ i → i < m → S' i ≤ p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x S h
    by_cases hc : 3 ≤ n ∧ p < S 2
    · obtain ⟨hn3, hS2⟩ := hc
      have hS2T := h.Smem 2 (by omega) (by omega)
      have hS2ts : S 2 = ts := by
        rcases hS2T with h1 | h1
        · exact absurd h1.2 (not_le.2 hS2)
        · exact Set.mem_singleton_iff.1 h1
      have hS1 : S 1 = S (1+1) := by
        apply le_antisymm
        · rw [show 1 + 1 = 2 from rfl, hS2ts]; exact T_le_ts hp hpts (h.Smem 1 le_rfl (by omega))
        · exact h.Santi 1 le_rfl (by omega)
      have hdel := Ff_del g e he (n := n) (i := 1) (x := x) (S := S) le_rfl (by omega)
        (Or.inr (Or.inl ⟨by omega, hS1⟩))
      obtain ⟨m, x', S', h', hF, hW, hb⟩ := ih (n-1) (by omega) _ _ (IsLR_del h le_rfl (by omega))
      exact ⟨m, x', S', h', hF.trans hdel.1, hW.trans hdel.2, hb⟩
    · refine ⟨n, x, S, h, rfl, rfl, ?_⟩
      intro i hi hin
      have hn3 : 3 ≤ n := by omega
      have : S 2 ≤ p := by
        by_contra hh; exact hc ⟨hn3, not_le.1 hh⟩
      exact le_trans (S_le_S2 hp hpts hts h i hi hin) this

/-- general near-degenerate bound -/
theorem nd_general (hd : ∀ x, HasDerivAt g (gd x) x)
    (hlip : ∀ x ∈ Set.Icc 0 B, ∀ y ∈ Set.Icc 0 B, |gd x - gd y| ≤ L * |x - y|)
    (hp : 0 < p) (hpts : p < ts) (hts : ts < 1) (hγ : 0 < γ) (hη : 0 ≤ η) (hcs : 0 < cs)
    (hδ0 : 0 < δ0) (hL : 0 ≤ L)
    (H0 : ∀ x y, 0 ≤ x → x ≤ y → y ≤ B → g y - g x - gd x * (y - x) ≤ (γ - δ0) * (y - x))
    {n : ℕ} {x S : ℕ → ℝ} (h : IsLR B (Tset p ts) n x S) :
    Ff g (chat γ η cs ts) n x S ≤
      -(min δ0 (cs / ts)) * Wf n x S + L * (3 / (2 * ts) + 1 / 2) * (Wf n x S) ^ 2 := by
  have he : chat γ η cs ts 0 = 0 := by
    unfold chat; rw [if_neg (by intro e; linarith)]; ring
  obtain ⟨m, x', S', h', hF, hW, hb⟩ := band_reduce (g := g) hp hpts hts _ he n x S h
  rw [← hF, ← hW]
  exact nd_bound hd hlip hp hpts hts hγ hη hcs hδ0 hL H0 h' hb

end setting

/-! ### Compactness -/

/-- a continuous cost that agrees with `ĉ` on `T` -/
noncomputable def chatC (p γ η cs ts : ℝ) (s : ℝ) : ℝ :=
  γ * s + η * s ^ 2 + (cs - γ * ts - η * ts ^ 2) * min 1 (max 0 ((s - p) / (ts - p)))

lemma chatC_eq {p γ η cs ts : ℝ} (hpts : p < ts) (s : ℝ) (hs : s ∈ Tset p ts) :
    chatC p γ η cs ts s = chat γ η cs ts s := by
  unfold chatC chat
  rcases hs with hs | hs
  · have h1 : (s - p) / (ts - p) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (by linarith)
    rw [if_neg (by intro e; linarith [hs.2]), max_eq_left h1, min_eq_right zero_le_one]; ring
  · rw [Set.mem_singleton_iff.1 hs, if_pos rfl, div_self (by linarith : ts - p ≠ 0),
      max_eq_right zero_le_one, min_self]; ring

lemma chatC_cont (p γ η cs ts : ℝ) : Continuous (chatC p γ η cs ts) := by
  unfold chatC; fun_prop

lemma Ff_congr_e {B : ℝ} {T : Set ℝ} (g e e' : ℝ → ℝ) (hee : ∀ s ∈ T, e s = e' s) {n : ℕ}
    {x S : ℕ → ℝ} (h : IsLR B T n x S) : Ff g e n x S = Ff g e' n x S := by
  unfold Ff Lam
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_Ico.1 hi
  rw [hee _ (h.Smem i hi'.1 hi'.2)]

lemma Ff_cont (g e : ℝ → ℝ) (hg : Continuous g) (he : Continuous e) (k : ℕ) :
    Continuous (fun q : (ℕ → ℝ) × (ℕ → ℝ) => Ff g e k q.1 q.2) := by
  unfold Ff Wf Lam; fun_prop

lemma Wf_cont (k : ℕ) : Continuous (fun q : (ℕ → ℝ) × (ℕ → ℝ) => Wf k q.1 q.2) := by
  unfold Wf Lam; fun_prop

/-- normalisation: coordinates from `k` on set to `0` -/
def nrm (k : ℕ) (f : ℕ → ℝ) : ℕ → ℝ := fun i => if i < k then f i else 0

lemma Lam_nrm (φ ψ : ℝ → ℝ) (k : ℕ) (x S : ℕ → ℝ) :
    Lam φ ψ k (nrm k x) (nrm k S) = Lam φ ψ k x S := by
  unfold Lam nrm
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_Ico.1 hi
  rw [if_pos hi'.2, if_pos hi'.2, if_pos (by omega)]

lemma nrm_props {B : ℝ} {T : Set ℝ} (g e : ℝ → ℝ) {k : ℕ} {x S : ℕ → ℝ} (h : IsLR B T k x S) :
    IsLR B T k (nrm k x) (nrm k S) ∧ Ff g e k (nrm k x) (nrm k S) = Ff g e k x S ∧
      Wf k (nrm k x) (nrm k S) = Wf k x S := by
  have hk := h.pos
  have hW : Wf k (nrm k x) (nrm k S) = Wf k x S := Lam_nrm id id k x S
  refine ⟨⟨hk, ?_, ?_, ?_, ?_, ?_⟩, ?_, hW⟩
  · intro i hi; unfold nrm; rw [if_pos hi]; exact h.xmem i hi
  · intro i j hij hj; unfold nrm; rw [if_pos hj, if_pos (by omega)]; exact h.xmono i j hij hj
  · unfold nrm; rw [if_pos (by omega)]; exact h.S0
  · intro i hi1 hi; unfold nrm; rw [if_pos hi]; exact h.Smem i hi1 hi
  · intro i hi1 hi; unfold nrm; rw [if_pos hi, if_pos (by omega)]; exact h.Santi i hi1 hi
  · unfold Ff; rw [hW, Lam_nrm, Lam_nrm]
    unfold nrm; rw [if_pos (by omega)]

def Kset (B : ℝ) (T : Set ℝ) (k : ℕ) (w1 : ℝ) : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
  {q | (∀ i, i < k → q.1 i ∈ Set.Icc 0 B) ∧ (∀ i j, i ≤ j → j < k → q.1 i ≤ q.1 j) ∧
    q.2 0 = 1 ∧ (∀ i, 1 ≤ i → i < k → q.2 i ∈ T) ∧ (∀ i, 1 ≤ i → i + 1 < k → q.2 (i+1) ≤ q.2 i) ∧
    (∀ i, k ≤ i → q.1 i = 0) ∧ (∀ i, k ≤ i → q.2 i = 0) ∧ w1 ≤ Wf k q.1 q.2}

lemma isClosed_imp {P : Prop} {f : ((ℕ → ℝ) × (ℕ → ℝ)) → Prop}
    (h : P → IsClosed {q | f q}) : IsClosed {q | P → f q} := by
  by_cases hP : P
  · simpa [hP] using h hP
  · simp [hP]

lemma isClosed_all {f : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → Prop}
    (h : ∀ i, IsClosed {q | f i q}) : IsClosed {q | ∀ i, f i q} := by
  rw [Set.setOf_forall]; exact isClosed_iInter h

lemma isCompact_Kset {B : ℝ} {T : Set ℝ} (hB : 0 ≤ B) (hTc : IsClosed T)
    (hT : T ⊆ Set.Icc 0 1) (k : ℕ) (hk : 1 ≤ k) (w1 : ℝ) : IsCompact (Kset B T k w1) := by
  have c1 : ∀ i, Continuous (fun q : (ℕ → ℝ) × (ℕ → ℝ) => q.1 i) := by intro i; fun_prop
  have c2 : ∀ i, Continuous (fun q : (ℕ → ℝ) × (ℕ → ℝ) => q.2 i) := by intro i; fun_prop
  have hcl : IsClosed (Kset B T k w1) := by
    unfold Kset
    simp only [Set.setOf_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))))
    · exact isClosed_all fun i => isClosed_imp fun _ => isClosed_Icc.preimage (c1 i)
    · exact isClosed_all fun i => isClosed_all fun j => isClosed_imp fun _ =>
        isClosed_imp fun _ => isClosed_le (c1 i) (c1 j)
    · exact isClosed_eq (c2 0) continuous_const
    · exact isClosed_all fun i => isClosed_imp fun _ => isClosed_imp fun _ =>
        hTc.preimage (c2 i)
    · exact isClosed_all fun i => isClosed_imp fun _ => isClosed_imp fun _ =>
        isClosed_le (c2 (i+1)) (c2 i)
    · exact isClosed_all fun i => isClosed_imp fun _ => isClosed_eq (c1 i) continuous_const
    · exact isClosed_all fun i => isClosed_imp fun _ => isClosed_eq (c2 i) continuous_const
    · exact isClosed_le continuous_const (Wf_cont k)
  have hbox : IsCompact ((Set.univ.pi fun _ : ℕ => Set.Icc (0:ℝ) B) ×ˢ
      (Set.univ.pi fun _ : ℕ => Set.Icc (0:ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  apply hbox.of_isClosed_subset hcl
  intro q hq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq
  refine ⟨fun i _ => ?_, fun i _ => ?_⟩
  · by_cases hi : i < k
    · exact h1 i hi
    · rw [h6 i (by omega)]; exact ⟨le_rfl, hB⟩
  · by_cases hi : i < k
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · show q.2 0 ∈ Set.Icc 0 1; rw [h3]; exact ⟨zero_le_one, le_rfl⟩
      · exact hT (h4 i hi0 hi)
    · show q.2 i ∈ Set.Icc 0 1; rw [h7 i (by omega)]; exact ⟨le_rfl, zero_le_one⟩

end WMain
