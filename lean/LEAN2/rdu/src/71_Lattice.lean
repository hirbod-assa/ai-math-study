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
