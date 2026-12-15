section Prospect

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- capacity (CREDIT l.12): `v ∅ = 0`, `v S = 1`, monotone (values in `[0,1]` follow) -/
structure IsCapacity (v : Finset S → ℝ) : Prop where
  empty : v ∅ = 0
  univ : v univ = 1
  mono : ∀ A B, A ⊆ B → v A ≤ v B

lemma IsCapacity.nonneg {v : Finset S → ℝ} (hv : IsCapacity v) (A : Finset S) : 0 ≤ v A :=
  hv.empty ▸ hv.mono ∅ A (empty_subset A)

lemma IsCapacity.le_one {v : Finset S → ℝ} (hv : IsCapacity v) (A : Finset S) : v A ≤ 1 :=
  hv.univ ▸ hv.mono A Finset.univ (subset_univ A)

/-- conjugate `v̄(A) = 1 - v(S \ A)` -/
def conj (v : Finset S → ℝ) (A : Finset S) : ℝ := 1 - v (univ \ A)

/-- indicator `1_A` -/
def ind (A : Finset S) (s : S) : ℝ := if s ∈ A then 1 else 0

/-- prospect theory under uncertainty, linear utility: `V(X) = C_{v+}(X^+) - λ C_{v-}(X^-)` -/
noncomputable def PT (vp vm : Finset S → ℝ) (lam : ℝ) (X : S → ℝ) : ℝ :=
  choquet vp (fun s => max (X s) 0) - lam * choquet vm (fun s => max (-X s) 0)

/-- AC convexity (CREDIT l.247) -/
def ACConvex (V : (S → ℝ) → ℝ) : Prop :=
  ∀ X Y : S → ℝ, AntiComonotonic X Y → V X = V Y → ∀ α : ℝ, 0 < α → α < 1 →
    V X ≤ V (fun s => α * X s + (1 - α) * Y s)

/-- AC superadditivity (CREDIT l.247) -/
def ACSuperadditive (V : (S → ℝ) → ℝ) : Prop :=
  ∀ X Y : S → ℝ, AntiComonotonic X Y → V X + V Y ≤ V (X + Y)

lemma compl_compl' (A : Finset S) : univ \ (univ \ A) = A := by
  rw [sdiff_sdiff_right_self, inf_eq_inter, univ_inter]

lemma ind_nonneg (A : Finset S) (s : S) : 0 ≤ ind A s := by unfold ind; split_ifs <;> norm_num

lemma ind_union {A B : Finset S} (hAB : Disjoint A B) (s : S) :
    ind (A ∪ B) s = ind A s + ind B s := by
  unfold ind
  by_cases ha : s ∈ A
  · have hb : s ∉ B := Finset.disjoint_left.mp hAB ha
    simp [ha, hb]
  · by_cases hb : s ∈ B <;> simp [ha, hb]

lemma ind_compl (A : Finset S) (s : S) : ind (univ \ A) s = 1 - ind A s := by
  unfold ind; by_cases ha : s ∈ A <;> simp [ha]

/-! ### Choquet integrals of two-valued acts -/

lemma choquet_tv (W : Finset S → ℝ) (hW : W ∅ = 0) (A : Finset S) (x y : ℝ) (hxy : y ≤ x) :
    choquet W (fun s => if s ∈ A then x else y) = y * W univ + (x - y) * W A := by
  set X : S → ℝ := fun s => if s ∈ A then x else y with hXdef
  have ha : ∀ s, y - 1 < X s := by intro s; simp only [X]; split_ifs <;> linarith
  have hb : ∀ s, X s ≤ x := by intro s; simp only [X]; split_ifs <;> linarith
  rw [choquet_eq_interval W hW X (y-1) x ha hb]
  have hii := ii_upper W X
  have e := intervalIntegral.integral_add_adjacent_intervals (hii (y-1) y) (hii y x)
  have I1 : ∫ t in (y-1)..y, W (upper X t) = (y - (y-1)) * W univ := by
    apply integral_const_of_Ioo (by linarith)
    intro t ht; congr 1; ext s
    simp only [upper, X, mem_filter, mem_univ, true_and, iff_true]
    split_ifs <;> linarith [ht.2]
  have I2 : ∫ t in y..x, W (upper X t) = (x - y) * W A := by
    apply integral_const_of_Ioo hxy
    intro t ht; congr 1; ext s
    simp only [upper, X, mem_filter, mem_univ, true_and]
    split_ifs with h
    · simp only [h, iff_true]; linarith [ht.2]
    · simp only [h, iff_false, not_lt]; linarith [ht.1]
  rw [← e, I1, I2]; ring

lemma choquet_const (W : Finset S → ℝ) (hW : W ∅ = 0) (c : ℝ) :
    choquet W (fun _ => c) = c * W univ := by
  have := choquet_tv W hW ∅ c c le_rfl
  simpa [hW] using this

lemma choquet_up (W : Finset S → ℝ) (hW : IsCapacity W) (A : Finset S) (X : S → ℝ) (c a : ℝ)
    (ha : 0 ≤ a) (hX : ∀ s, X s = c + a * ind A s) : choquet W X = c + a * W A := by
  have : X = fun s => if s ∈ A then c + a else c := by
    funext s; rw [hX]; simp only [ind]; split_ifs <;> ring
  rw [this, choquet_tv W hW.empty A _ _ (by linarith), hW.univ]; ring

lemma choquet_dn (W : Finset S → ℝ) (hW : IsCapacity W) (A : Finset S) (X : S → ℝ) (c a : ℝ)
    (ha : 0 ≤ a) (hX : ∀ s, X s = c + (-a) * ind A s) : choquet W X = c - a * conj W A := by
  have : X = fun s => if s ∈ univ \ A then c else c - a := by
    funext s; rw [hX]; simp only [ind, mem_sdiff, mem_univ, true_and]
    by_cases h : s ∈ A <;> simp [h] <;> ring
  rw [this, choquet_tv W hW.empty _ _ _ (by linarith), hW.univ]; unfold conj; ring

/-! ### The functional `V` on simple acts -/

variable {vp vm : Finset S → ℝ} {lam : ℝ}

lemma PT_nonneg (hvm : vm ∅ = 0) (X : S → ℝ) (hX : ∀ s, 0 ≤ X s) :
    PT vp vm lam X = choquet vp X := by
  unfold PT
  have h1 : (fun s => max (X s) 0) = X := funext fun s => max_eq_left (hX s)
  have h2 : (fun s => max (-X s) 0) = fun _ => (0:ℝ) :=
    funext fun s => max_eq_right (by linarith [hX s])
  rw [h1, h2, choquet_const vm hvm]; ring

lemma PT_nonpos (hvp : vp ∅ = 0) (X Z : S → ℝ) (hZ : ∀ s, 0 ≤ Z s) (hX : ∀ s, X s = - Z s) :
    PT vp vm lam X = - lam * choquet vm Z := by
  unfold PT
  have h1 : (fun s => max (X s) 0) = fun _ => (0:ℝ) :=
    funext fun s => max_eq_right (by rw [hX]; linarith [hZ s])
  have h2 : (fun s => max (-X s) 0) = Z := funext fun s => by rw [hX, neg_neg]; exact max_eq_left (hZ s)
  rw [h1, h2, choquet_const vp hvp]; ring

lemma PT_up (hvp : IsCapacity vp) (hvm : IsCapacity vm) (A : Finset S) (X : S → ℝ) (c a : ℝ)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hX : ∀ s, X s = c + a * ind A s) :
    PT vp vm lam X = c + a * vp A := by
  rw [PT_nonneg hvm.empty X (fun s => by rw [hX]; have := ind_nonneg A s; positivity)]
  exact choquet_up vp hvp A X c a ha hX

lemma PT_dn (hvp : IsCapacity vp) (hvm : IsCapacity vm) (A : Finset S) (X : S → ℝ) (c a : ℝ)
    (ha : 0 ≤ a) (hac : a ≤ c) (hX : ∀ s, X s = c + (-a) * ind A s) :
    PT vp vm lam X = c - a * conj vp A := by
  rw [PT_nonneg hvm.empty X (fun s => by
    rw [hX]; unfold ind; split_ifs <;> linarith)]
  exact choquet_dn vp hvp A X c a ha hX

lemma PT_nup (hvp : IsCapacity vp) (hvm : IsCapacity vm) (A : Finset S) (X : S → ℝ) (c a : ℝ)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hX : ∀ s, X s = -(c + a * ind A s)) :
    PT vp vm lam X = - lam * (c + a * vm A) := by
  rw [PT_nonpos hvp.empty X (fun s => c + a * ind A s)
    (fun s => by have := ind_nonneg A s; positivity) hX]
  rw [choquet_up vm hvm A _ c a ha (fun s => rfl)]

lemma PT_ndn (hvp : IsCapacity vp) (hvm : IsCapacity vm) (A : Finset S) (X : S → ℝ) (c a : ℝ)
    (ha : 0 ≤ a) (hac : a ≤ c) (hX : ∀ s, X s = -(c + (-a) * ind A s)) :
    PT vp vm lam X = - lam * (c - a * conj vm A) := by
  rw [PT_nonpos hvp.empty X (fun s => c + (-a) * ind A s)
    (fun s => by unfold ind; split_ifs <;> linarith) hX]
  rw [choquet_dn vm hvm A _ c a ha (fun s => rfl)]

lemma PT_mixed (hvp : IsCapacity vp) (hvm : IsCapacity vm) (A : Finset S) (X : S → ℝ) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : ∀ s, X s = if s ∈ A then x else -y) :
    PT vp vm lam X = x * vp A - lam * (y * vm (univ \ A)) := by
  unfold PT
  rw [choquet_up vp hvp A _ 0 x hx (fun s => by
        rw [hX]; unfold ind; split_ifs
        · rw [max_eq_left hx]; ring
        · rw [max_eq_right (by linarith)]; ring),
      choquet_up vm hvm (univ \ A) _ 0 y hy (fun s => by
        rw [hX, ind_compl]; unfold ind; split_ifs
        · rw [max_eq_right (by linarith)]; ring
        · rw [max_eq_left (by linarith)]; ring)]
  ring

/-! ### Test pairs -/

lemma ac_ind (A B : Finset S) (hAB : Disjoint A B) (X Y : S → ℝ) (c d a b : ℝ) (hab : 0 ≤ a * b)
    (hX : ∀ s, X s = c + a * ind A s) (hY : ∀ s, Y s = d + b * ind B s) : AntiComonotonic X Y := by
  unfold AntiComonotonic Comonotonic
  intro s t
  have h1 : ¬ (s ∈ A ∧ s ∈ B) := fun h => Finset.disjoint_left.mp hAB h.1 h.2
  have h2 : ¬ (t ∈ A ∧ t ∈ B) := fun h => Finset.disjoint_left.mp hAB h.1 h.2
  have key : (ind A s - ind A t) * (ind B s - ind B t) ≤ 0 := by
    unfold ind
    by_cases hs : s ∈ A <;> by_cases ht : t ∈ A <;> by_cases hs' : s ∈ B <;> by_cases ht' : t ∈ B <;>
      simp only [hs, ht, hs', ht', ↓reduceIte] <;> (try norm_num) <;> tauto
  show 0 ≤ (X s - X t) * (-Y s - -Y t)
  rw [hX, hX, hY, hY]
  have e : (c + a * ind A s - (c + a * ind A t)) * (-(d + b * ind B s) - -(d + b * ind B t))
      = - (a * b) * ((ind A s - ind A t) * (ind B s - ind B t)) := by ring
  rw [e]; nlinarith

lemma ac_const (X Y : S → ℝ) (c : ℝ) (hX : ∀ s, X s = c) : AntiComonotonic X Y := by
  unfold AntiComonotonic Comonotonic; intro s t; rw [hX, hX]; simp

/-- one AC-convexity test with `α = 1/2` -/
lemma acc_half {V : (S → ℝ) → ℝ} (hV : ACConvex V) (X Y M : S → ℝ) (hAC : AntiComonotonic X Y)
    (heq : V X = V Y) (hM : ∀ s, M s = 1/2 * X s + 1/2 * Y s) : V X ≤ V M := by
  have := hV X Y hAC heq (1/2) (by norm_num) (by norm_num)
  have e : (fun s => 1/2 * X s + (1 - 1/2) * Y s) = M := by funext s; rw [hM]; norm_num
  rwa [e] at this

/-! ### Theorem 6.33 (necessary conditions), the parts used below -/

section Nec

variable (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam)
  (hV : ACConvex (PT vp vm lam))
include hvp hvm hV

/-- `v+` superadditive on disjoint events -/
theorem nec_vp_super (A B : Finset S) (hAB : Disjoint A B) : vp A + vp B ≤ vp (A ∪ B) := by
  have hA := hvp.nonneg A; have hB := hvp.nonneg B
  have h := acc_half hV (fun s => vp B + 1 * ind A s) (fun s => vp A + 1 * ind B s)
    (fun s => (vp A + vp B)/2 + (1/2) * ind (A ∪ B) s)
    (ac_ind A B hAB _ _ _ _ 1 1 (by norm_num) (fun _ => rfl) (fun _ => rfl))
    (by rw [PT_up hvp hvm A _ _ 1 hB (by norm_num) (fun _ => rfl),
            PT_up hvp hvm B _ _ 1 hA (by norm_num) (fun _ => rfl)]; ring)
    (fun s => by simp only [ind_union hAB]; ring)
  rw [PT_up hvp hvm A _ _ 1 hB (by norm_num) (fun _ => rfl),
    PT_up hvp hvm (A ∪ B) _ _ (1/2) (by positivity) (by norm_num) (fun _ => rfl)] at h
  linarith

/-- `conj v+` subadditive on disjoint events -/
theorem nec_vp_conj_sub (P Q : Finset S) (hPQ : Disjoint P Q) :
    conj vp (P ∪ Q) ≤ conj vp P + conj vp Q := by
  have cp0 : 0 ≤ conj vp P := by unfold conj; linarith [hvp.le_one (univ \ P)]
  have cq0 : 0 ≤ conj vp Q := by unfold conj; linarith [hvp.le_one (univ \ Q)]
  have h := acc_half hV (fun s => (1 + conj vp P) + (-1) * ind P s)
    (fun s => (1 + conj vp Q) + (-1) * ind Q s)
    (fun s => (1 + (conj vp P + conj vp Q)/2) + (-(1/2)) * ind (P ∪ Q) s)
    (ac_ind P Q hPQ _ _ _ _ (-1) (-1) (by norm_num) (fun _ => rfl) (fun _ => rfl))
    (by rw [PT_dn hvp hvm P _ _ 1 (by norm_num) (by linarith) (fun _ => rfl),
            PT_dn hvp hvm Q _ _ 1 (by norm_num) (by linarith) (fun _ => rfl)]; ring)
    (fun s => by simp only [ind_union hPQ]; ring)
  rw [PT_dn hvp hvm P _ _ 1 (by norm_num) (by linarith) (fun _ => rfl),
    PT_dn hvp hvm (P ∪ Q) _ _ (1/2) (by norm_num) (by linarith) (fun _ => rfl)] at h
  linarith

include hlam in
/-- `v-` subadditive on disjoint events -/
theorem nec_vm_sub (P Q : Finset S) (hPQ : Disjoint P Q) : vm (P ∪ Q) ≤ vm P + vm Q := by
  have hP := hvm.nonneg P; have hQ := hvm.nonneg Q
  have h := acc_half hV (fun s => -(vm Q + 1 * ind P s)) (fun s => -(vm P + 1 * ind Q s))
    (fun s => -((vm P + vm Q)/2 + (1/2) * ind (P ∪ Q) s))
    (ac_ind P Q hPQ _ _ (-vm Q) (-vm P) (-1) (-1) (by norm_num) (fun s => by ring)
      (fun s => by ring))
    (by rw [PT_nup hvp hvm P _ _ 1 hQ (by norm_num) (fun _ => rfl),
            PT_nup hvp hvm Q _ _ 1 hP (by norm_num) (fun _ => rfl)]; ring)
    (fun s => by simp only [ind_union hPQ]; ring)
  rw [PT_nup hvp hvm P _ _ 1 hQ (by norm_num) (fun _ => rfl),
    PT_nup hvp hvm (P ∪ Q) _ _ (1/2) (by positivity) (by norm_num) (fun _ => rfl)] at h
  nlinarith

include hlam in
/-- `conj v-` superadditive on disjoint events -/
theorem nec_vm_conj_super (P Q : Finset S) (hPQ : Disjoint P Q) :
    conj vm P + conj vm Q ≤ conj vm (P ∪ Q) := by
  have cp0 : 0 ≤ conj vm P := by unfold conj; linarith [hvm.le_one (univ \ P)]
  have cq0 : 0 ≤ conj vm Q := by unfold conj; linarith [hvm.le_one (univ \ Q)]
  have h := acc_half hV (fun s => -((1 + conj vm P) + (-1) * ind P s))
    (fun s => -((1 + conj vm Q) + (-1) * ind Q s))
    (fun s => -((1 + (conj vm P + conj vm Q)/2) + (-(1/2)) * ind (P ∪ Q) s))
    (ac_ind P Q hPQ _ _ (-(1 + conj vm P)) (-(1 + conj vm Q)) 1 1 (by norm_num)
      (fun s => by ring) (fun s => by ring))
    (by rw [PT_ndn hvp hvm P _ _ 1 (by norm_num) (by linarith) (fun _ => rfl),
            PT_ndn hvp hvm Q _ _ 1 (by norm_num) (by linarith) (fun _ => rfl)]; ring)
    (fun s => by simp only [ind_union hPQ]; ring)
  rw [PT_ndn hvp hvm P _ _ 1 (by norm_num) (by linarith) (fun _ => rfl),
    PT_ndn hvp hvm (P ∪ Q) _ _ (1/2) (by norm_num) (by linarith) (fun _ => rfl)] at h
  nlinarith

omit hvp hvm hV in
lemma sdiff_union_eq' (A B : Finset S) (hAB : Disjoint A B) :
    univ \ ((univ \ (A ∪ B)) ∪ A) = B := by
  ext s; simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or, not_not]
  have hd' : s ∈ A → s ∉ B := fun h => Finset.disjoint_left.mp hAB h
  tauto

/-- **Theorem 6.33(1), (i)**: `v+` is pseudo-convex. -/
theorem nec_i : PseudoConvex vp := by
  intro A B hAB
  constructor
  · have := nec_vp_super hvp hvm hV A B hAB; linarith
  · have hd : Disjoint (univ \ (A ∪ B)) A := by
      rw [Finset.disjoint_left]; intro s hs hA
      simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or] at hs; exact hs.1 hA
    have h := nec_vp_conj_sub hvp hvm hV _ _ hd
    unfold conj at h
    rw [sdiff_union_eq' A B hAB, compl_compl'] at h
    rw [hvp.univ]; linarith

include hlam in
/-- **Theorem 6.33(1), (ii)**: `conj v-` is pseudo-convex. -/
theorem nec_ii : PseudoConvex (conj vm) := by
  intro A B hAB
  constructor
  · have := nec_vm_conj_super hvp hvm hlam hV A B hAB; linarith
  · have hd : Disjoint A (univ \ (A ∪ B)) := by
      rw [Finset.disjoint_left]; intro s hA hs
      simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or] at hs; exact hs.1 hA
    have h := nec_vm_sub hvp hvm hlam hV _ _ hd
    have e : A ∪ (univ \ (A ∪ B)) = univ \ B := by
      ext s; simp only [mem_union, mem_sdiff, mem_univ, true_and, not_or]
      have hd' : s ∈ A → s ∉ B := fun h => Finset.disjoint_left.mp hAB h
      tauto
    rw [e] at h
    unfold conj
    rw [compl_compl', sdiff_self, Finset.bot_eq_empty, hvm.empty]
    linarith

include hlam in
/-- **Theorem 6.33(2)**: (iii)(a) at every `B` with `v+(S \ B) > 0`. -/
theorem nec_iii_a (B : Finset S) (hB : 0 < vp (univ \ B)) : 1 - vp (univ \ B) ≤ lam * vm B := by
  set p := vp (univ \ B)
  have hvmB := hvm.nonneg B
  set y1 := (1 + lam * vm B) / p with hy1
  have hy1p : y1 * p = 1 + lam * vm B := by rw [hy1]; field_simp
  have hy1n : 0 ≤ y1 := by rw [hy1]; positivity
  have hY : PT vp vm lam (fun s => if s ∈ univ \ B then y1 else -1) = 1 := by
    rw [PT_mixed hvp hvm _ _ y1 1 hy1n (by norm_num) (fun _ => rfl), compl_compl']
    linarith
  have hX : PT vp vm lam (fun _ => (1:ℝ)) = 1 := by
    rw [PT_nonneg hvm.empty _ (fun _ => by norm_num), choquet_const vp hvp.empty, hvp.univ]; ring
  have h := acc_half hV (fun _ => (1:ℝ)) (fun s => if s ∈ univ \ B then y1 else -1)
    (fun s => 0 + ((1 + y1)/2) * ind (univ \ B) s)
    (ac_const _ _ 1 (fun _ => rfl)) (by rw [hX, hY])
    (fun s => by unfold ind; split_ifs <;> ring)
  rw [hX, PT_up hvp hvm _ _ 0 _ le_rfl (by positivity) (fun _ => rfl)] at h
  nlinarith

include hlam in
/-- **Theorem 6.33(3)**: (iii)(b) at every `A` with `v-(S \ A) > 0`. -/
theorem nec_iii_b (A : Finset S) (hA : 0 < vm (univ \ A)) : vp A ≤ lam * (1 - vm (univ \ A)) := by
  set q := vm (univ \ A)
  have hvpA := hvp.nonneg A
  set y2 := (lam + vp A) / (lam * q) with hy2
  have hy2q : lam * (y2 * q) = lam + vp A := by
    rw [hy2]; field_simp
  have hy2n : 0 ≤ y2 := by rw [hy2]; positivity
  have hY : PT vp vm lam (fun s => if s ∈ A then 1 else -y2) = -lam := by
    rw [PT_mixed hvp hvm _ _ 1 y2 (by norm_num) hy2n (fun _ => rfl)]
    linarith
  have hX : PT vp vm lam (fun _ => (-1:ℝ)) = -lam := by
    rw [PT_nonpos hvp.empty _ (fun _ => (1:ℝ)) (fun _ => by norm_num) (fun _ => rfl),
      choquet_const vm hvm.empty, hvm.univ]; ring
  have h := acc_half hV (fun _ => (-1:ℝ)) (fun s => if s ∈ A then 1 else -y2)
    (fun s => -(0 + ((1 + y2)/2) * ind (univ \ A) s))
    (ac_const _ _ (-1) (fun _ => rfl)) (by rw [hX, hY])
    (fun s => by rw [ind_compl]; unfold ind; split_ifs <;> ring)
  rw [hX, PT_nup hvp hvm _ _ 0 _ le_rfl (by positivity) (fun _ => rfl)] at h
  -- h : -lam ≤ -lam * (0 + (1+y2)/2 * q)
  have h2 : (1 + y2) / 2 * q ≤ 1 := by
    by_contra hc; push Not at hc; nlinarith
  nlinarith

end Nec

/-! ### Corollary 6.34 -/

section Cor634

variable (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam)
  (hV : ACConvex (PT vp vm lam))
include hvp hvm hlam hV

/-- **Corollary 6.34(1)**: if some `A` has `v+(A) > 0` and `v-(S \ A) > 0`, then `λ ≥ 1`. -/
theorem cor634_1 (A : Finset S) (h1 : 0 < vp A) (h2 : 0 < vm (univ \ A)) : 1 ≤ lam := by
  have ha := nec_iii_a hvp hvm hlam hV (univ \ A) (by rw [compl_compl']; exact h1)
  have hb := nec_iii_b hvp hvm hlam hV A h2
  rw [compl_compl'] at ha
  linarith

/-- **Corollary 6.34(2), first sentence** (with the conjugate, as in the note): at `λ = 1`,
`v- ≤ conj v+`, with equality at every `B` with `v+(S \ B) > 0`. -/
theorem cor634_2_le (h1 : lam = 1) (B : Finset S) : vm B ≤ conj vp B := by
  unfold conj
  rcases (hvm.nonneg B).lt_or_eq with hpos | hzero
  · have := nec_iii_b hvp hvm hlam hV (univ \ B) (by rw [compl_compl']; exact hpos)
    rw [compl_compl', h1] at this; linarith
  · rw [← hzero]; linarith [hvp.le_one (univ \ B)]

theorem cor634_2_eq (h1 : lam = 1) (B : Finset S) (hB : 0 < vp (univ \ B)) :
    vm B = conj vp B := by
  have h := nec_iii_a hvp hvm hlam hV B hB
  have := cor634_2_le hvp hvm hlam hV h1 B
  unfold conj at this ⊢; rw [h1] at h; linarith

/-- **Corollary 6.34(2), second sentence, first part**: at `λ = 1` with `v+({s}) > 0` for all `s`,
`v- = conj v+` and `v+` is pseudo-convex. -/
theorem cor634_2_pos (h1 : lam = 1) (hpos : ∀ s, 0 < vp {s}) :
    vm = conj vp ∧ PseudoConvex vp := by
  refine ⟨funext fun B => ?_, nec_i hvp hvm hV⟩
  by_cases hB : B = univ
  · subst hB; unfold conj; rw [sdiff_self, Finset.bot_eq_empty, hvp.empty, hvm.univ]; ring
  · obtain ⟨s, hs⟩ : ∃ s, s ∉ B := by
      by_contra hc; push Not at hc; exact hB (eq_univ_of_forall hc)
    apply cor634_2_eq hvp hvm hlam hV h1 B
    exact lt_of_lt_of_le (hpos s) (hvp.mono _ _ (by simp [hs]))

end Cor634

/-! ### `V = C_{v+}` when `λ = 1` and `v- = conj v+` -/

lemma choquet_bounds (X : S → ℝ) : ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (∀ s, a < X s) ∧ (∀ s, X s ≤ b) ∧
    (∀ s, X s < -a) ∧ (∀ s, -b ≤ X s) := by
  refine ⟨-(∑ s, |X s|) - 1, ∑ s, |X s| + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ ∑ s, |X s| := Finset.sum_nonneg (fun s _ => abs_nonneg _); linarith
  · have : 0 ≤ ∑ s, |X s| := Finset.sum_nonneg (fun s _ => abs_nonneg _); linarith
  all_goals intro s
  all_goals have h1 : |X s| ≤ ∑ s, |X s| :=
    Finset.single_le_sum (f := fun s => |X s|) (fun s _ => abs_nonneg _) (mem_univ s)
  all_goals have h2 := abs_le.mp (le_refl |X s|)
  all_goals have h3 := le_abs_self (X s)
  all_goals have h4 := neg_abs_le (X s)
  all_goals linarith

theorem PT_eq_choquet (hvp : IsCapacity vp) (X : S → ℝ) :
    PT vp (conj vp) 1 X = choquet vp X := by
  obtain ⟨a, b, ha0, hb0, ha, hb, ha', hb'⟩ := choquet_bounds X
  have hc0 : conj vp ∅ = 0 := by unfold conj; rw [sdiff_empty, hvp.univ]; ring
  have hcu : conj vp univ = 1 := by unfold conj; rw [sdiff_self, Finset.bot_eq_empty, hvp.empty]; ring
  -- `C(X)`
  have E0 := choquet_eq_interval vp hvp.empty X a b ha hb
  have hiiX := ii_upper vp X
  have eX := intervalIntegral.integral_add_adjacent_intervals (hiiX a 0) (hiiX 0 b)
  -- `C(X^+)`
  set Xp : S → ℝ := fun s => max (X s) 0
  have E1 := choquet_eq_interval vp hvp.empty Xp a b
    (fun s => lt_of_lt_of_le ha0 (le_max_right _ _)) (fun s => max_le (hb s) hb0.le)
  have hiiP := ii_upper vp Xp
  have eP := intervalIntegral.integral_add_adjacent_intervals (hiiP a 0) (hiiP 0 b)
  have P1 : ∫ t in a..0, vp (upper Xp t) = (0 - a) * vp univ := by
    apply integral_const_of_Ioo ha0.le
    intro t ht; congr 1; ext s
    simp only [upper, Xp, mem_filter, mem_univ, true_and, iff_true]
    exact lt_of_lt_of_le ht.2 (le_max_right _ _)
  have P2 : ∫ t in (0:ℝ)..b, vp (upper Xp t) = ∫ t in (0:ℝ)..b, vp (upper X t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hb0.le] at ht
    simp only
    congr 1; ext s
    simp only [upper, Xp, mem_filter, mem_univ, true_and, lt_max_iff]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h (not_lt.mpr ht.1)
    · intro h; exact Or.inl h
  -- `C_{conj}(X^-)`
  set Xm : S → ℝ := fun s => max (-X s) 0
  have E2 := choquet_eq_interval (conj vp) hc0 Xm (-1) (-a)
    (fun s => lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    (fun s => max_le (by linarith [ha s]) (by linarith))
  have hiiM := ii_upper (conj vp) Xm
  have eM := intervalIntegral.integral_add_adjacent_intervals (hiiM (-1) 0) (hiiM 0 (-a))
  have M1 : ∫ t in (-1:ℝ)..0, conj vp (upper Xm t) = (0 - (-1)) * conj vp univ := by
    apply integral_const_of_Ioo (by norm_num)
    intro t ht; congr 1; ext s
    simp only [upper, Xm, mem_filter, mem_univ, true_and, iff_true]
    exact lt_of_lt_of_le ht.2 (le_max_right _ _)
  -- lower level sets `{X ≥ u}`
  let Lw : ℝ → Finset S := fun u => univ.filter (fun s => u ≤ X s)
  have M2 : ∫ t in (0:ℝ)..(-a), conj vp (upper Xm t) = ∫ t in (0:ℝ)..(-a), (1 - vp (Lw (-t))) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [conj]
    congr 2; ext s
    simp only [upper, Xm, Lw, mem_sdiff, mem_filter, mem_univ, true_and, lt_max_iff, not_or,
      not_lt]
    constructor
    · intro h; linarith [h.1]
    · intro h; exact ⟨by linarith, ht.1⟩
  have M3 : ∫ t in (0:ℝ)..(-a), (1 - vp (Lw (-t))) = ∫ u in a..0, (1 - vp (Lw u)) := by
    have := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := -a) (fun u => 1 - vp (Lw u))
    simpa using this
  have M4 : ∫ u in a..0, (1 - vp (Lw u)) = ∫ u in a..0, (1 - vp (upper X u)) := by
    apply intervalIntegral.integral_congr_ae
    have hc := (Set.finite_range X).countable.ae_notMem (MeasureTheory.volume : Measure ℝ)
    filter_upwards [hc] with u hu _
    congr 2; ext s
    simp only [Lw, upper, mem_filter, mem_univ, true_and]
    have hne : X s ≠ u := fun h => hu ⟨s, h⟩
    constructor
    · intro h; exact lt_of_le_of_ne h (Ne.symm hne)
    · intro h; exact h.le
  have M5 : ∫ u in a..0, (1 - vp (upper X u)) = (0 - a) - ∫ u in a..0, vp (upper X u) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hiiX a 0)]; simp
  unfold PT
  change choquet vp Xp - 1 * choquet (conj vp) Xm = choquet vp X
  rw [E0, E1, E2, ← eP, P1, P2, ← eM, M1, M2, M3, M4, M5, ← eX, hvp.univ, hcu]
  ring

/-- positive homogeneity of the Choquet integral -/
lemma choquet_smul (W : Finset S → ℝ) (hW : W ∅ = 0) (X : S → ℝ) (α : ℝ) (hα : 0 < α) :
    choquet W (fun s => α * X s) = α * choquet W X := by
  obtain ⟨a, b, -, -, ha, hb, -, -⟩ := choquet_bounds X
  rw [choquet_eq_interval W hW X a b ha hb,
    choquet_eq_interval W hW (fun s => α * X s) (α * a) (α * b)
      (fun s => by have := ha s; nlinarith) (fun s => by have := hb s; nlinarith)]
  have h1 : ∫ u in a..b, W (upper X u) = ∫ u in a..b, W (upper (fun s => α * X s) (α * u)) := by
    apply intervalIntegral.integral_congr
    intro u _
    simp only
    congr 1; ext s
    simp only [upper, mem_filter, mem_univ, true_and]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have h2 := intervalIntegral.integral_comp_mul_left
    (fun t => W (upper (fun s => α * X s) t)) (a := a) (b := b) hα.ne'
  rw [h1, h2, smul_eq_mul]
  field_simp

lemma ac_smul (X Y : S → ℝ) (hAC : AntiComonotonic X Y) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    AntiComonotonic (fun s => α * X s) (fun s => β * Y s) := by
  unfold AntiComonotonic Comonotonic at *
  intro s t
  have := hAC s t
  have e : (α * X s - α * X t) * (-(β * Y s) - -(β * Y t)) =
      (α * β) * ((X s - X t) * (-Y s - -Y t)) := by ring
  rw [e]; exact mul_nonneg (mul_nonneg hα hβ) this

/-- **Corollary 6.34(2), converse**: `λ = 1`, `v- = conj v+`, `v+` pseudo-convex ⇒ AC convex
(uses Lemma 6.32, proved above in this file). -/
theorem cor634_2_converse (hvp : IsCapacity vp) (hpc : PseudoConvex vp) :
    ACConvex (PT vp (conj vp) 1) := by
  intro X Y hAC heq α hα0 hα1
  rw [PT_eq_choquet hvp, PT_eq_choquet hvp] at heq ⊢
  have hsup := pseudoConvex_AC_superadditive vp hvp.empty hpc (fun s => α * X s)
    (fun s => (1 - α) * Y s) (ac_smul X Y hAC α (1 - α) hα0.le (by linarith))
  have e : (fun s => α * X s) + (fun s => (1 - α) * Y s) = fun s => α * X s + (1 - α) * Y s := by
    funext s; simp
  rw [e, choquet_smul vp hvp.empty X α hα0, choquet_smul vp hvp.empty Y (1 - α) (by linarith),
    ← heq] at hsup
  linarith

/-- **Corollary 6.34(2), last sentence**: under positivity of `v+` on singletons, at `λ = 1`,
AC convex iff `v- = conj v+` and `v+` pseudo-convex; and then `V = C_{v+}`. -/
theorem cor634_2_iff (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hpos : ∀ s, 0 < vp {s}) :
    ACConvex (PT vp vm 1) ↔ vm = conj vp ∧ PseudoConvex vp := by
  constructor
  · intro hV; exact cor634_2_pos hvp hvm one_pos hV rfl hpos
  · rintro ⟨rfl, hpc⟩; exact cor634_2_converse hvp hpc

theorem cor634_2_CEU (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hpos : ∀ s, 0 < vp {s})
    (hV : ACConvex (PT vp vm 1)) : ∀ X, PT vp vm 1 X = choquet vp X := by
  obtain ⟨rfl, -⟩ := cor634_2_pos hvp hvm one_pos hV rfl hpos
  exact PT_eq_choquet hvp

/-! ### Corollary 6.34(3): reflection -/

/-- reflection: `X ≿ Y ⟺ -Y ≿ -X` -/
def Reflection (V : (S → ℝ) → ℝ) : Prop :=
  ∀ X Y : S → ℝ, V Y ≤ V X ↔ V (fun s => - X s) ≤ V (fun s => - Y s)

/-- additive set function (CREDIT l.12) -/
def Additive (P : Finset S → ℝ) : Prop := ∀ A : Finset S, P A = ∑ x ∈ A, P {x}

lemma additive_of_disjoint (P : Finset S → ℝ) (h0 : P ∅ = 0)
    (h : ∀ A B, Disjoint A B → P (A ∪ B) = P A + P B) : Additive P := by
  intro A
  induction A using Finset.induction_on with
  | empty => simp [h0]
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, ← ih, Finset.insert_eq]
    exact h _ _ (Finset.disjoint_singleton_left.mpr ha)

/-- Choquet integral w.r.t. an additive capacity is the expectation -/
lemma choquet_additive (P : Finset S → ℝ) (hP : IsCapacity P) (hadd : Additive P) (X : S → ℝ) :
    choquet P X = ∑ s, P {s} * X s := by
  obtain ⟨a, b, -, -, ha, hb, -, -⟩ := choquet_bounds X
  rw [choquet_eq_interval P hP.empty X a b ha hb]
  have hU : ∀ t, P (upper X t) = ∑ s, P {s} * (Set.Iio (X s)).indicator (fun _ => (1:ℝ)) t := by
    intro t
    rw [hadd, upper, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro s _
    simp only [Set.indicator_apply, Set.mem_Iio]
    split_ifs <;> ring
  simp_rw [hU]
  rw [intervalIntegral.integral_finsetSum (fun s _ =>
    (ii_indicator _ measurableSet_Iio _ _ _).const_mul _)]
  have hI : ∀ s, ∫ t in a..b, P {s} * (Set.Iio (X s)).indicator (fun _ => (1:ℝ)) t
      = P {s} * (X s - a) := by
    intro s
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hii := fun u v => ii_indicator (Set.Iio (X s)) measurableSet_Iio 1 u v
    have e := intervalIntegral.integral_add_adjacent_intervals (hii a (X s)) (hii (X s) b)
    have i1 : ∫ t in a..X s, (Set.Iio (X s)).indicator (fun _ => (1:ℝ)) t = (X s - a) * 1 := by
      apply integral_const_of_Ioo (ha s).le
      intro t ht; simp [Set.indicator_apply, ht.2]
    have i2 : ∫ t in X s..b, (Set.Iio (X s)).indicator (fun _ => (1:ℝ)) t = (b - X s) * 0 := by
      apply integral_const_of_Ioo (hb s)
      intro t ht; simp [Set.indicator_apply, not_lt.mpr ht.1.le]
    rw [← e, i1, i2]; ring
  simp_rw [hI]
  have hsum : ∑ s, P {s} = 1 := by rw [← hadd univ, hP.univ]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
  rw [hP.univ]; ring

lemma max_sub_max (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

section Cor634_3

variable (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam)
  (hV : ACConvex (PT vp vm lam)) (hR : Reflection (PT vp vm lam))
include hvp hvm hlam hR

/-- **Corollary 6.34(3)**, `v+ = v-` (reflection alone, no AC convexity needed for this step) -/
theorem cor634_3_eq : vp = vm := by
  funext A
  have h1 : PT vp vm lam (fun s => 0 + 1 * ind A s) = vp A := by
    rw [PT_up hvp hvm A _ 0 1 le_rfl (by norm_num) (fun _ => rfl)]; ring
  have h2 : PT vp vm lam (fun s => vp A + 0 * ind A s) = vp A := by
    rw [PT_up hvp hvm A _ _ 0 (hvp.nonneg A) le_rfl (fun _ => rfl)]; ring
  have h3 : PT vp vm lam (fun s => -(0 + 1 * ind A s)) = - lam * vm A := by
    rw [PT_nup hvp hvm A _ 0 1 le_rfl (by norm_num) (fun _ => rfl)]; ring
  have h4 : PT vp vm lam (fun s => -(vp A + 0 * ind A s)) = - lam * vp A := by
    rw [PT_nup hvp hvm A _ _ 0 (hvp.nonneg A) le_rfl (fun _ => rfl)]; ring
  have r1 := (hR (fun s => 0 + 1 * ind A s) (fun s => vp A + 0 * ind A s)).mp (by rw [h1, h2])
  have r2 := (hR (fun s => vp A + 0 * ind A s) (fun s => 0 + 1 * ind A s)).mp (by rw [h1, h2])
  rw [h3, h4] at r1 r2
  have : lam * vm A = lam * vp A := by linarith
  exact (mul_left_cancel₀ hlam.ne' this).symm

include hV in
/-- **Corollary 6.34(3)**: `v+ = v- =: P` is additive (`P(A) = Σ_{x∈A} P{x}`). -/
theorem cor634_3_additive : vp = vm ∧ Additive vp := by
  have heq := cor634_3_eq hvp hvm hlam hR
  refine ⟨heq, additive_of_disjoint vp hvp.empty (fun A B hAB => ?_)⟩
  have h1 := nec_vp_super hvp hvm hV A B hAB
  have h2 := nec_vm_sub hvp hvm hlam hV A B hAB
  rw [← heq] at h2
  linarith

include hV in
/-- **Corollary 6.34(3)**: if `0 < P(A) < 1` for some `A`, then `λ = 1` and `V(X) = Σ P{s} X_s`. -/
theorem cor634_3_SEU (A : Finset S) (hA0 : 0 < vp A) (hA1 : vp A < 1) :
    lam = 1 ∧ ∀ X, PT vp vm lam X = ∑ s, vp {s} * X s := by
  obtain ⟨heq, hadd⟩ := cor634_3_additive hvp hvm hlam hV hR
  subst heq
  have hcA : vp (univ \ A) = 1 - vp A := by
    have := (additive_of_disjoint vp hvp.empty (fun A' B' h => by
      rw [hadd (A' ∪ B'), hadd A', hadd B', Finset.sum_union h])) univ
    have hs := Finset.sum_sdiff (f := fun x => vp {x}) (subset_univ A)
    rw [hadd (univ \ A)]; rw [← hadd A, ← hadd univ, hvp.univ] at hs; linarith
  set x := lam * (1 - vp A); set y := vp A
  have hx : 0 ≤ x := by have : 0 < 1 - vp A := by linarith
                        positivity
  have hX : PT vp vp lam (fun s => if s ∈ A then x else -y) = 0 := by
    rw [PT_mixed hvp hvp A _ x y hx hA0.le (fun _ => rfl), hcA]; ring
  have h0 : PT vp vp lam (fun _ => (0:ℝ)) = 0 := by
    rw [PT_nonneg hvp.empty _ (fun _ => le_rfl), choquet_const vp hvp.empty]; ring
  have r := (hR (fun s => if s ∈ A then x else -y) (fun _ => 0)).mp (by rw [hX, h0])
  have hmX : PT vp vp lam (fun s => - (if s ∈ A then x else -y)) = y * (1 - vp A) - lam * (x * vp A) := by
    rw [PT_mixed hvp hvp (univ \ A) _ y x hA0.le hx (fun s => by
      simp only [mem_sdiff, mem_univ, true_and]; split_ifs <;> simp), hcA, compl_compl']
  have hm0 : PT vp vp lam (fun _ => -(0:ℝ)) = 0 := by
    rw [neg_zero, h0]
  rw [hmX, hm0] at r
  have r2 := (hR (fun _ => 0) (fun s => if s ∈ A then x else -y)).mp (by rw [hX, h0])
  rw [hmX] at r2
  simp only [neg_zero] at r2; rw [h0] at r2
  -- y(1-P)(1 - λ²) = 0
  have hval : vp A * (1 - vp A) * (1 - lam ^ 2) = 0 := by simp only [x, y] at r r2; nlinarith
  have hpos : 0 < vp A * (1 - vp A) := mul_pos hA0 (by linarith)
  have hl2 : lam ^ 2 = 1 := by
    rcases mul_eq_zero.mp hval with h | h
    · exact absurd h hpos.ne'
    · linarith
  have hl1 : lam = 1 := by nlinarith
  refine ⟨hl1, fun X => ?_⟩
  unfold PT
  rw [choquet_additive vp hvp hadd, choquet_additive vp hvp hadd, hl1, one_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro s _
  rw [← mul_sub, max_sub_max]

include hV in
/-- **Corollary 6.34(3)**: if `P` is a point mass at `s0`, `V` is a strictly increasing function
of `x_{s0}`. -/
theorem cor634_3_point (s0 : S) (hs0 : vp {s0} = 1) :
    ∃ g : ℝ → ℝ, StrictMono g ∧ ∀ X, PT vp vm lam X = g (X s0) := by
  obtain ⟨heq, hadd⟩ := cor634_3_additive hvp hvm hlam hV hR
  subst heq
  have hzero : ∀ s, s ≠ s0 → vp {s} = 0 := by
    intro s hs
    have h2 : vp {s0, s} = vp {s0} + vp {s} := by
      rw [hadd {s0, s}, Finset.sum_pair (Ne.symm hs)]
    have := hvp.le_one {s0, s}
    linarith [hvp.nonneg {s}]
  refine ⟨fun x => max x 0 - lam * max (-x) 0, ?_, fun X => ?_⟩
  · intro x y hxy
    simp only [max_def]
    split_ifs <;> nlinarith
  · unfold PT
    rw [choquet_additive vp hvp hadd, choquet_additive vp hvp hadd]
    rw [Finset.sum_eq_single s0 (fun s _ hs => by rw [hzero s hs]; ring) (fun h => absurd (mem_univ _) h),
      Finset.sum_eq_single s0 (fun s _ hs => by rw [hzero s hs]; ring) (fun h => absurd (mem_univ _) h),
      hs0]
    ring

end Cor634_3

/-! ### Corollary 6.38 (sharp loss-aversion threshold) -/

/-- AC superadditivity implies (iii) in full (note, proof of Thm 6.35, (B)⇒(A)). -/
theorem acs_iii (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hS : ACSuperadditive (PT vp vm lam)) :
    (∀ B, 1 - vp (univ \ B) ≤ lam * vm B) ∧ (∀ A, vp A ≤ lam * (1 - vm (univ \ A))) := by
  constructor
  · intro B
    have h := hS (fun _ => 1) (fun s => -(0 + 1 * ind B s)) (ac_const _ _ 1 (fun _ => rfl))
    have e : (fun _ => (1:ℝ)) + (fun s => -(0 + 1 * ind B s)) = fun s => 0 + 1 * ind (univ \ B) s := by
      funext s; simp only [Pi.add_apply, ind_compl]; ring
    rw [e, PT_up hvp hvm _ _ 0 1 le_rfl (by norm_num) (fun _ => rfl),
      PT_nup hvp hvm B _ 0 1 le_rfl (by norm_num) (fun _ => rfl),
      PT_nonneg hvm.empty _ (fun _ => by norm_num), choquet_const vp hvp.empty, hvp.univ] at h
    linarith
  · intro A
    have h := hS (fun _ => -1) (fun s => 0 + 1 * ind A s) (ac_const _ _ (-1) (fun _ => rfl))
    have e : (fun _ => (-1:ℝ)) + (fun s => 0 + 1 * ind A s) = fun s => -(0 + 1 * ind (univ \ A) s) := by
      funext s; simp only [Pi.add_apply, ind_compl]; ring
    rw [e, PT_up hvp hvm _ _ 0 1 le_rfl (by norm_num) (fun _ => rfl),
      PT_nup hvp hvm _ _ 0 1 le_rfl (by norm_num) (fun _ => rfl),
      PT_nonpos hvp.empty _ (fun _ => (1:ℝ)) (fun _ => by norm_num) (fun _ => rfl),
      choquet_const vm hvm.empty, hvm.univ] at h
    linarith

/-- `x / y` with `x/0 = +∞` for `x > 0` and `0/0 = 0` (CREDIT Cor 6.38), in `EReal` -/
noncomputable def ratio (x y : ℝ) : EReal :=
  if y = 0 then (if 0 < x then ⊤ else 0) else ((x / y : ℝ) : EReal)

/-- `Λ*(v+, v-)` -/
noncomputable def LamStar (vp vm : Finset S → ℝ) : EReal :=
  max ((univ.filter (fun B : Finset S => B ≠ ∅)).sup (fun B => ratio (1 - vp (univ \ B)) (vm B)))
      ((univ.filter (fun A : Finset S => A ≠ univ)).sup (fun A => ratio (vp A) (1 - vm (univ \ A))))

lemma ratio_le_iff (x y l : ℝ) (hl : 0 < l) (hy : 0 ≤ y) : ratio x y ≤ (l : EReal) ↔ x ≤ l * y := by
  unfold ratio
  split_ifs with h1 h2
  · subst h1; simp only [top_le_iff, EReal.coe_ne_top, false_iff, not_le, mul_zero]; exact h2
  · subst h1; simp only [mul_zero]; push Not at h2
    simp only [h2, iff_true]; exact_mod_cast hl.le
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h1)
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hy']

/-- `λ ≥ Λ*` iff (iii) holds in full (for capacities and `λ > 0`) -/
theorem lamStar_le_iff (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam) :
    LamStar vp vm ≤ (lam : EReal) ↔
      (∀ B, 1 - vp (univ \ B) ≤ lam * vm B) ∧ (∀ A, vp A ≤ lam * (1 - vm (univ \ A))) := by
  unfold LamStar
  rw [max_le_iff, Finset.sup_le_iff, Finset.sup_le_iff]
  have hc : ∀ A, 0 ≤ 1 - vm (univ \ A) := fun A => by linarith [hvm.le_one (univ \ A)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun B => ?_, fun A => ?_⟩
    · by_cases hB : B = ∅
      · subst hB; rw [sdiff_empty, hvp.univ, hvm.empty]; simp
      · exact (ratio_le_iff _ _ _ hlam (hvm.nonneg B)).mp (h1 B (by simp [hB]))
    · by_cases hA : A = univ
      · subst hA
        have hne : (univ : Finset S) ≠ ∅ := by
          intro h; have h0 : vp univ = 0 := by rw [h, hvp.empty]
          rw [hvp.univ] at h0; norm_num at h0
        have := (ratio_le_iff _ _ _ hlam (hvm.nonneg univ)).mp (h1 univ (by simp [hne]))
        rw [sdiff_self, Finset.bot_eq_empty, hvp.empty, hvm.univ] at this
        rw [sdiff_self, Finset.bot_eq_empty, hvm.empty, hvp.univ]; linarith
      · exact (ratio_le_iff _ _ _ hlam (hc A)).mp (h2 A (by simp [hA]))
  · rintro ⟨h1, h2⟩
    exact ⟨fun B _ => (ratio_le_iff _ _ _ hlam (hvm.nonneg B)).mpr (h1 B),
      fun A _ => (ratio_le_iff _ _ _ hlam (hc A)).mpr (h2 A)⟩

/-- `Λ* ≥ 1` -/
theorem one_le_lamStar (hvp : IsCapacity vp) (hvm : IsCapacity vm) : (1 : EReal) ≤ LamStar vp vm := by
  have hne : (univ : Finset S) ≠ ∅ := by
    intro h; have h0 : vp univ = 0 := by rw [h, hvp.empty]
    rw [hvp.univ] at h0; norm_num at h0
  unfold LamStar
  apply le_max_of_le_left
  have : ratio (1 - vp (univ \ univ)) (vm univ) = 1 := by
    rw [sdiff_self, Finset.bot_eq_empty, hvp.empty, hvm.univ]; unfold ratio; norm_num
  rw [← this]
  exact Finset.le_sup (f := fun B => ratio (1 - vp (univ \ B)) (vm B)) (by simp [hne])

/-- `Λ* = 1` iff `v- = conj v+` -/
theorem lamStar_eq_one_iff (hvp : IsCapacity vp) (hvm : IsCapacity vm) :
    LamStar vp vm = 1 ↔ vm = conj vp := by
  rw [le_antisymm_iff, and_iff_left (one_le_lamStar hvp hvm)]
  have := lamStar_le_iff (lam := 1) hvp hvm one_pos
  simp only [EReal.coe_one, one_mul] at this
  rw [this]
  constructor
  · rintro ⟨h1, h2⟩
    funext B
    have a := h1 B; have b := h2 (univ \ B)
    rw [compl_compl'] at b
    unfold conj; linarith
  · rintro rfl
    refine ⟨fun B => ?_, fun A => ?_⟩
    · unfold conj; linarith
    · unfold conj; rw [compl_compl']; linarith

/-- **Corollary 6.38, direction (⇒)**: AC superadditivity implies `λ ≥ Λ*`. -/
theorem cor638_forward (hvp : IsCapacity vp) (hvm : IsCapacity vm) (hlam : 0 < lam)
    (hS : ACSuperadditive (PT vp vm lam)) : LamStar vp vm ≤ (lam : EReal) :=
  (lamStar_le_iff hvp hvm hlam).mpr (acs_iii hvp hvm hS)

end Prospect

/-! ### Evidence: CREDIT's printed Corollary 6.34(2) (without the conjugate) is false -/

section Printed

lemma conj_isCapacity {S : Type*} [Fintype S] [DecidableEq S] {v : Finset S → ℝ}
    (hv : IsCapacity v) : IsCapacity (conj v) where
  empty := by unfold conj; rw [sdiff_empty, hv.univ]; ring
  univ := by unfold conj; rw [sdiff_self, Finset.bot_eq_empty, hv.empty]; ring
  mono := fun A B hAB => by
    unfold conj; linarith [hv.mono _ _ (sdiff_subset_sdiff (le_refl univ) hAB)]

/-- `v(A) = (|A|/2)^2` on two states: a convex, hence pseudo-convex, capacity -/
noncomputable def vsq (A : Finset (Fin 2)) : ℝ := ((A.card : ℝ) / 2) ^ 2

lemma vsq_cap : IsCapacity vsq where
  empty := by simp [vsq]
  univ := by simp [vsq]
  mono := fun A B h => by
    unfold vsq
    have : (A.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card h
    have : (0:ℝ) ≤ A.card := by positivity
    gcongr

lemma vsq_pc : PseudoConvex vsq := by
  intro A B hAB
  have hU : (A ∪ B).card ≤ 2 := by
    have := card_le_card (subset_univ (A ∪ B)); simpa using this
  have hA : A.card ≤ 2 := by have := card_le_card (subset_univ A); simpa using this
  unfold vsq
  rw [card_union_of_disjoint hAB] at hU ⊢
  rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
  have hAr : (A.card : ℝ) ≤ 2 := by exact_mod_cast hA
  have hUr : (A.card : ℝ) + B.card ≤ 2 := by exact_mod_cast hU
  have h0 : (0:ℝ) ≤ A.card := by positivity
  have h1 : (0:ℝ) ≤ B.card := by positivity
  push_cast [Nat.cast_sub hA]
  constructor <;> nlinarith

/-- The printed CREDIT text of Corollary 6.34(2) says: at `λ = 1`, `v- ≤ v+`, and under positivity
`v- = v+` and "AC convex iff `v- = v+` and `v+` pseudo-convex". This is false: `v+ = vsq`,
`v- = conj vsq`, `λ = 1` is AC convex with positive singletons, but `v-({0}) = 3/4 > 1/4 = v+({0})`.
The note's version (with `conj v+`) is the one proved above. -/
theorem cor634_2_printed_false :
    ∃ vp vm : Finset (Fin 2) → ℝ, IsCapacity vp ∧ IsCapacity vm ∧ (∀ s, 0 < vp {s}) ∧
      ACConvex (PT vp vm 1) ∧ ¬ (∀ B, vm B ≤ vp B) := by
  refine ⟨vsq, conj vsq, vsq_cap, conj_isCapacity vsq_cap, fun s => by simp [vsq],
    cor634_2_converse vsq_cap vsq_pc, fun h => ?_⟩
  have := h {0}
  have e : (univ : Finset (Fin 2)) \ {0} = {1} := by decide
  simp only [conj, e, vsq, card_singleton] at this
  norm_num at this

end Printed
