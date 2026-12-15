/-
ins:thm:S, the "known facts" (proofs/ins.tex, paragraph "Known facts used"), part 1:
EXISTENCE of an optimum of problem (eqP) for every budget Δ with 0 < Δ ≤ E X = ∫_0^1 F⁻¹,
F⁻¹(z) = Q z = ∫_0^z m.

Method: the admissible class (restricted to [0,1]) is a closed, uniformly bounded, equicontinuous
subset of C([0,1]) (|H y - H x| ≤ Q y - Q x), hence compact (Arzelà–Ascoli,
`BoundedContinuousFunction.arzela_ascoli₂`); the objective U and the budget ∫H are Lipschitz for
the sup norm; a maximiser exists (`IsCompact.exists_isMaxOn`).  Every limit function is again
admissible: it is absolutely continuous (dominated by Q) and 0 ≤ G' ≤ m a.e. (Lebesgue
differentiation of Q).
-/
import ins_thm_S

open MeasureTheory Set intervalIntegral Filter Topology BoundedContinuousFunction

namespace InsSF
open InsB InsS

variable {S : Setup}

/-- the quantile function `F⁻¹(z) = ∫_0^z m` -/
noncomputable def Q (S : Setup) (z : ℝ) : ℝ := ∫ t in (0:ℝ)..z, S.m t

lemma Q_ac : AbsolutelyContinuousOnInterval (Q S) 0 1 :=
  S.m_int.absolutelyContinuousOnInterval_intervalIntegral (by simp)

lemma Q_zero : Q S 0 = 0 := by simp [Q]

lemma Q_one : Q S 1 = S.M := S.M_eq

lemma Q_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Q S y - Q S x = ∫ t in x..y, S.m t := by
  have h1 : IntervalIntegrable S.m volume 0 x := S.m_int.mono_set
    (by rw [uIcc_of_le hx, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl (hxy.trans hy))
  have h2 : IntervalIntegrable S.m volume x y := S.m_int.mono_set
    (by rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy)
  unfold Q
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; ring

lemma m_int_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    0 ≤ ∫ t in x..y, S.m t := by
  refine intervalIntegral.integral_nonneg_of_ae_restrict hxy ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ae_ne_zero, ae_ne_one] with t h0 h1 ht
  exact S.m_nonneg t ⟨lt_of_le_of_ne (hx.trans ht.1) (Ne.symm h0), lt_of_le_of_ne (ht.2.trans hy) h1⟩

lemma Q_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : Q S x ≤ Q S y := by
  have := Q_sub (S := S) hx hxy hy
  linarith [m_int_nonneg (S := S) hx hxy hy]

lemma Q_cont : ContinuousOn (Q S) (Icc 0 1) := by
  have := (Q_ac (S := S)).continuousOn
  rwa [uIcc_of_le zero_le_one] at this

lemma Q_deriv : ∀ᵐ x, x ∈ Ioo (0:ℝ) 1 → HasDerivAt (Q S) (S.m x) x := by
  filter_upwards [S.m_int.ae_hasDerivAt_integral] with x hx hxI
  exact hx (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hxI) 0 (by simp)

/-! ## admissible functions are dominated by `Q`, and conversely -/

lemma adm_sub {H : ℝ → ℝ} (hH : Adm S H) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    H y - H x = ∫ t in x..y, deriv H t := by
  have hac : AbsolutelyContinuousOnInterval H x y :=
    hH.1.mono (by rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy)
  exact hac.integral_deriv_eq_sub.symm

lemma adm_dom {H : ℝ → ℝ} (hH : Adm S H) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    0 ≤ H y - H x ∧ H y - H x ≤ Q S y - Q S x := by
  rw [adm_sub hH hx hxy hy, Q_sub hx hxy hy]
  have hint : IntervalIntegrable (deriv H) volume x y :=
    (hH.1.mono (by rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy)).intervalIntegrable_deriv
  have hm : IntervalIntegrable S.m volume x y := S.m_int.mono_set
    (by rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy)
  have hae : ∀ᵐ t ∂(volume.restrict (Icc x y)), 0 ≤ deriv H t ∧ deriv H t ≤ S.m t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hH.2.2, ae_ne_zero] with t ht h0 htI
    exact ht ⟨lt_of_le_of_ne (hx.trans htI.1) (Ne.symm h0), htI.2.trans hy⟩
  constructor
  · exact intervalIntegral.integral_nonneg_of_ae_restrict hxy (by filter_upwards [hae] with t ht; exact ht.1)
  · exact intervalIntegral.integral_mono_ae_restrict hxy hint hm (by filter_upwards [hae] with t ht; exact ht.2)

lemma ac_of_dom {G P : ℝ → ℝ} (hP : AbsolutelyContinuousOnInterval P 0 1)
    (h : ∀ x ∈ uIcc (0:ℝ) 1, ∀ y ∈ uIcc (0:ℝ) 1, dist (G x) (G y) ≤ dist (P x) (P y)) :
    AbsolutelyContinuousOnInterval G 0 1 := by
  unfold AbsolutelyContinuousOnInterval at *
  refine squeeze_zero' (Eventually.of_forall fun E => Finset.sum_nonneg (fun _ _ => dist_nonneg)) ?_ hP
  rw [eventually_inf_principal]
  filter_upwards with E hE
  exact Finset.sum_le_sum fun i hi => h _ (hE.1 i hi).1 _ (hE.1 i hi).2

lemma deriv_nonneg_of_right {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h : ∀ᶠ y in 𝓝[>] x, f x ≤ f y) : 0 ≤ f' := by
  have := deriv_nonpos_of_right hf.neg (by filter_upwards [h] with y hy; simpa using hy)
  linarith

/-- a function dominated by `Q` (increments in `[0, ΔQ]`) with `G 0 = 0` is admissible -/
lemma adm_of_dom {G : ℝ → ℝ} (h0 : G 0 = 0)
    (h : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → 0 ≤ G y - G x ∧ G y - G x ≤ Q S y - Q S x) :
    Adm S G := by
  have hac : AbsolutelyContinuousOnInterval G 0 1 := by
    refine ac_of_dom (Q_ac (S := S)) (fun x hx y hy => ?_)
    rw [uIcc_of_le zero_le_one] at hx hy
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · obtain ⟨h1, h2⟩ := h x y hx.1 hxy hy.2
      rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (by linarith)]; exact h2
    · obtain ⟨h1, h2⟩ := h y x hy.1 hxy hx.2
      rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]; exact h2
  refine ⟨hac, h0, ?_⟩
  filter_upwards [hac.ae_differentiableAt, Q_deriv (S := S), ae_ne_one] with x hd hQ h1 hx
  have hxI : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 h1⟩
  have hG := (hd (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hxI)).hasDerivAt
  have hev : ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x 1 := Ioo_mem_nhdsGT hxI.2
  constructor
  · refine deriv_nonneg_of_right hG ?_
    filter_upwards [hev] with y hy
    linarith [(h x y hxI.1.le hy.1.le hy.2.le).1]
  · have hd2 := (hQ hxI).sub hG
    have := deriv_nonneg_of_right hd2 (by
      filter_upwards [hev] with y hy
      have := (h x y hxI.1.le hy.1.le hy.2.le).2
      show Q S x - G x ≤ Q S y - G y
      linarith)
    linarith

/-! ## the compact feasible set in `C([0,1])` -/

abbrev X := Icc (0:ℝ) 1 →ᵇ ℝ

/-- extension of `f : [0,1] → ℝ` to `ℝ` (constant outside) -/
noncomputable def ext (f : X) : ℝ → ℝ := IccExtend zero_le_one f

lemma ext_cont (f : X) : Continuous (ext f) := f.continuous.Icc_extend'

lemma ext_of_mem (f : X) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ext f x = f ⟨x, hx⟩ :=
  IccExtend_of_mem _ _ hx

/-- increment conditions, as a set of bounded continuous functions -/
def A0 (S : Setup) : Set X :=
  {f | f ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0} ∩
    ⋂ (x : Icc (0:ℝ) 1) (y : Icc (0:ℝ) 1) (_ : (x:ℝ) ≤ y),
      ({f | f x ≤ f y} ∩ {f | f y - f x ≤ Q S y - Q S x})

lemma mem_A0 {f : X} : f ∈ A0 S ↔ f ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 ∧
    ∀ x y : Icc (0:ℝ) 1, (x:ℝ) ≤ y → f x ≤ f y ∧ f y - f x ≤ Q S y - Q S x := by
  simp only [A0, mem_inter_iff, mem_ofPred_eq, mem_iInter]

lemma A0_closed : IsClosed (A0 S) := by
  refine (isClosed_eq (continuous_eval_const _) continuous_const).inter
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_)
  exact (isClosed_le (continuous_eval_const _) (continuous_eval_const _)).inter
    (isClosed_le ((continuous_eval_const _).sub (continuous_eval_const _)) continuous_const)

lemma A0_range {f : X} (hf : f ∈ A0 S) (x : Icc (0:ℝ) 1) : f x ∈ Icc 0 S.M := by
  obtain ⟨h0, h⟩ := mem_A0.1 hf
  obtain ⟨h1, h2⟩ := h ⟨0, left_mem_Icc.2 zero_le_one⟩ x x.2.1
  rw [h0] at h1 h2
  have h3 := Q_mono (S := S) x.2.1 x.2.2 le_rfl
  have hq0 : Q S ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0:ℝ) 1) : ℝ) = 0 := Q_zero
  rw [hq0] at h2
  rw [Q_one] at h3
  exact ⟨h1, by linarith⟩

lemma ext_range {f : X} (hf : f ∈ A0 S) (x : ℝ) : ext f x ∈ Icc 0 S.M := A0_range hf _

lemma A0_equicont : Equicontinuous ((↑) : A0 S → Icc (0:ℝ) 1 → ℝ) := by
  intro x0
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hQc : Continuous (fun x : Icc (0:ℝ) 1 => Q S x) :=
    continuousOn_iff_continuous_domRestrict.1 Q_cont
  have ht := Metric.tendsto_nhds.1 (hQc.tendsto x0) ε hε
  filter_upwards [ht] with x hx
  rintro ⟨f, hf⟩
  obtain ⟨-, h⟩ := mem_A0.1 hf
  simp only
  rw [Real.dist_eq] at hx ⊢
  rcases le_total (x0:ℝ) x with hxy | hxy
  · obtain ⟨h1, h2⟩ := h x0 x hxy
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    calc f x - f x0 ≤ Q S x - Q S x0 := h2
      _ ≤ |Q S x - Q S x0| := le_abs_self _
      _ < ε := hx
  · obtain ⟨h1, h2⟩ := h x x0 hxy
    rw [abs_of_nonneg (by linarith)]
    calc f x0 - f x ≤ Q S x0 - Q S x := h2
      _ ≤ |Q S x - Q S x0| := by rw [abs_sub_comm]; exact le_abs_self _
      _ < ε := hx

lemma A0_compact : IsCompact (A0 S) :=
  arzela_ascoli₂ (Icc 0 S.M) isCompact_Icc (A0 S) A0_closed (fun f x hf => A0_range hf x)
    A0_equicont

/-- the budget functional -/
noncomputable def J (f : X) : ℝ := ∫ z in (0:ℝ)..1, ext f z

lemma ext_ii (f : X) : IntervalIntegrable (ext f) volume 0 1 :=
  (ext_cont f).intervalIntegrable 0 1

lemma J_cont : Continuous J := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
  rw [Real.dist_eq, J, J, ← intervalIntegral.integral_sub (ext_ii f) (ext_ii g)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun z => ext f z - ext g z) (C := dist f g) (fun x _ => by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact dist_coe_le_dist _)
  simp only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at this
  simpa using this

/-- Lipschitz bound for `u` on the wealth range -/
lemma u_lip {y1 y2 : ℝ} (h1 : S.w - S.M ≤ y1) (h2 : S.w - S.M ≤ y2) :
    |S.u y1 - S.u y2| ≤ S.u' (S.w - S.M) * |y1 - y2| := by
  have hpos : 0 < S.w - S.M := by linarith [S.wM]
  have key : ∀ a b, S.w - S.M ≤ a → a ≤ b → |S.u b - S.u a| ≤ S.u' (S.w - S.M) * |b - a| := by
    intro a b ha hab
    have ha0 : 0 < a := lt_of_lt_of_le hpos ha
    have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    have t1 := (tangent S ha0 hb0).1
    have t2 := (tangent S hb0 ha0).1
    have hub : S.u' b ≥ 0 := (S.u'_pos b hb0).le
    have hua : S.u' a ≤ S.u' (S.w - S.M) :=
      S.u'_anti.antitoneOn (show S.w - S.M ∈ Ioi (0:ℝ) from hpos) (show a ∈ Ioi (0:ℝ) from ha0) ha
    have hnn : 0 ≤ S.u b - S.u a := by nlinarith
    rw [abs_of_nonneg hnn, abs_of_nonneg (by linarith)]
    nlinarith
  rcases le_total y1 y2 with h | h
  · rw [abs_sub_comm, abs_sub_comm y1]; exact key y1 y2 h1 h
  · exact key y2 y1 h2 h

lemma ext_u_cont {f : X} (hf : f ∈ A0 S) :
    ContinuousOn (fun z => S.u (S.w - ext f z)) (Icc 0 1) := by
  intro z _
  have hw : 0 < S.w - ext f z := by linarith [(ext_range hf z).2, S.wM]
  have hc : ContinuousAt (fun z => S.w - ext f z) z := (continuous_const.sub (ext_cont f)).continuousAt
  exact (ContinuousAt.comp (f := fun z => S.w - ext f z) (S.u_der _ hw).continuousAt hc).continuousWithinAt

lemma Uf_lip {f g : X} (hf : f ∈ A0 S) (hg : g ∈ A0 S) :
    dist (Uf S (ext f)) (Uf S (ext g))
      ≤ (S.u' (S.w - S.M) * ∫ z in (0:ℝ)..1, S.Tp z) * dist f g := by
  rw [Real.dist_eq, Uf, Uf, ← intervalIntegral.integral_sub (ii_mul_Tp S (ext_u_cont hf))
    (ii_mul_Tp S (ext_u_cont hg))]
  have hb : IntervalIntegrable (fun z => (S.u' (S.w - S.M) * dist f g) * S.Tp z) volume 0 1 :=
    (Tp_int S).const_mul _
  have := intervalIntegral.norm_integral_le_of_norm_le zero_le_one (f := fun z =>
      S.u (S.w - ext f z) * S.Tp z - S.u (S.w - ext g z) * S.Tp z) (by
    filter_upwards [ae_ne_one] with z h1 hz
    have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1, lt_of_le_of_ne hz.2 h1⟩
    have hT := S.Tp_pos z hz'
    have hfz := ext_range hf z
    have hgz := ext_range hg z
    have hl := u_lip (S := S) (y1 := S.w - ext f z) (y2 := S.w - ext g z)
      (by linarith [hfz.2]) (by linarith [hgz.2])
    have hd : |ext f z - ext g z| ≤ dist f g := by
      rw [← Real.dist_eq]; exact dist_coe_le_dist _
    have hu0 : 0 ≤ S.u' (S.w - S.M) := (S.u'_pos _ (by linarith [S.wM])).le
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos hT]
    refine mul_le_mul_of_nonneg_right ?_ hT.le
    calc |S.u (S.w - ext f z) - S.u (S.w - ext g z)|
        ≤ S.u' (S.w - S.M) * |S.w - ext f z - (S.w - ext g z)| := hl
      _ = S.u' (S.w - S.M) * |ext f z - ext g z| := by rw [abs_sub_comm]; ring_nf
      _ ≤ S.u' (S.w - S.M) * dist f g := mul_le_mul_of_nonneg_left hd hu0) hb
  rw [intervalIntegral.integral_const_mul] at this
  rw [Real.norm_eq_abs] at this
  linarith

lemma U_contOn : ContinuousOn (fun f => Uf S (ext f)) (A0 S) := by
  have hL : 0 ≤ S.u' (S.w - S.M) * ∫ z in (0:ℝ)..1, S.Tp z := by
    refine mul_nonneg (S.u'_pos _ (by linarith [S.wM])).le ?_
    refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne_zero, ae_ne_one] with z h0 h1 hz
    exact (S.Tp_pos z ⟨lt_of_le_of_ne hz.1 (Ne.symm h0), lt_of_le_of_ne hz.2 h1⟩).le
  refine (LipschitzOnWith.of_dist_le_mul
    (K := Real.toNNReal (S.u' (S.w - S.M) * ∫ z in (0:ℝ)..1, S.Tp z)) fun f hf g hg => ?_).continuousOn
  rw [Real.coe_toNNReal _ hL]
  exact Uf_lip hf hg

/-- the restriction of an admissible `H` to `[0,1]` -/
noncomputable def res {H : ℝ → ℝ} (hH : Adm S H) : X :=
  mkOfCompact ⟨fun x => H x, continuousOn_iff_continuous_domRestrict.1 (hH.contOn S)⟩

lemma ext_res {H : ℝ → ℝ} (hH : Adm S H) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ext (res hH) x = H x := by
  rw [ext_of_mem _ hx]; rfl

lemma res_mem {H : ℝ → ℝ} (hH : Adm S H) : res hH ∈ A0 S := by
  refine mem_A0.2 ⟨hH.2.1, fun x y hxy => ?_⟩
  have := adm_dom hH x.2.1 hxy y.2.2
  exact ⟨by show H x ≤ H y; linarith [this.1], this.2⟩

lemma int_congr01 {f g : ℝ → ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, f x = g x) :
    ∫ x in (0:ℝ)..1, f x = ∫ x in (0:ℝ)..1, g x :=
  intervalIntegral.integral_congr (fun x hx => by rw [uIcc_of_le zero_le_one] at hx; exact h x hx)

lemma J_res {H : ℝ → ℝ} (hH : Adm S H) : J (res hH) = ∫ z in (0:ℝ)..1, H z :=
  int_congr01 fun x hx => ext_res hH hx

lemma U_res {H : ℝ → ℝ} (hH : Adm S H) : Uf S (ext (res hH)) = Uf S H :=
  int_congr01 fun x hx => by rw [ext_res hH hx]

lemma ext_adm {f : X} (hf : f ∈ A0 S) : Adm S (ext f) := by
  obtain ⟨h0, h⟩ := mem_A0.1 hf
  refine adm_of_dom (by rw [ext_of_mem f (left_mem_Icc.2 zero_le_one)]; exact h0) ?_
  intro x y hx hxy hy
  have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx, hxy.trans hy⟩
  have hyI : y ∈ Icc (0:ℝ) 1 := ⟨hx.trans hxy, hy⟩
  rw [ext_of_mem f hxI, ext_of_mem f hyI]
  obtain ⟨h1, h2⟩ := h ⟨x, hxI⟩ ⟨y, hyI⟩ hxy
  exact ⟨by linarith, h2⟩

lemma Q_adm : Adm S (Q S) :=
  adm_of_dom Q_zero fun x y hx hxy hy =>
    ⟨by linarith [Q_mono (S := S) hx hxy hy], le_rfl⟩

/-- **Existence of an optimum** of (eqP) for every budget `Δ ≤ ∫_0^1 F⁻¹`. -/
theorem exists_opt {Δ : ℝ} (hΔ : Δ ≤ ∫ z in (0:ℝ)..1, Q S z) :
    ∃ G, Adm S G ∧ Δ ≤ ∫ z in (0:ℝ)..1, G z ∧
      ∀ H, Adm S H → Δ ≤ ∫ z in (0:ℝ)..1, H z → Uf S H ≤ Uf S G := by
  set A := A0 S ∩ {f | Δ ≤ J f} with hA
  have hAc : IsCompact A := A0_compact.inter_right (isClosed_le continuous_const J_cont)
  have hne : A.Nonempty := ⟨res (Q_adm (S := S)), res_mem _, by
    show Δ ≤ J _; rw [J_res]; exact hΔ⟩
  obtain ⟨f, hfA, hmax⟩ := hAc.exists_isMaxOn hne (U_contOn.mono inter_subset_left)
  refine ⟨ext f, ext_adm hfA.1, hfA.2, fun H hH hI => ?_⟩
  have hmem : res hH ∈ A := ⟨res_mem hH, by show Δ ≤ J _; rw [J_res]; exact hI⟩
  have := hmax hmem
  simp only [mem_ofPred_eq] at this
  rw [U_res] at this
  exact this

end InsSF

#print axioms InsSF.exists_opt
