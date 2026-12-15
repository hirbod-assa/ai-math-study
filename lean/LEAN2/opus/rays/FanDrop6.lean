import FanDropBase
import FanData6

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- family I1 dropped: ray [-2, 0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0], F = -2/3 at lambda = 2 -/
def d6I1p : List ℚ := [(0 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 : ℚ), (1 : ℚ)]
def d6I1m : List ℚ := [(0 : ℚ), (0 : ℚ), (1 / 6 : ℚ), (1 / 6 : ℚ), (1 / 6 : ℚ), (1 / 6 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 / 6 : ℚ), (1 / 6 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (5 / 6 : ℚ), (5 / 6 : ℚ), (1 / 6 : ℚ), (1 / 6 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (5 / 6 : ℚ), (5 / 6 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (5 / 6 : ℚ), (5 / 6 : ℚ), (5 / 6 : ℚ), (5 / 6 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d6I1_capp : CapQ (tabQ 6 d6I1p) := by decide +kernel
theorem d6I1_capm : CapQ (tabQ 6 d6I1m) := by decide +kernel
theorem d6I1_I2 : FamI2Q (tabQ 6 d6I1p) := by decide +kernel
theorem d6I1_II1 : FamI1Q (conjQ (tabQ 6 d6I1m)) := by decide +kernel
theorem d6I1_II2 : FamI2Q (conjQ (tabQ 6 d6I1m)) := by decide +kernel
theorem d6I1_IIIa : FamIIIaQ (tabQ 6 d6I1p) (tabQ 6 d6I1m) 2 := by decide +kernel
theorem d6I1_IIIb : FamIIIbQ (tabQ 6 d6I1p) (tabQ 6 d6I1m) 2 := by decide +kernel
theorem d6I1_F : Fgap (castQ (tabQ 6 d6I1p)) (castQ (tabQ 6 d6I1m)) 2 (ofZ 6 [-2, 0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d6I1_capp).1) (castQ_empty _ (d6I1_capm).1) [-2, 0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [62, 42] [0, 0] [56, 32] [1, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 6 d6I1p) 3 (1 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I1p) 15 (2 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I1p) 32 (1 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I1p) 42 (1 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I1p) 56 (2 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I1p) 62 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I1m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I1m) 1 (0 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family I1: the other five families hold, `F < 0` at an extreme ray -/
theorem drop6_I1 : ∃ (vp vm : Finset (Fin 6) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 6 g) ∧ Fgap vp vm lam (ofZ 6 g) < 0 :=
  ⟨_, _, 2, [-2, 0, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0], capQ_cast _ d6I1_capp, capQ_cast _ d6I1_capm, by norm_num, (famI2_cast _ d6I1_I2), (by rw [conj_castQ]; exact famI1_cast _ d6I1_II1), (by rw [conj_castQ]; exact famI2_cast _ d6I1_II2), (by have h := famIIIa_cast _ _ 2 d6I1_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d6I1_IIIb; simpa using h), rays6_sound _ (by decide +kernel), d6I1_F⟩

/-- family I2 dropped: ray [-3, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 0], F = -1 at lambda = 2 -/
def d6I2p : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)]
def d6I2m : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d6I2_capp : CapQ (tabQ 6 d6I2p) := by decide +kernel
theorem d6I2_capm : CapQ (tabQ 6 d6I2m) := by decide +kernel
theorem d6I2_I1 : FamI1Q (tabQ 6 d6I2p) := by decide +kernel
theorem d6I2_II1 : FamI1Q (conjQ (tabQ 6 d6I2m)) := by decide +kernel
theorem d6I2_II2 : FamI2Q (conjQ (tabQ 6 d6I2m)) := by decide +kernel
theorem d6I2_IIIa : FamIIIaQ (tabQ 6 d6I2p) (tabQ 6 d6I2m) 2 := by decide +kernel
theorem d6I2_IIIb : FamIIIbQ (tabQ 6 d6I2p) (tabQ 6 d6I2m) 2 := by decide +kernel
theorem d6I2_F : Fgap (castQ (tabQ 6 d6I2p)) (castQ (tabQ 6 d6I2m)) 2 (ofZ 6 [-3, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 0]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d6I2_capp).1) (castQ_empty _ (d6I2_capm).1) [-3, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 0] 3 (by decide) (by decide) [58, 18, 0] [0, 0, 0] [48, 0, 0] [7, 1, 1] [31, 3, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 6 d6I2p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I2p) 3 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I2p) 18 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I2p) 31 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I2p) 48 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I2p) 58 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I2m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I2m) 1 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6I2m) 7 (0 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family I2: the other five families hold, `F < 0` at an extreme ray -/
theorem drop6_I2 : ∃ (vp vm : Finset (Fin 6) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 6 g) ∧ Fgap vp vm lam (ofZ 6 g) < 0 :=
  ⟨_, _, 2, [-3, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 0], capQ_cast _ d6I2_capp, capQ_cast _ d6I2_capm, by norm_num, (famI1_cast _ d6I2_I1), (by rw [conj_castQ]; exact famI1_cast _ d6I2_II1), (by rw [conj_castQ]; exact famI2_cast _ d6I2_II2), (by have h := famIIIa_cast _ _ 2 d6I2_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d6I2_IIIb; simpa using h), rays6_sound _ (by decide +kernel), d6I2_F⟩

/-- family II1 dropped: ray [-4, -2, -2, -1, -1, 0, 2, 2, 0, 0, -1, -1], F = -4/3 at lambda = 2 -/
def d6II1p : List ℚ := [(0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 : ℚ), (1 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 : ℚ), (1 : ℚ)]
def d6II1m : List ℚ := [(0 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d6II1_capp : CapQ (tabQ 6 d6II1p) := by decide +kernel
theorem d6II1_capm : CapQ (tabQ 6 d6II1m) := by decide +kernel
theorem d6II1_I1 : FamI1Q (tabQ 6 d6II1p) := by decide +kernel
theorem d6II1_I2 : FamI2Q (tabQ 6 d6II1p) := by decide +kernel
theorem d6II1_II2 : FamI2Q (conjQ (tabQ 6 d6II1m)) := by decide +kernel
theorem d6II1_IIIa : FamIIIaQ (tabQ 6 d6II1p) (tabQ 6 d6II1m) 2 := by decide +kernel
theorem d6II1_IIIb : FamIIIbQ (tabQ 6 d6II1p) (tabQ 6 d6II1m) 2 := by decide +kernel
theorem d6II1_F : Fgap (castQ (tabQ 6 d6II1p)) (castQ (tabQ 6 d6II1m)) 2 (ofZ 6 [-4, -2, -2, -1, -1, 0, 2, 2, 0, 0, -1, -1]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d6II1_capp).1) (castQ_empty _ (d6II1_capm).1) [-4, -2, -2, -1, -1, 0, 2, 2, 0, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [61, 21, 0, 0] [0, 0, 0, 0] [31, 7, 1, 1] [3, 3, 0, 0] [48, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 6 d6II1p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II1p) 3 (2 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II1m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II1m) 1 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II1m) 7 (1 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II1m) 21 (2 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II1m) 31 (2 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II1m) 48 (1 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II1m) 61 (2 / 3 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family II1: the other five families hold, `F < 0` at an extreme ray -/
theorem drop6_II1 : ∃ (vp vm : Finset (Fin 6) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 6 g) ∧ Fgap vp vm lam (ofZ 6 g) < 0 :=
  ⟨_, _, 2, [-4, -2, -2, -1, -1, 0, 2, 2, 0, 0, -1, -1], capQ_cast _ d6II1_capp, capQ_cast _ d6II1_capm, by norm_num, (famI1_cast _ d6II1_I1), (famI2_cast _ d6II1_I2), (by rw [conj_castQ]; exact famI2_cast _ d6II1_II2), (by have h := famIIIa_cast _ _ 2 d6II1_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d6II1_IIIb; simpa using h), rays6_sound _ (by decide +kernel), d6II1_F⟩

/-- family II2 dropped: ray [-4, -2, -2, -1, -1, 0, 2, 2, 0, 0, -1, -1], F = -1 at lambda = 2 -/
def d6II2p : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 : ℚ), (1 : ℚ)]
def d6II2m : List ℚ := [(0 : ℚ), (0 : ℚ), (1 / 6 : ℚ), (1 / 6 : ℚ), (1 / 6 : ℚ), (1 / 6 : ℚ), (1 / 6 : ℚ), (1 / 6 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 : ℚ), (5 / 6 : ℚ), (1 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (5 / 6 : ℚ), (5 / 6 : ℚ), (1 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 : ℚ), (5 / 6 : ℚ), (1 : ℚ), (5 / 6 : ℚ), (5 / 6 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d6II2_capp : CapQ (tabQ 6 d6II2p) := by decide +kernel
theorem d6II2_capm : CapQ (tabQ 6 d6II2m) := by decide +kernel
theorem d6II2_I1 : FamI1Q (tabQ 6 d6II2p) := by decide +kernel
theorem d6II2_I2 : FamI2Q (tabQ 6 d6II2p) := by decide +kernel
theorem d6II2_II1 : FamI1Q (conjQ (tabQ 6 d6II2m)) := by decide +kernel
theorem d6II2_IIIa : FamIIIaQ (tabQ 6 d6II2p) (tabQ 6 d6II2m) 2 := by decide +kernel
theorem d6II2_IIIb : FamIIIbQ (tabQ 6 d6II2p) (tabQ 6 d6II2m) 2 := by decide +kernel
theorem d6II2_F : Fgap (castQ (tabQ 6 d6II2p)) (castQ (tabQ 6 d6II2m)) 2 (ofZ 6 [-4, -2, -2, -1, -1, 0, 2, 2, 0, 0, -1, -1]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d6II2_capp).1) (castQ_empty _ (d6II2_capm).1) [-4, -2, -2, -1, -1, 0, 2, 2, 0, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [61, 21, 0, 0] [0, 0, 0, 0] [31, 7, 1, 1] [3, 3, 0, 0] [48, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 6 d6II2p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II2p) 3 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II2m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II2m) 1 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II2m) 7 (1 / 6 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II2m) 21 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II2m) 31 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II2m) 48 (1 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6II2m) 61 (1 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family II2: the other five families hold, `F < 0` at an extreme ray -/
theorem drop6_II2 : ∃ (vp vm : Finset (Fin 6) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 6 g) ∧ Fgap vp vm lam (ofZ 6 g) < 0 :=
  ⟨_, _, 2, [-4, -2, -2, -1, -1, 0, 2, 2, 0, 0, -1, -1], capQ_cast _ d6II2_capp, capQ_cast _ d6II2_capm, by norm_num, (famI1_cast _ d6II2_I1), (famI2_cast _ d6II2_I2), (by rw [conj_castQ]; exact famI1_cast _ d6II2_II1), (by have h := famIIIa_cast _ _ 2 d6II2_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d6II2_IIIb; simpa using h), rays6_sound _ (by decide +kernel), d6II2_F⟩

/-- family IIIa dropped: ray [-3, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 0], F = -2 at lambda = 2 -/
def d6IIIap : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def d6IIIam : List ℚ := [(0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d6IIIa_capp : CapQ (tabQ 6 d6IIIap) := by decide +kernel
theorem d6IIIa_capm : CapQ (tabQ 6 d6IIIam) := by decide +kernel
theorem d6IIIa_I1 : FamI1Q (tabQ 6 d6IIIap) := by decide +kernel
theorem d6IIIa_I2 : FamI2Q (tabQ 6 d6IIIap) := by decide +kernel
theorem d6IIIa_II1 : FamI1Q (conjQ (tabQ 6 d6IIIam)) := by decide +kernel
theorem d6IIIa_II2 : FamI2Q (conjQ (tabQ 6 d6IIIam)) := by decide +kernel
theorem d6IIIa_IIIb : FamIIIbQ (tabQ 6 d6IIIap) (tabQ 6 d6IIIam) 2 := by decide +kernel
theorem d6IIIa_F : Fgap (castQ (tabQ 6 d6IIIap)) (castQ (tabQ 6 d6IIIam)) 2 (ofZ 6 [-3, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 0]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d6IIIa_capp).1) (castQ_empty _ (d6IIIa_capm).1) [-3, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 0] 3 (by decide) (by decide) [58, 18, 0] [0, 0, 0] [48, 0, 0] [7, 1, 1] [31, 3, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 6 d6IIIap) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIap) 3 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIap) 18 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIap) 31 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIap) 48 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIap) 58 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIam) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIam) 1 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIam) 7 (1 / 2 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family IIIa: the other five families hold, `F < 0` at an extreme ray -/
theorem drop6_IIIa : ∃ (vp vm : Finset (Fin 6) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 6 g) ∧ Fgap vp vm lam (ofZ 6 g) < 0 :=
  ⟨_, _, 2, [-3, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 0], capQ_cast _ d6IIIa_capp, capQ_cast _ d6IIIa_capm, by norm_num, (famI1_cast _ d6IIIa_I1), (famI2_cast _ d6IIIa_I2), (by rw [conj_castQ]; exact famI1_cast _ d6IIIa_II1), (by rw [conj_castQ]; exact famI2_cast _ d6IIIa_II2), (by have h := famIIIb_cast _ _ 2 d6IIIa_IIIb; simpa using h), rays6_sound _ (by decide +kernel), d6IIIa_F⟩

/-- family IIIb dropped: ray [-4, -2, -2, -1, -1, 0, 2, 2, 0, 0, -1, -1], F = -2 at lambda = 2 -/
def d6IIIbp : List ℚ := [(0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ)]
def d6IIIbm : List ℚ := [(0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d6IIIb_capp : CapQ (tabQ 6 d6IIIbp) := by decide +kernel
theorem d6IIIb_capm : CapQ (tabQ 6 d6IIIbm) := by decide +kernel
theorem d6IIIb_I1 : FamI1Q (tabQ 6 d6IIIbp) := by decide +kernel
theorem d6IIIb_I2 : FamI2Q (tabQ 6 d6IIIbp) := by decide +kernel
theorem d6IIIb_II1 : FamI1Q (conjQ (tabQ 6 d6IIIbm)) := by decide +kernel
theorem d6IIIb_II2 : FamI2Q (conjQ (tabQ 6 d6IIIbm)) := by decide +kernel
theorem d6IIIb_IIIa : FamIIIaQ (tabQ 6 d6IIIbp) (tabQ 6 d6IIIbm) 2 := by decide +kernel
theorem d6IIIb_F : Fgap (castQ (tabQ 6 d6IIIbp)) (castQ (tabQ 6 d6IIIbm)) 2 (ofZ 6 [-4, -2, -2, -1, -1, 0, 2, 2, 0, 0, -1, -1]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d6IIIb_capp).1) (castQ_empty _ (d6IIIb_capm).1) [-4, -2, -2, -1, -1, 0, 2, 2, 0, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [61, 21, 0, 0] [0, 0, 0, 0] [31, 7, 1, 1] [3, 3, 0, 0] [48, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 6 d6IIIbp) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIbp) 3 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIbm) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIbm) 1 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIbm) 7 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIbm) 21 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIbm) 31 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIbm) 48 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 6 d6IIIbm) 61 (1 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family IIIb: the other five families hold, `F < 0` at an extreme ray -/
theorem drop6_IIIb : ∃ (vp vm : Finset (Fin 6) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FanRay (ofZ 6 g) ∧ Fgap vp vm lam (ofZ 6 g) < 0 :=
  ⟨_, _, 2, [-4, -2, -2, -1, -1, 0, 2, 2, 0, 0, -1, -1], capQ_cast _ d6IIIb_capp, capQ_cast _ d6IIIb_capm, by norm_num, (famI1_cast _ d6IIIb_I1), (famI2_cast _ d6IIIb_I2), (by rw [conj_castQ]; exact famI1_cast _ d6IIIb_II1), (by rw [conj_castQ]; exact famI2_cast _ d6IIIb_II2), (by have h := famIIIa_cast _ _ 2 d6IIIb_IIIa; simpa using h), rays6_sound _ (by decide +kernel), d6IIIb_F⟩

end FanO

#print axioms FanO.drop6_I1
#print axioms FanO.drop6_I2
#print axioms FanO.drop6_II1
#print axioms FanO.drop6_II2
#print axioms FanO.drop6_IIIa
#print axioms FanO.drop6_IIIb
