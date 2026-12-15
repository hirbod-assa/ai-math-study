import FanDropBase
import FanRays5

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- family I1 dropped: ray [0, 0, 1, 1, 2, 2, 1, 1, 0, 0], F = -2/3 at lambda = 2 -/
def d5I1p : List ℚ := [(0 : ℚ), (1 / 3 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (2 / 3 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 : ℚ)]
def d5I1m : List ℚ := [(0 : ℚ), (1 / 6 : ℚ), (1 / 6 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (1 / 6 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (5 / 6 : ℚ), (1 / 6 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (5 / 6 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (5 / 6 : ℚ), (5 / 6 : ℚ), (1 : ℚ)]
theorem d5I1_capp : CapQ (tabQ 5 d5I1p) := by decide +kernel
theorem d5I1_capm : CapQ (tabQ 5 d5I1m) := by decide +kernel
theorem d5I1_I2 : FamI2Q (tabQ 5 d5I1p) := by decide +kernel
theorem d5I1_II1 : FamI1Q (conjQ (tabQ 5 d5I1m)) := by decide +kernel
theorem d5I1_II2 : FamI2Q (conjQ (tabQ 5 d5I1m)) := by decide +kernel
theorem d5I1_IIIa : FamIIIaQ (tabQ 5 d5I1p) (tabQ 5 d5I1m) 2 := by decide +kernel
theorem d5I1_IIIb : FamIIIbQ (tabQ 5 d5I1p) (tabQ 5 d5I1m) 2 := by decide +kernel
theorem d5I1_F : Fgap (castQ (tabQ 5 d5I1p)) (castQ (tabQ 5 d5I1m)) 2 (ofZ 5 [0, 0, 1, 1, 2, 2, 1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d5I1_capp).1) (castQ_empty _ (d5I1_capm).1) [0, 0, 1, 1, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [31, 21] [0, 0] [28, 16] [0, 0] [7, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 d5I1p) 1 (1 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5I1p) 7 (2 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5I1p) 16 (1 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5I1p) 21 (1 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5I1p) 28 (2 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5I1p) 31 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5I1m) 0 (0 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family I1: the other five families hold, `F < 0` at an extreme ray -/
theorem drop5_I1 : ∃ (vp vm : Finset (Fin 5) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 5 g) ∧ Fgap vp vm lam (ofZ 5 g) < 0 :=
  ⟨_, _, 2, [0, 0, 1, 1, 2, 2, 1, 1, 0, 0], capQ_cast _ d5I1_capp, capQ_cast _ d5I1_capm, by norm_num, (famI2_cast _ d5I1_I2), (by rw [conj_castQ]; exact famI1_cast _ d5I1_II1), (by rw [conj_castQ]; exact famI2_cast _ d5I1_II2), (by have h := famIIIa_cast _ _ 2 d5I1_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d5I1_IIIb; simpa using h), rays5_sound _ (by decide +kernel), d5I1_F⟩

/-- family I2 dropped: ray [-2, -1, -1, 0, 0, 2, 2, 1, 1, 0], F = -1 at lambda = 2 -/
def d5I2p : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)]
def d5I2m : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d5I2_capp : CapQ (tabQ 5 d5I2p) := by decide +kernel
theorem d5I2_capm : CapQ (tabQ 5 d5I2m) := by decide +kernel
theorem d5I2_I1 : FamI1Q (tabQ 5 d5I2p) := by decide +kernel
theorem d5I2_II1 : FamI1Q (conjQ (tabQ 5 d5I2m)) := by decide +kernel
theorem d5I2_II2 : FamI2Q (conjQ (tabQ 5 d5I2m)) := by decide +kernel
theorem d5I2_IIIa : FamIIIaQ (tabQ 5 d5I2p) (tabQ 5 d5I2m) 2 := by decide +kernel
theorem d5I2_IIIb : FamIIIbQ (tabQ 5 d5I2p) (tabQ 5 d5I2m) 2 := by decide +kernel
theorem d5I2_F : Fgap (castQ (tabQ 5 d5I2p)) (castQ (tabQ 5 d5I2m)) 2 (ofZ 5 [-2, -1, -1, 0, 0, 2, 2, 1, 1, 0]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d5I2_capp).1) (castQ_empty _ (d5I2_capm).1) [-2, -1, -1, 0, 0, 2, 2, 1, 1, 0] 2 (by decide) (by decide) [10, 0] [0, 0] [0, 0] [7, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 d5I2p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5I2p) 3 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5I2p) 10 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5I2p) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5I2m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5I2m) 1 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5I2m) 7 (0 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family I2: the other five families hold, `F < 0` at an extreme ray -/
theorem drop5_I2 : ∃ (vp vm : Finset (Fin 5) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 5 g) ∧ Fgap vp vm lam (ofZ 5 g) < 0 :=
  ⟨_, _, 2, [-2, -1, -1, 0, 0, 2, 2, 1, 1, 0], capQ_cast _ d5I2_capp, capQ_cast _ d5I2_capm, by norm_num, (famI1_cast _ d5I2_I1), (by rw [conj_castQ]; exact famI1_cast _ d5I2_II1), (by rw [conj_castQ]; exact famI2_cast _ d5I2_II2), (by have h := famIIIa_cast _ _ 2 d5I2_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d5I2_IIIb; simpa using h), rays5_sound _ (by decide +kernel), d5I2_F⟩

/-- family II1 dropped: ray [-2, -2, -1, -1, 0, 0, -1, -1, -2, -2], F = -4/3 at lambda = 2 -/
def d5II1p : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 : ℚ)]
def d5II1m : List ℚ := [(0 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (2 / 3 : ℚ), (1 : ℚ)]
theorem d5II1_capp : CapQ (tabQ 5 d5II1p) := by decide +kernel
theorem d5II1_capm : CapQ (tabQ 5 d5II1m) := by decide +kernel
theorem d5II1_I1 : FamI1Q (tabQ 5 d5II1p) := by decide +kernel
theorem d5II1_I2 : FamI2Q (tabQ 5 d5II1p) := by decide +kernel
theorem d5II1_II2 : FamI2Q (conjQ (tabQ 5 d5II1m)) := by decide +kernel
theorem d5II1_IIIa : FamIIIaQ (tabQ 5 d5II1p) (tabQ 5 d5II1m) 2 := by decide +kernel
theorem d5II1_IIIb : FamIIIbQ (tabQ 5 d5II1p) (tabQ 5 d5II1m) 2 := by decide +kernel
theorem d5II1_F : Fgap (castQ (tabQ 5 d5II1p)) (castQ (tabQ 5 d5II1m)) 2 (ofZ 5 [-2, -2, -1, -1, 0, 0, -1, -1, -2, -2]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d5II1_capp).1) (castQ_empty _ (d5II1_capm).1) [-2, -2, -1, -1, 0, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [0, 0, 0] [31, 31, 10] [0, 0, 0] [15, 3, 0] [0, 0, 0] [30, 24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 d5II1p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II1m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II1m) 3 (1 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II1m) 10 (2 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II1m) 15 (2 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II1m) 24 (1 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II1m) 30 (2 / 3 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II1m) 31 (1 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family II1: the other five families hold, `F < 0` at an extreme ray -/
theorem drop5_II1 : ∃ (vp vm : Finset (Fin 5) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 5 g) ∧ Fgap vp vm lam (ofZ 5 g) < 0 :=
  ⟨_, _, 2, [-2, -2, -1, -1, 0, 0, -1, -1, -2, -2], capQ_cast _ d5II1_capp, capQ_cast _ d5II1_capm, by norm_num, (famI1_cast _ d5II1_I1), (famI2_cast _ d5II1_I2), (by rw [conj_castQ]; exact famI2_cast _ d5II1_II2), (by have h := famIIIa_cast _ _ 2 d5II1_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d5II1_IIIb; simpa using h), rays5_sound _ (by decide +kernel), d5II1_F⟩

/-- family II2 dropped: ray [-3, -1, -1, -1, 0, 1, 1, 0, -1, -1], F = -1 at lambda = 2 -/
def d5II2p : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ)]
def d5II2m : List ℚ := [(0 : ℚ), (1 / 4 : ℚ), (1 / 4 : ℚ), (1 / 2 : ℚ), (1 / 4 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (3 / 4 : ℚ), (1 / 4 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 / 4 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 / 4 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (3 / 4 : ℚ), (1 / 4 : ℚ), (3 / 4 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 / 4 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (3 / 4 : ℚ), (1 : ℚ)]
theorem d5II2_capp : CapQ (tabQ 5 d5II2p) := by decide +kernel
theorem d5II2_capm : CapQ (tabQ 5 d5II2m) := by decide +kernel
theorem d5II2_I1 : FamI1Q (tabQ 5 d5II2p) := by decide +kernel
theorem d5II2_I2 : FamI2Q (tabQ 5 d5II2p) := by decide +kernel
theorem d5II2_II1 : FamI1Q (conjQ (tabQ 5 d5II2m)) := by decide +kernel
theorem d5II2_IIIa : FamIIIaQ (tabQ 5 d5II2p) (tabQ 5 d5II2m) 2 := by decide +kernel
theorem d5II2_IIIb : FamIIIbQ (tabQ 5 d5II2p) (tabQ 5 d5II2m) 2 := by decide +kernel
theorem d5II2_F : Fgap (castQ (tabQ 5 d5II2p)) (castQ (tabQ 5 d5II2m)) 2 (ofZ 5 [-3, -1, -1, -1, 0, 1, 1, 0, -1, -1]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d5II2_capp).1) (castQ_empty _ (d5II2_capm).1) [-3, -1, -1, -1, 0, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [29, 9, 0] [0, 0, 0] [15, 1, 1] [3, 0, 0] [24, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 d5II2p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II2p) 3 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II2m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II2m) 1 (1 / 4 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II2m) 9 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II2m) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II2m) 24 (1 / 4 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5II2m) 29 (1 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family II2: the other five families hold, `F < 0` at an extreme ray -/
theorem drop5_II2 : ∃ (vp vm : Finset (Fin 5) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 5 g) ∧ Fgap vp vm lam (ofZ 5 g) < 0 :=
  ⟨_, _, 2, [-3, -1, -1, -1, 0, 1, 1, 0, -1, -1], capQ_cast _ d5II2_capp, capQ_cast _ d5II2_capm, by norm_num, (famI1_cast _ d5II2_I1), (famI2_cast _ d5II2_I2), (by rw [conj_castQ]; exact famI1_cast _ d5II2_II1), (by have h := famIIIa_cast _ _ 2 d5II2_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d5II2_IIIb; simpa using h), rays5_sound _ (by decide +kernel), d5II2_F⟩

/-- family IIIa dropped: ray [-2, 0, 0, 1, 1, 2, 2, 1, 1, 0], F = -2 at lambda = 2 -/
def d5IIIap : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def d5IIIam : List ℚ := [(0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d5IIIa_capp : CapQ (tabQ 5 d5IIIap) := by decide +kernel
theorem d5IIIa_capm : CapQ (tabQ 5 d5IIIam) := by decide +kernel
theorem d5IIIa_I1 : FamI1Q (tabQ 5 d5IIIap) := by decide +kernel
theorem d5IIIa_I2 : FamI2Q (tabQ 5 d5IIIap) := by decide +kernel
theorem d5IIIa_II1 : FamI1Q (conjQ (tabQ 5 d5IIIam)) := by decide +kernel
theorem d5IIIa_II2 : FamI2Q (conjQ (tabQ 5 d5IIIam)) := by decide +kernel
theorem d5IIIa_IIIb : FamIIIbQ (tabQ 5 d5IIIap) (tabQ 5 d5IIIam) 2 := by decide +kernel
theorem d5IIIa_F : Fgap (castQ (tabQ 5 d5IIIap)) (castQ (tabQ 5 d5IIIam)) 2 (ofZ 5 [-2, 0, 0, 1, 1, 2, 2, 1, 1, 0]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d5IIIa_capp).1) (castQ_empty _ (d5IIIa_capm).1) [-2, 0, 0, 1, 1, 2, 2, 1, 1, 0] 2 (by decide) (by decide) [30, 10] [0, 0] [24, 0] [1, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 d5IIIap) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIap) 3 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIap) 10 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIap) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIap) 24 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIap) 30 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIam) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIam) 1 (0 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family IIIa: the other five families hold, `F < 0` at an extreme ray -/
theorem drop5_IIIa : ∃ (vp vm : Finset (Fin 5) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 5 g) ∧ Fgap vp vm lam (ofZ 5 g) < 0 :=
  ⟨_, _, 2, [-2, 0, 0, 1, 1, 2, 2, 1, 1, 0], capQ_cast _ d5IIIa_capp, capQ_cast _ d5IIIa_capm, by norm_num, (famI1_cast _ d5IIIa_I1), (famI2_cast _ d5IIIa_I2), (by rw [conj_castQ]; exact famI1_cast _ d5IIIa_II1), (by rw [conj_castQ]; exact famI2_cast _ d5IIIa_II2), (by have h := famIIIb_cast _ _ 2 d5IIIa_IIIb; simpa using h), rays5_sound _ (by decide +kernel), d5IIIa_F⟩

/-- family IIIb dropped: ray [-2, -2, -1, -1, 0, 2, 0, 0, -1, -1], F = -2 at lambda = 2 -/
def d5IIIbp : List ℚ := [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]
def d5IIIbm : List ℚ := [(0 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d5IIIb_capp : CapQ (tabQ 5 d5IIIbp) := by decide +kernel
theorem d5IIIb_capm : CapQ (tabQ 5 d5IIIbm) := by decide +kernel
theorem d5IIIb_I1 : FamI1Q (tabQ 5 d5IIIbp) := by decide +kernel
theorem d5IIIb_I2 : FamI2Q (tabQ 5 d5IIIbp) := by decide +kernel
theorem d5IIIb_II1 : FamI1Q (conjQ (tabQ 5 d5IIIbm)) := by decide +kernel
theorem d5IIIb_II2 : FamI2Q (conjQ (tabQ 5 d5IIIbm)) := by decide +kernel
theorem d5IIIb_IIIa : FamIIIaQ (tabQ 5 d5IIIbp) (tabQ 5 d5IIIbm) 2 := by decide +kernel
theorem d5IIIb_F : Fgap (castQ (tabQ 5 d5IIIbp)) (castQ (tabQ 5 d5IIIbm)) 2 (ofZ 5 [-2, -2, -1, -1, 0, 2, 0, 0, -1, -1]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d5IIIb_capp).1) (castQ_empty _ (d5IIIb_capm).1) [-2, -2, -1, -1, 0, 2, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [30, 10] [0, 0] [15, 3] [1, 1] [24, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 5 d5IIIbp) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIbp) 1 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIbm) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIbm) 3 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIbm) 10 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIbm) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIbm) 24 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 5 d5IIIbm) 30 (1 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family IIIb: the other five families hold, `F < 0` at an extreme ray -/
theorem drop5_IIIb : ∃ (vp vm : Finset (Fin 5) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FanRay (ofZ 5 g) ∧ Fgap vp vm lam (ofZ 5 g) < 0 :=
  ⟨_, _, 2, [-2, -2, -1, -1, 0, 2, 0, 0, -1, -1], capQ_cast _ d5IIIb_capp, capQ_cast _ d5IIIb_capm, by norm_num, (famI1_cast _ d5IIIb_I1), (famI2_cast _ d5IIIb_I2), (by rw [conj_castQ]; exact famI1_cast _ d5IIIb_II1), (by rw [conj_castQ]; exact famI2_cast _ d5IIIb_II2), (by have h := famIIIa_cast _ _ 2 d5IIIb_IIIa; simpa using h), rays5_sound _ (by decide +kernel), d5IIIb_F⟩

end FanO

#print axioms FanO.drop5_I1
#print axioms FanO.drop5_I2
#print axioms FanO.drop5_II1
#print axioms FanO.drop5_II2
#print axioms FanO.drop5_IIIa
#print axioms FanO.drop5_IIIb
