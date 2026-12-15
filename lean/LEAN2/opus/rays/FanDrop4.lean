import FanDropBase
import FanRays4

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- family I1 dropped: ray [-1, 0, 0, 1, 1, 1, 0, 0], F = -1/2 at lambda = 2 -/
def d4I1p : List ℚ := [(0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ)]
def d4I1m : List ℚ := [(0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 4 : ℚ), (1 / 4 : ℚ), (3 / 4 : ℚ), (3 / 4 : ℚ), (1 / 4 : ℚ), (1 / 4 : ℚ), (3 / 4 : ℚ), (3 / 4 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d4I1_capp : CapQ (tabQ 4 d4I1p) := by decide +kernel
theorem d4I1_capm : CapQ (tabQ 4 d4I1m) := by decide +kernel
theorem d4I1_I2 : FamI2Q (tabQ 4 d4I1p) := by decide +kernel
theorem d4I1_II1 : FamI1Q (conjQ (tabQ 4 d4I1m)) := by decide +kernel
theorem d4I1_II2 : FamI2Q (conjQ (tabQ 4 d4I1m)) := by decide +kernel
theorem d4I1_IIIa : FamIIIaQ (tabQ 4 d4I1p) (tabQ 4 d4I1m) 2 := by decide +kernel
theorem d4I1_IIIb : FamIIIbQ (tabQ 4 d4I1p) (tabQ 4 d4I1m) 2 := by decide +kernel
theorem d4I1_F : Fgap (castQ (tabQ 4 d4I1p)) (castQ (tabQ 4 d4I1m)) 2 (ofZ 4 [-1, 0, 0, 1, 1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d4I1_capp).1) (castQ_empty _ (d4I1_capm).1) [-1, 0, 0, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [10] [0] [8] [1] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 d4I1p) 3 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4I1p) 8 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4I1p) 10 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4I1m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4I1m) 1 (0 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family I1: the other five families hold, `F < 0` at an extreme ray -/
theorem drop4_I1 : ∃ (vp vm : Finset (Fin 4) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 4 g) ∧ Fgap vp vm lam (ofZ 4 g) < 0 :=
  ⟨_, _, 2, [-1, 0, 0, 1, 1, 1, 0, 0], capQ_cast _ d4I1_capp, capQ_cast _ d4I1_capm, by norm_num, (famI2_cast _ d4I1_I2), (by rw [conj_castQ]; exact famI1_cast _ d4I1_II1), (by rw [conj_castQ]; exact famI2_cast _ d4I1_II2), (by have h := famIIIa_cast _ _ 2 d4I1_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d4I1_IIIb; simpa using h), rays4_sound _ (by decide +kernel), d4I1_F⟩

/-- family I2 dropped: ray [-1, -1, 0, 0, 1, 1, 1, 0], F = -1 at lambda = 2 -/
def d4I2p : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)]
def d4I2m : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d4I2_capp : CapQ (tabQ 4 d4I2p) := by decide +kernel
theorem d4I2_capm : CapQ (tabQ 4 d4I2m) := by decide +kernel
theorem d4I2_I1 : FamI1Q (tabQ 4 d4I2p) := by decide +kernel
theorem d4I2_II1 : FamI1Q (conjQ (tabQ 4 d4I2m)) := by decide +kernel
theorem d4I2_II2 : FamI2Q (conjQ (tabQ 4 d4I2m)) := by decide +kernel
theorem d4I2_IIIa : FamIIIaQ (tabQ 4 d4I2p) (tabQ 4 d4I2m) 2 := by decide +kernel
theorem d4I2_IIIb : FamIIIbQ (tabQ 4 d4I2p) (tabQ 4 d4I2m) 2 := by decide +kernel
theorem d4I2_F : Fgap (castQ (tabQ 4 d4I2p)) (castQ (tabQ 4 d4I2m)) 2 (ofZ 4 [-1, -1, 0, 0, 1, 1, 1, 0]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d4I2_capp).1) (castQ_empty _ (d4I2_capm).1) [-1, -1, 0, 0, 1, 1, 1, 0] 1 (by decide) (by decide) [4] [0] [0] [3] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 d4I2p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4I2p) 4 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4I2p) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4I2m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4I2m) 3 (0 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family I2: the other five families hold, `F < 0` at an extreme ray -/
theorem drop4_I2 : ∃ (vp vm : Finset (Fin 4) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 4 g) ∧ Fgap vp vm lam (ofZ 4 g) < 0 :=
  ⟨_, _, 2, [-1, -1, 0, 0, 1, 1, 1, 0], capQ_cast _ d4I2_capp, capQ_cast _ d4I2_capm, by norm_num, (famI1_cast _ d4I2_I1), (by rw [conj_castQ]; exact famI1_cast _ d4I2_II1), (by rw [conj_castQ]; exact famI2_cast _ d4I2_II2), (by have h := famIIIa_cast _ _ 2 d4I2_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d4I2_IIIb; simpa using h), rays4_sound _ (by decide +kernel), d4I2_F⟩

/-- family II1 dropped: ray [-2, -1, -1, 0, 0, 0, -1, -1], F = -1 at lambda = 2 -/
def d4II1p : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ)]
def d4II1m : List ℚ := [(0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d4II1_capp : CapQ (tabQ 4 d4II1p) := by decide +kernel
theorem d4II1_capm : CapQ (tabQ 4 d4II1m) := by decide +kernel
theorem d4II1_I1 : FamI1Q (tabQ 4 d4II1p) := by decide +kernel
theorem d4II1_I2 : FamI2Q (tabQ 4 d4II1p) := by decide +kernel
theorem d4II1_II2 : FamI2Q (conjQ (tabQ 4 d4II1m)) := by decide +kernel
theorem d4II1_IIIa : FamIIIaQ (tabQ 4 d4II1p) (tabQ 4 d4II1m) 2 := by decide +kernel
theorem d4II1_IIIb : FamIIIbQ (tabQ 4 d4II1p) (tabQ 4 d4II1m) 2 := by decide +kernel
theorem d4II1_F : Fgap (castQ (tabQ 4 d4II1p)) (castQ (tabQ 4 d4II1m)) 2 (ofZ 4 [-2, -1, -1, 0, 0, 0, -1, -1]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d4II1_capp).1) (castQ_empty _ (d4II1_capm).1) [-2, -1, -1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [15, 5] [0, 0] [7, 1] [0, 0] [12, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 d4II1p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4II1m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4II1m) 1 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4II1m) 5 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4II1m) 7 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4II1m) 12 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4II1m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family II1: the other five families hold, `F < 0` at an extreme ray -/
theorem drop4_II1 : ∃ (vp vm : Finset (Fin 4) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 4 g) ∧ Fgap vp vm lam (ofZ 4 g) < 0 :=
  ⟨_, _, 2, [-2, -1, -1, 0, 0, 0, -1, -1], capQ_cast _ d4II1_capp, capQ_cast _ d4II1_capm, by norm_num, (famI1_cast _ d4II1_I1), (famI2_cast _ d4II1_I2), (by rw [conj_castQ]; exact famI2_cast _ d4II1_II2), (by have h := famIIIa_cast _ _ 2 d4II1_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d4II1_IIIb; simpa using h), rays4_sound _ (by decide +kernel), d4II1_F⟩

/-- family II2 dropped: ray [-2, -1, -1, 0, 0, 0, -1, -1], F = -1 at lambda = 2 -/
def d4II2p : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def d4II2m : List ℚ := [(0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 : ℚ)]
theorem d4II2_capp : CapQ (tabQ 4 d4II2p) := by decide +kernel
theorem d4II2_capm : CapQ (tabQ 4 d4II2m) := by decide +kernel
theorem d4II2_I1 : FamI1Q (tabQ 4 d4II2p) := by decide +kernel
theorem d4II2_I2 : FamI2Q (tabQ 4 d4II2p) := by decide +kernel
theorem d4II2_II1 : FamI1Q (conjQ (tabQ 4 d4II2m)) := by decide +kernel
theorem d4II2_IIIa : FamIIIaQ (tabQ 4 d4II2p) (tabQ 4 d4II2m) 2 := by decide +kernel
theorem d4II2_IIIb : FamIIIbQ (tabQ 4 d4II2p) (tabQ 4 d4II2m) 2 := by decide +kernel
theorem d4II2_F : Fgap (castQ (tabQ 4 d4II2p)) (castQ (tabQ 4 d4II2m)) 2 (ofZ 4 [-2, -1, -1, 0, 0, 0, -1, -1]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d4II2_capp).1) (castQ_empty _ (d4II2_capm).1) [-2, -1, -1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [15, 5] [0, 0] [7, 1] [0, 0] [12, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 d4II2p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4II2m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4II2m) 1 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4II2m) 5 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4II2m) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4II2m) 12 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4II2m) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family II2: the other five families hold, `F < 0` at an extreme ray -/
theorem drop4_II2 : ∃ (vp vm : Finset (Fin 4) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 4 g) ∧ Fgap vp vm lam (ofZ 4 g) < 0 :=
  ⟨_, _, 2, [-2, -1, -1, 0, 0, 0, -1, -1], capQ_cast _ d4II2_capp, capQ_cast _ d4II2_capm, by norm_num, (famI1_cast _ d4II2_I1), (famI2_cast _ d4II2_I2), (by rw [conj_castQ]; exact famI1_cast _ d4II2_II1), (by have h := famIIIa_cast _ _ 2 d4II2_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d4II2_IIIb; simpa using h), rays4_sound _ (by decide +kernel), d4II2_F⟩

/-- family IIIa dropped: ray [-2, -1, -1, 0, 2, 2, 1, 1], F = -1 at lambda = 2 -/
def d4IIIap : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def d4IIIam : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d4IIIa_capp : CapQ (tabQ 4 d4IIIap) := by decide +kernel
theorem d4IIIa_capm : CapQ (tabQ 4 d4IIIam) := by decide +kernel
theorem d4IIIa_I1 : FamI1Q (tabQ 4 d4IIIap) := by decide +kernel
theorem d4IIIa_I2 : FamI2Q (tabQ 4 d4IIIap) := by decide +kernel
theorem d4IIIa_II1 : FamI1Q (conjQ (tabQ 4 d4IIIam)) := by decide +kernel
theorem d4IIIa_II2 : FamI2Q (conjQ (tabQ 4 d4IIIam)) := by decide +kernel
theorem d4IIIa_IIIb : FamIIIbQ (tabQ 4 d4IIIap) (tabQ 4 d4IIIam) 2 := by decide +kernel
theorem d4IIIa_F : Fgap (castQ (tabQ 4 d4IIIap)) (castQ (tabQ 4 d4IIIam)) 2 (ofZ 4 [-2, -1, -1, 0, 2, 2, 1, 1]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d4IIIa_capp).1) (castQ_empty _ (d4IIIa_capm).1) [-2, -1, -1, 0, 2, 2, 1, 1] 2 (by decide) (by decide) [10, 0] [0, 0] [0, 0] [7, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 d4IIIap) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4IIIap) 3 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4IIIap) 10 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4IIIap) 15 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4IIIam) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4IIIam) 1 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4IIIam) 7 (0 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family IIIa: the other five families hold, `F < 0` at an extreme ray -/
theorem drop4_IIIa : ∃ (vp vm : Finset (Fin 4) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 4 g) ∧ Fgap vp vm lam (ofZ 4 g) < 0 :=
  ⟨_, _, 2, [-2, -1, -1, 0, 2, 2, 1, 1], capQ_cast _ d4IIIa_capp, capQ_cast _ d4IIIa_capm, by norm_num, (famI1_cast _ d4IIIa_I1), (famI2_cast _ d4IIIa_I2), (by rw [conj_castQ]; exact famI1_cast _ d4IIIa_II1), (by rw [conj_castQ]; exact famI2_cast _ d4IIIa_II2), (by have h := famIIIb_cast _ _ 2 d4IIIa_IIIb; simpa using h), rays4_sound _ (by decide +kernel), d4IIIa_F⟩

/-- family IIIb dropped: ray [-2, -2, -1, -1, 1, 1, 1, 0], F = -1 at lambda = 2 -/
def d4IIIbp : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)]
def d4IIIbm : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d4IIIb_capp : CapQ (tabQ 4 d4IIIbp) := by decide +kernel
theorem d4IIIb_capm : CapQ (tabQ 4 d4IIIbm) := by decide +kernel
theorem d4IIIb_I1 : FamI1Q (tabQ 4 d4IIIbp) := by decide +kernel
theorem d4IIIb_I2 : FamI2Q (tabQ 4 d4IIIbp) := by decide +kernel
theorem d4IIIb_II1 : FamI1Q (conjQ (tabQ 4 d4IIIbm)) := by decide +kernel
theorem d4IIIb_II2 : FamI2Q (conjQ (tabQ 4 d4IIIbm)) := by decide +kernel
theorem d4IIIb_IIIa : FamIIIaQ (tabQ 4 d4IIIbp) (tabQ 4 d4IIIbm) 2 := by decide +kernel
theorem d4IIIb_F : Fgap (castQ (tabQ 4 d4IIIbp)) (castQ (tabQ 4 d4IIIbm)) 2 (ofZ 4 [-2, -2, -1, -1, 1, 1, 1, 0]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d4IIIb_capp).1) (castQ_empty _ (d4IIIb_capm).1) [-2, -2, -1, -1, 1, 1, 1, 0] 2 (by decide) (by decide) [0, 0] [11, 0] [0, 0] [15, 3] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 4 d4IIIbp) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4IIIbp) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4IIIbm) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4IIIbm) 3 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4IIIbm) 11 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 4 d4IIIbm) 15 (1 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family IIIb: the other five families hold, `F < 0` at an extreme ray -/
theorem drop4_IIIb : ∃ (vp vm : Finset (Fin 4) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FanRay (ofZ 4 g) ∧ Fgap vp vm lam (ofZ 4 g) < 0 :=
  ⟨_, _, 2, [-2, -2, -1, -1, 1, 1, 1, 0], capQ_cast _ d4IIIb_capp, capQ_cast _ d4IIIb_capm, by norm_num, (famI1_cast _ d4IIIb_I1), (famI2_cast _ d4IIIb_I2), (by rw [conj_castQ]; exact famI1_cast _ d4IIIb_II1), (by rw [conj_castQ]; exact famI2_cast _ d4IIIb_II2), (by have h := famIIIa_cast _ _ 2 d4IIIb_IIIa; simpa using h), rays4_sound _ (by decide +kernel), d4IIIb_F⟩

end FanO

#print axioms FanO.drop4_I1
#print axioms FanO.drop4_I2
#print axioms FanO.drop4_II1
#print axioms FanO.drop4_II2
#print axioms FanO.drop4_IIIa
#print axioms FanO.drop4_IIIb
