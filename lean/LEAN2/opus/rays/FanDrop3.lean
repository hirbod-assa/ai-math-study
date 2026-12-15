import FanDropBase
import FanRays3

set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FanO

/-- family I1 dropped: ray [0, 0, 1, 1, 0, 0], F = -1/2 at lambda = 2 -/
def d3I1p : List ℚ := [(0 : ℚ), (1 / 2 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ)]
def d3I1m : List ℚ := [(0 : ℚ), (1 / 4 : ℚ), (1 / 2 : ℚ), (3 / 4 : ℚ), (1 / 4 : ℚ), (1 / 2 : ℚ), (3 / 4 : ℚ), (1 : ℚ)]
theorem d3I1_capp : CapQ (tabQ 3 d3I1p) := by decide +kernel
theorem d3I1_capm : CapQ (tabQ 3 d3I1m) := by decide +kernel
theorem d3I1_I2 : FamI2Q (tabQ 3 d3I1p) := by decide +kernel
theorem d3I1_II1 : FamI1Q (conjQ (tabQ 3 d3I1m)) := by decide +kernel
theorem d3I1_II2 : FamI2Q (conjQ (tabQ 3 d3I1m)) := by decide +kernel
theorem d3I1_IIIa : FamIIIaQ (tabQ 3 d3I1p) (tabQ 3 d3I1m) 2 := by decide +kernel
theorem d3I1_IIIb : FamIIIbQ (tabQ 3 d3I1p) (tabQ 3 d3I1m) 2 := by decide +kernel
theorem d3I1_F : Fgap (castQ (tabQ 3 d3I1p)) (castQ (tabQ 3 d3I1m)) 2 (ofZ 3 [0, 0, 1, 1, 0, 0]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d3I1_capp).1) (castQ_empty _ (d3I1_capm).1) [0, 0, 1, 1, 0, 0] 1 (by decide) (by decide) [5] [0] [4] [0] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 d3I1p) 1 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3I1p) 4 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3I1p) 5 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3I1m) 0 (0 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family I1: the other five families hold, `F < 0` at an extreme ray -/
theorem drop3_I1 : ∃ (vp vm : Finset (Fin 3) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 3 g) ∧ Fgap vp vm lam (ofZ 3 g) < 0 :=
  ⟨_, _, 2, [0, 0, 1, 1, 0, 0], capQ_cast _ d3I1_capp, capQ_cast _ d3I1_capm, by norm_num, (famI2_cast _ d3I1_I2), (by rw [conj_castQ]; exact famI1_cast _ d3I1_II1), (by rw [conj_castQ]; exact famI2_cast _ d3I1_II2), (by have h := famIIIa_cast _ _ 2 d3I1_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d3I1_IIIb; simpa using h), rays3_sound _ (by decide +kernel), d3I1_F⟩

/-- family I2 dropped: ray [-1, 0, 0, 1, 1, 0], F = -1 at lambda = 2 -/
def d3I2p : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ)]
def d3I2m : List ℚ := [(0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d3I2_capp : CapQ (tabQ 3 d3I2p) := by decide +kernel
theorem d3I2_capm : CapQ (tabQ 3 d3I2m) := by decide +kernel
theorem d3I2_I1 : FamI1Q (tabQ 3 d3I2p) := by decide +kernel
theorem d3I2_II1 : FamI1Q (conjQ (tabQ 3 d3I2m)) := by decide +kernel
theorem d3I2_II2 : FamI2Q (conjQ (tabQ 3 d3I2m)) := by decide +kernel
theorem d3I2_IIIa : FamIIIaQ (tabQ 3 d3I2p) (tabQ 3 d3I2m) 2 := by decide +kernel
theorem d3I2_IIIb : FamIIIbQ (tabQ 3 d3I2p) (tabQ 3 d3I2m) 2 := by decide +kernel
theorem d3I2_F : Fgap (castQ (tabQ 3 d3I2p)) (castQ (tabQ 3 d3I2m)) 2 (ofZ 3 [-1, 0, 0, 1, 1, 0]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d3I2_capp).1) (castQ_empty _ (d3I2_capm).1) [-1, 0, 0, 1, 1, 0] 1 (by decide) (by decide) [2] [0] [0] [1] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 d3I2p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3I2p) 2 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3I2p) 3 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3I2m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3I2m) 1 (0 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family I2: the other five families hold, `F < 0` at an extreme ray -/
theorem drop3_I2 : ∃ (vp vm : Finset (Fin 3) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 3 g) ∧ Fgap vp vm lam (ofZ 3 g) < 0 :=
  ⟨_, _, 2, [-1, 0, 0, 1, 1, 0], capQ_cast _ d3I2_capp, capQ_cast _ d3I2_capm, by norm_num, (famI1_cast _ d3I2_I1), (by rw [conj_castQ]; exact famI1_cast _ d3I2_II1), (by rw [conj_castQ]; exact famI2_cast _ d3I2_II2), (by have h := famIIIa_cast _ _ 2 d3I2_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d3I2_IIIb; simpa using h), rays3_sound _ (by decide +kernel), d3I2_F⟩

/-- family II1 dropped: ray [-1, -1, 0, 0, -1, -1], F = -1 at lambda = 2 -/
def d3II1p : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def d3II1m : List ℚ := [(0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ)]
theorem d3II1_capp : CapQ (tabQ 3 d3II1p) := by decide +kernel
theorem d3II1_capm : CapQ (tabQ 3 d3II1m) := by decide +kernel
theorem d3II1_I1 : FamI1Q (tabQ 3 d3II1p) := by decide +kernel
theorem d3II1_I2 : FamI2Q (tabQ 3 d3II1p) := by decide +kernel
theorem d3II1_II2 : FamI2Q (conjQ (tabQ 3 d3II1m)) := by decide +kernel
theorem d3II1_IIIa : FamIIIaQ (tabQ 3 d3II1p) (tabQ 3 d3II1m) 2 := by decide +kernel
theorem d3II1_IIIb : FamIIIbQ (tabQ 3 d3II1p) (tabQ 3 d3II1m) 2 := by decide +kernel
theorem d3II1_F : Fgap (castQ (tabQ 3 d3II1p)) (castQ (tabQ 3 d3II1m)) 2 (ofZ 3 [-1, -1, 0, 0, -1, -1]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d3II1_capp).1) (castQ_empty _ (d3II1_capm).1) [-1, -1, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [7, 2] [0, 0] [3, 0] [0, 0] [6, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 d3II1p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3II1m) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3II1m) 2 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3II1m) 3 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3II1m) 6 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3II1m) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family II1: the other five families hold, `F < 0` at an extreme ray -/
theorem drop3_II1 : ∃ (vp vm : Finset (Fin 3) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 3 g) ∧ Fgap vp vm lam (ofZ 3 g) < 0 :=
  ⟨_, _, 2, [-1, -1, 0, 0, -1, -1], capQ_cast _ d3II1_capp, capQ_cast _ d3II1_capm, by norm_num, (famI1_cast _ d3II1_I1), (famI2_cast _ d3II1_I2), (by rw [conj_castQ]; exact famI2_cast _ d3II1_II2), (by have h := famIIIa_cast _ _ 2 d3II1_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d3II1_IIIb; simpa using h), rays3_sound _ (by decide +kernel), d3II1_F⟩

/-- family II2 dropped: ray [-1, 0, 0, 0, 0, -1], F = -1 at lambda = 2 -/
def d3II2p : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def d3II2m : List ℚ := [(0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (1 / 2 : ℚ), (1 : ℚ)]
theorem d3II2_capp : CapQ (tabQ 3 d3II2p) := by decide +kernel
theorem d3II2_capm : CapQ (tabQ 3 d3II2m) := by decide +kernel
theorem d3II2_I1 : FamI1Q (tabQ 3 d3II2p) := by decide +kernel
theorem d3II2_I2 : FamI2Q (tabQ 3 d3II2p) := by decide +kernel
theorem d3II2_II1 : FamI1Q (conjQ (tabQ 3 d3II2m)) := by decide +kernel
theorem d3II2_IIIa : FamIIIaQ (tabQ 3 d3II2p) (tabQ 3 d3II2m) 2 := by decide +kernel
theorem d3II2_IIIb : FamIIIbQ (tabQ 3 d3II2p) (tabQ 3 d3II2m) 2 := by decide +kernel
theorem d3II2_F : Fgap (castQ (tabQ 3 d3II2p)) (castQ (tabQ 3 d3II2m)) 2 (ofZ 3 [-1, 0, 0, 0, 0, -1]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d3II2_capp).1) (castQ_empty _ (d3II2_capm).1) [-1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [5] [0] [1] [0] [4] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 d3II2p) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3II2m) 1 (1 / 2 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3II2m) 4 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3II2m) 5 (1 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family II2: the other five families hold, `F < 0` at an extreme ray -/
theorem drop3_II2 : ∃ (vp vm : Finset (Fin 3) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 3 g) ∧ Fgap vp vm lam (ofZ 3 g) < 0 :=
  ⟨_, _, 2, [-1, 0, 0, 0, 0, -1], capQ_cast _ d3II2_capp, capQ_cast _ d3II2_capm, by norm_num, (famI1_cast _ d3II2_I1), (famI2_cast _ d3II2_I2), (by rw [conj_castQ]; exact famI1_cast _ d3II2_II1), (by have h := famIIIa_cast _ _ 2 d3II2_IIIa; simpa using h), (by have h := famIIIb_cast _ _ 2 d3II2_IIIb; simpa using h), rays3_sound _ (by decide +kernel), d3II2_F⟩

/-- family IIIa dropped: ray [-1, -1, 0, 1, 1, 1], F = -1 at lambda = 2 -/
def d3IIIap : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def d3IIIam : List ℚ := [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d3IIIa_capp : CapQ (tabQ 3 d3IIIap) := by decide +kernel
theorem d3IIIa_capm : CapQ (tabQ 3 d3IIIam) := by decide +kernel
theorem d3IIIa_I1 : FamI1Q (tabQ 3 d3IIIap) := by decide +kernel
theorem d3IIIa_I2 : FamI2Q (tabQ 3 d3IIIap) := by decide +kernel
theorem d3IIIa_II1 : FamI1Q (conjQ (tabQ 3 d3IIIam)) := by decide +kernel
theorem d3IIIa_II2 : FamI2Q (conjQ (tabQ 3 d3IIIam)) := by decide +kernel
theorem d3IIIa_IIIb : FamIIIbQ (tabQ 3 d3IIIap) (tabQ 3 d3IIIam) 2 := by decide +kernel
theorem d3IIIa_F : Fgap (castQ (tabQ 3 d3IIIap)) (castQ (tabQ 3 d3IIIam)) 2 (ofZ 3 [-1, -1, 0, 1, 1, 1]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d3IIIa_capp).1) (castQ_empty _ (d3IIIa_capm).1) [-1, -1, 0, 1, 1, 1] 1 (by decide) (by decide) [4] [0] [0] [3] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 d3IIIap) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3IIIap) 4 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3IIIap) 7 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3IIIam) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3IIIam) 3 (0 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family IIIa: the other five families hold, `F < 0` at an extreme ray -/
theorem drop3_IIIa : ∃ (vp vm : Finset (Fin 3) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIb vp vm lam ∧ FanRay (ofZ 3 g) ∧ Fgap vp vm lam (ofZ 3 g) < 0 :=
  ⟨_, _, 2, [-1, -1, 0, 1, 1, 1], capQ_cast _ d3IIIa_capp, capQ_cast _ d3IIIa_capm, by norm_num, (famI1_cast _ d3IIIa_I1), (famI2_cast _ d3IIIa_I2), (by rw [conj_castQ]; exact famI1_cast _ d3IIIa_II1), (by rw [conj_castQ]; exact famI2_cast _ d3IIIa_II2), (by have h := famIIIb_cast _ _ 2 d3IIIa_IIIb; simpa using h), rays3_sound _ (by decide +kernel), d3IIIa_F⟩

/-- family IIIb dropped: ray [-2, -1, -1, 1, 1, 0], F = -1 at lambda = 2 -/
def d3IIIbp : List ℚ := [(0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (1 : ℚ)]
def d3IIIbm : List ℚ := [(0 : ℚ), (0 : ℚ), (1 / 2 : ℚ), (1 / 2 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ), (1 : ℚ)]
theorem d3IIIb_capp : CapQ (tabQ 3 d3IIIbp) := by decide +kernel
theorem d3IIIb_capm : CapQ (tabQ 3 d3IIIbm) := by decide +kernel
theorem d3IIIb_I1 : FamI1Q (tabQ 3 d3IIIbp) := by decide +kernel
theorem d3IIIb_I2 : FamI2Q (tabQ 3 d3IIIbp) := by decide +kernel
theorem d3IIIb_II1 : FamI1Q (conjQ (tabQ 3 d3IIIbm)) := by decide +kernel
theorem d3IIIb_II2 : FamI2Q (conjQ (tabQ 3 d3IIIbm)) := by decide +kernel
theorem d3IIIb_IIIa : FamIIIaQ (tabQ 3 d3IIIbp) (tabQ 3 d3IIIbm) 2 := by decide +kernel
theorem d3IIIb_F : Fgap (castQ (tabQ 3 d3IIIbp)) (castQ (tabQ 3 d3IIIbm)) 2 (ofZ 3 [-2, -1, -1, 1, 1, 0]) < 0 := by
  rw [Fgap_masks 2 (castQ_empty _ (d3IIIb_capp).1) (castQ_empty _ (d3IIIb_capm).1) [-2, -1, -1, 1, 1, 0] 2 (by decide) (by decide) [0, 0] [5, 0] [0, 0] [7, 1] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [castQ_sb (tabQ 3 d3IIIbp) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3IIIbp) 3 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3IIIbm) 0 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3IIIbm) 1 (0 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3IIIbm) 5 (1 : ℚ) (by decide +kernel)]
  rw [castQ_sb (tabQ 3 d3IIIbm) 7 (1 : ℚ) (by decide +kernel)]
  norm_num
/-- dropping family IIIb: the other five families hold, `F < 0` at an extreme ray -/
theorem drop3_IIIb : ∃ (vp vm : Finset (Fin 3) → ℝ) (lam : ℝ) (g : List ℤ), LPF.IsCapacity vp ∧ LPF.IsCapacity vm ∧ 0 < lam ∧ FamI1 vp ∧ FamI2 vp ∧ FamI1 (LPF.conj vm) ∧ FamI2 (LPF.conj vm) ∧ FamIIIa vp vm lam ∧ FanRay (ofZ 3 g) ∧ Fgap vp vm lam (ofZ 3 g) < 0 :=
  ⟨_, _, 2, [-2, -1, -1, 1, 1, 0], capQ_cast _ d3IIIb_capp, capQ_cast _ d3IIIb_capm, by norm_num, (famI1_cast _ d3IIIb_I1), (famI2_cast _ d3IIIb_I2), (by rw [conj_castQ]; exact famI1_cast _ d3IIIb_II1), (by rw [conj_castQ]; exact famI2_cast _ d3IIIb_II2), (by have h := famIIIa_cast _ _ 2 d3IIIb_IIIa; simpa using h), rays3_sound _ (by decide +kernel), d3IIIb_F⟩

end FanO

#print axioms FanO.drop3_I1
#print axioms FanO.drop3_I2
#print axioms FanO.drop3_II1
#print axioms FanO.drop3_II2
#print axioms FanO.drop3_IIIa
#print axioms FanO.drop3_IIIb
