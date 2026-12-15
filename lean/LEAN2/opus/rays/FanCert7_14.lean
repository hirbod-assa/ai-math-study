import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert7_2100 : CertP 7 [0, 1, 1, 1, 1, 1, 2, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 2, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [71, 2] [0, 0] [126, 64] [0, 0] [3, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 64 71 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2101 : CertP 7 [0, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [79, 2] [0, 0] [126, 64] [0, 0] [3, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 64 79 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2102 : CertP 7 [0, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [95, 2] [0, 0] [126, 64] [0, 0] [3, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2103 : CertP 7 [0, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, 0, 0] 2 (by decide) (by decide) [127, 66] [0, 0] [126, 64] [0, 0] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 64 66 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_2104 : CertP 7 [0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [79, 6] [0, 0] [126, 64] [0, 0] [7, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 64 79 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2105 : CertP 7 [0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [95, 6] [0, 0] [126, 64] [0, 0] [7, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2106 : CertP 7 [0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, 0, 0] 2 (by decide) (by decide) [127, 70] [0, 0] [126, 64] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 64 70 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_2107 : CertP 7 [0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [95, 14] [0, 0] [126, 64] [0, 0] [15, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 14 15 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2108 : CertP 7 [0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 78] [0, 0] [126, 64] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 14 15 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 14 64 78 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_2109 : CertP 7 [0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 94] [0, 0] [126, 64] [0, 0] [31, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 94 95 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_2110 : CertP 7 [0, 1, 1, 1, 1, 1, 3, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 3, 1, 1, 0, -1, -1, -1, -1] 3 (by decide) (by decide) [71, 66, 0] [0, 0, 0] [126, 64, 64] [0, 0, 0] [3, 0, 0] [120, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 64 66 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 64 71 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2111 : CertP 7 [0, 1, 1, 1, 1, 1, 3, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 3, 1, 1, 0, 0, -1, -1, -1] 3 (by decide) (by decide) [79, 66, 0] [0, 0, 0] [126, 64, 64] [0, 0, 0] [3, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 64 66 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 64 79 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2112 : CertP 7 [0, 1, 1, 1, 1, 1, 3, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 3, 1, 1, 0, 0, 0, -1, -1] 3 (by decide) (by decide) [95, 66, 0] [0, 0, 0] [126, 64, 64] [0, 0, 0] [3, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 64 66 (by decide) (by decide)
  have r3 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2113 : CertP 7 [0, 1, 1, 1, 1, 1, 3, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 3, 1, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [79, 70, 0] [0, 0, 0] [126, 64, 64] [0, 0, 0] [7, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 64 70 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 64 79 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2114 : CertP 7 [0, 1, 1, 1, 1, 1, 3, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 3, 1, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [95, 70, 0] [0, 0, 0] [126, 64, 64] [0, 0, 0] [7, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 64 70 (by decide) (by decide)
  have r3 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2115 : CertP 7 [0, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [95, 78, 0] [0, 0, 0] [126, 64, 64] [0, 0, 0] [15, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 14 15 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 14 64 78 (by decide) (by decide)
  have r3 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2116 : CertP 7 [0, 1, 1, 1, 1, 2, 2, -1, -1, -2, -2, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, -1, -1, -2, -2, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [93, 0, 0] [126, 96, 0] [0, 0, 0] [0, 0, 0] [127, 124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 2 96 98 (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 29 34 63 93 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 98 29 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2117 : CertP 7 [0, 1, 1, 1, 1, 2, 2, -1, -1, -2, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, -1, -1, -2, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [29, 0] [126, 96] [0, 0] [0, 0] [127, 124] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 96 98 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 98 29 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2118 : CertP 7 [0, 1, 1, 1, 1, 2, 2, -1, -1, -1, -2, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, -1, -1, -1, -2, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [89, 0, 0] [126, 96, 0] [0, 0, 0] [0, 0, 0] [127, 120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 38 39 89 88 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 96 103 120 31 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 24 39 63 88 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 126 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_2119 : CertP 7 [0, 1, 1, 1, 1, 2, 2, -1, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, -1, -1, -1, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [25, 0] [126, 96] [0, 0] [0, 0] [127, 120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 96 102 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 102 25 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2120 : CertP 7 [0, 1, 1, 1, 1, 2, 2, -1, -1, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, -1, -1, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [81, 0, 0] [126, 96, 0] [0, 0, 0] [0, 0, 0] [127, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 1 14 15 126 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 14 96 110 (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 17 46 63 81 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 110 17 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2121 : CertP 7 [0, 1, 1, 1, 1, 2, 2, -1, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, -1, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [17, 0] [126, 96] [0, 0] [0, 0] [127, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 14 15 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 14 96 110 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 110 17 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2122 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [34, 0] [0, 0] [126, 96] [0, 0] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2123 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [98, 0] [0, 0] [126, 96] [0, 0] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 96 98 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2124 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [38, 0] [0, 0] [126, 96] [0, 0] [0, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 96 102 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 25 38 63 102 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2125 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [102, 0] [0, 0] [126, 96] [0, 0] [0, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 96 102 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2126 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [46, 0] [0, 0] [126, 96] [0, 0] [0, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 46 47 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2127 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [110, 0] [0, 0] [126, 96] [0, 0] [0, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 14 15 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 14 96 110 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2128 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [35, 0] [0, 0] [126, 96] [0, 0] [1, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2129 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [99, 0] [0, 0] [126, 96] [0, 0] [1, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2130 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [39, 0] [0, 0] [126, 96] [0, 0] [1, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2131 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [103, 0] [0, 0] [126, 96] [0, 0] [1, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 96 103 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2132 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [47, 0] [0, 0] [126, 96] [0, 0] [1, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2133 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [111, 0] [0, 0] [126, 96] [0, 0] [1, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2134 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [39, 2] [0, 0] [126, 96] [0, 0] [3, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2135 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [103, 2] [0, 0] [126, 96] [0, 0] [3, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 96 103 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2136 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [47, 2] [0, 0] [126, 96] [0, 0] [3, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2137 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [111, 2] [0, 0] [126, 96] [0, 0] [3, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2138 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0, 0, -2] 2 (by decide) (by decide) [63, 34] [0, 0] [126, 96] [0, 0] [3, 0] [64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2139 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0, 0, -1] 2 (by decide) (by decide) [127, 34] [0, 0] [126, 96] [0, 0] [3, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2140 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0, 0, 0] 2 (by decide) (by decide) [127, 98] [0, 0] [126, 96] [0, 0] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 96 98 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_2141 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1, -1, -2] 2 (by decide) (by decide) [47, 6] [0, 0] [126, 96] [0, 0] [7, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2142 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [111, 6] [0, 0] [126, 96] [0, 0] [7, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2143 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, -2] 2 (by decide) (by decide) [63, 38] [0, 0] [126, 96] [0, 0] [7, 0] [64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 96 102 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 25 38 63 102 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2144 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, -1] 2 (by decide) (by decide) [127, 38] [0, 0] [126, 96] [0, 0] [7, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 96 102 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 25 38 63 102 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2145 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0] 2 (by decide) (by decide) [127, 102] [0, 0] [126, 96] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 96 102 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_2146 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, -2] 2 (by decide) (by decide) [63, 46] [0, 0] [126, 96] [0, 0] [15, 0] [64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 46 47 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2147 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [127, 46] [0, 0] [126, 96] [0, 0] [15, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 46 47 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2148 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 110] [0, 0] [126, 96] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 14 15 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 14 96 110 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_2149 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 0] 3 (by decide) (by decide) [127, 127, 34] [0, 0, 0] [126, 96, 0] [0, 0, 0] [63, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert7_2150 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [127, 127, 38] [0, 0, 0] [126, 96, 0] [0, 0, 0] [63, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 96 102 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 25 38 63 102 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert7_2151 : CertP 7 [0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [127, 127, 46] [0, 0, 0] [126, 96, 0] [0, 0, 0] [63, 15, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 46 47 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert7_2152 : CertP 7 [0, 1, 1, 1, 1, 2, 3, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 3, 1, 1, 0, -1, -1, -1, -1] 3 (by decide) (by decide) [103, 66, 0] [0, 0, 0] [126, 96, 64] [0, 0, 0] [3, 0, 0] [120, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 64 66 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 96 103 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2153 : CertP 7 [0, 1, 1, 1, 1, 2, 3, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 3, 1, 1, 0, 0, -1, -1, -1] 3 (by decide) (by decide) [111, 66, 0] [0, 0, 0] [126, 96, 64] [0, 0, 0] [3, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 64 66 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2154 : CertP 7 [0, 1, 1, 1, 1, 2, 3, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 2, 3, 1, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [111, 70, 0] [0, 0, 0] [126, 96, 64] [0, 0, 0] [7, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 64 70 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2155 : CertP 7 [0, 1, 1, 1, 1, 3, 3, 1, 1, 0, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 3, 3, 1, 1, 0, -1, -1, -1, -3] 3 (by decide) (by decide) [39, 34, 0] [0, 0, 0] [126, 96, 96] [0, 0, 0] [3, 0, 0] [120, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * r5 + (1 : ℝ) * r6 + (3 : ℝ) * q1

theorem cert7_2156 : CertP 7 [0, 1, 1, 1, 1, 3, 3, 1, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 3, 3, 1, 1, 0, -1, -1, -1, -2] 3 (by decide) (by decide) [103, 34, 0] [0, 0, 0] [126, 96, 96] [0, 0, 0] [3, 0, 0] [120, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 96 103 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2157 : CertP 7 [0, 1, 1, 1, 1, 3, 3, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 3, 3, 1, 1, 0, -1, -1, -1, -1] 3 (by decide) (by decide) [103, 98, 0] [0, 0, 0] [126, 96, 96] [0, 0, 0] [3, 0, 0] [120, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 96 98 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 96 103 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2158 : CertP 7 [0, 1, 1, 1, 1, 3, 3, 1, 1, 0, 0, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 3, 3, 1, 1, 0, 0, -1, -1, -3] 3 (by decide) (by decide) [47, 34, 0] [0, 0, 0] [126, 96, 96] [0, 0, 0] [3, 0, 0] [112, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * r5 + (1 : ℝ) * r6 + (3 : ℝ) * q1

theorem cert7_2159 : CertP 7 [0, 1, 1, 1, 1, 3, 3, 1, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 3, 3, 1, 1, 0, 0, -1, -1, -2] 3 (by decide) (by decide) [111, 34, 0] [0, 0, 0] [126, 96, 96] [0, 0, 0] [3, 0, 0] [112, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2160 : CertP 7 [0, 1, 1, 1, 1, 3, 3, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 3, 3, 1, 1, 0, 0, -1, -1, -1] 3 (by decide) (by decide) [111, 98, 0] [0, 0, 0] [126, 96, 96] [0, 0, 0] [3, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 96 98 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2161 : CertP 7 [0, 1, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1, -1, -3] 3 (by decide) (by decide) [47, 38, 0] [0, 0, 0] [126, 96, 96] [0, 0, 0] [7, 0, 0] [112, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 96 102 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 25 38 63 102 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (1 : ℝ) * r7 + (3 : ℝ) * q1

theorem cert7_2162 : CertP 7 [0, 1, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1, -1, -2] 3 (by decide) (by decide) [111, 38, 0] [0, 0, 0] [126, 96, 96] [0, 0, 0] [7, 0, 0] [112, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 96 102 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 25 38 63 102 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2163 : CertP 7 [0, 1, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [111, 102, 0] [0, 0, 0] [126, 96, 96] [0, 0, 0] [7, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 96 102 (by decide) (by decide)
  have r3 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2164 : CertP 7 [0, 1, 1, 1, 2, 2, 2, -1, -1, -2, -2, -2, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, -1, -1, -2, -2, -2, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [109, 0, 0] [126, 112, 0] [0, 0, 0] [0, 0, 0] [127, 124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 13 18 31 109 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 114 13 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2165 : CertP 7 [0, 1, 1, 1, 2, 2, 2, -1, -1, -2, -2, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, -1, -1, -2, -2, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [77, 0, 0] [126, 112, 0] [0, 0, 0] [0, 0, 0] [127, 124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 50 51 77 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 48 51 124 79 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 126 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_2166 : CertP 7 [0, 1, 1, 1, 2, 2, 2, -1, -1, -2, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, -1, -1, -2, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [13, 0] [126, 112] [0, 0] [0, 0] [127, 124] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 114 13 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2167 : CertP 7 [0, 1, 1, 1, 2, 2, 2, -1, -1, -1, -2, -2, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, -1, -1, -1, -2, -2, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [105, 0, 0] [126, 112, 0] [0, 0, 0] [0, 0, 0] [127, 120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 9 22 31 105 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 126 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_2168 : CertP 7 [0, 1, 1, 1, 2, 2, 2, -1, -1, -1, -2, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, -1, -1, -1, -2, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [73, 0, 0] [126, 112, 0] [0, 0, 0] [0, 0, 0] [127, 120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 54 55 73 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 126 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_2169 : CertP 7 [0, 1, 1, 1, 2, 2, 2, -1, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, -1, -1, -1, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [9, 0] [126, 112] [0, 0] [0, 0] [127, 120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 126 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_2170 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [18, 0] [0, 0] [126, 112] [0, 0] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 13 18 31 114 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2171 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [50, 0] [0, 0] [126, 112] [0, 0] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 48 50 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2172 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [114, 0] [0, 0] [126, 112] [0, 0] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2173 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 0, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 0, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [22, 0] [0, 0] [126, 112] [0, 0] [0, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 22 23 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 104 23 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2174 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 0, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 0, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [54, 0] [0, 0] [126, 112] [0, 0] [0, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 54 55 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2175 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 0, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [118, 0] [0, 0] [126, 112] [0, 0] [0, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 112 118 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2176 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [19, 0] [0, 0] [126, 112] [0, 0] [1, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2177 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [51, 0] [0, 0] [126, 112] [0, 0] [1, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 48 51 124 79 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 76 51 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2178 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [115, 0] [0, 0] [126, 112] [0, 0] [1, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2179 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [23, 0] [0, 0] [126, 112] [0, 0] [1, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 104 23 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2180 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [55, 0] [0, 0] [126, 112] [0, 0] [1, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2181 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [119, 0] [0, 0] [126, 112] [0, 0] [1, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2182 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [23, 2] [0, 0] [126, 112] [0, 0] [3, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 104 23 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2183 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [55, 2] [0, 0] [126, 112] [0, 0] [3, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2184 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [119, 2] [0, 0] [126, 112] [0, 0] [3, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2185 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, -2, -2] 2 (by decide) (by decide) [31, 18] [0, 0] [126, 112] [0, 0] [3, 0] [96, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 13 18 31 114 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2186 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, -1, -2] 2 (by decide) (by decide) [63, 18] [0, 0] [126, 112] [0, 0] [3, 0] [96, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 13 18 31 114 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2187 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [127, 18] [0, 0] [126, 112] [0, 0] [3, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 18 19 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2188 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, 0, -2] 2 (by decide) (by decide) [63, 50] [0, 0] [126, 112] [0, 0] [3, 0] [64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 48 50 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2189 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, 0, -1] 2 (by decide) (by decide) [127, 50] [0, 0] [126, 112] [0, 0] [3, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 48 50 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2190 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0] 2 (by decide) (by decide) [127, 114] [0, 0] [126, 112] [0, 0] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_2191 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -2, -2] 2 (by decide) (by decide) [31, 22] [0, 0] [126, 112] [0, 0] [7, 0] [96, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 22 23 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2192 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -1, -2] 2 (by decide) (by decide) [63, 22] [0, 0] [126, 112] [0, 0] [7, 0] [96, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 112 118 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 9 22 31 118 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2193 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [127, 22] [0, 0] [126, 112] [0, 0] [7, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 22 23 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2194 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, -2] 2 (by decide) (by decide) [63, 54] [0, 0] [126, 112] [0, 0] [7, 0] [64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 54 55 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2195 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, -1] 2 (by decide) (by decide) [127, 54] [0, 0] [126, 112] [0, 0] [7, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 54 55 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2196 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0] 2 (by decide) (by decide) [127, 118] [0, 0] [126, 112] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 112 118 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_2197 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, -2] 3 (by decide) (by decide) [63, 63, 18] [0, 0, 0] [126, 112, 0] [0, 0, 0] [31, 3, 0] [64, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 18 19 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2198 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0] 3 (by decide) (by decide) [127, 127, 18] [0, 0, 0] [126, 112, 0] [0, 0, 0] [31, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 18 19 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert7_2199 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0] 3 (by decide) (by decide) [127, 127, 50] [0, 0, 0] [126, 112, 0] [0, 0, 0] [63, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 48 50 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert7_2200 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, -2] 3 (by decide) (by decide) [63, 63, 22] [0, 0, 0] [126, 112, 0] [0, 0, 0] [31, 7, 0] [64, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 112 118 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 9 22 31 118 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2201 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0] 3 (by decide) (by decide) [127, 127, 22] [0, 0, 0] [126, 112, 0] [0, 0, 0] [31, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 22 23 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert7_2202 : CertP 7 [0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [127, 127, 54] [0, 0, 0] [126, 112, 0] [0, 0, 0] [63, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 54 55 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert7_2203 : CertP 7 [0, 1, 1, 1, 2, 2, 3, -1, -1, -2, -2, -2, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, -1, -1, -2, -2, -2, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [45, 0, 0] [126, 112, 64] [0, 0, 0] [0, 0, 0] [127, 124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 82 83 45 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 126 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_2204 : CertP 7 [0, 1, 1, 1, 2, 2, 3, -1, -1, -1, -2, -2, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, -1, -1, -1, -2, -2, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [41, 0, 0] [126, 112, 64] [0, 0, 0] [0, 0, 0] [127, 120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 86 87 41 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 126 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_2205 : CertP 7 [0, 1, 1, 1, 2, 2, 3, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, 0, 0, -1, -1, -1, -2, -2] 3 (by decide) (by decide) [82, 0, 0] [0, 0, 0] [126, 112, 64] [0, 0, 0] [0, 0, 0] [124, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 94 95 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 12 82 94 115 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2206 : CertP 7 [0, 1, 1, 1, 2, 2, 3, 0, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, 0, 0, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [86, 0, 0] [0, 0, 0] [126, 112, 64] [0, 0, 0] [0, 0, 0] [120, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 86 87 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 23 64 87 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 104 23 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2207 : CertP 7 [0, 1, 1, 1, 2, 2, 3, 1, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, 1, 0, -1, -1, -1, -2, -2] 3 (by decide) (by decide) [83, 0, 0] [0, 0, 0] [126, 112, 64] [0, 0, 0] [1, 0, 0] [124, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 19 64 83 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2208 : CertP 7 [0, 1, 1, 1, 2, 2, 3, 1, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, 1, 0, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [87, 0, 0] [0, 0, 0] [126, 112, 64] [0, 0, 0] [1, 0, 0] [120, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 23 64 87 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 104 23 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2209 : CertP 7 [0, 1, 1, 1, 2, 2, 3, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, 1, 1, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [87, 2, 0] [0, 0, 0] [126, 112, 64] [0, 0, 0] [3, 0, 0] [120, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 80 87 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 16 64 80 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2210 : CertP 7 [0, 1, 1, 1, 2, 2, 3, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, 1, 1, 0, -1, -1, -1, -1] 3 (by decide) (by decide) [119, 66, 0] [0, 0, 0] [126, 112, 64] [0, 0, 0] [3, 0, 0] [120, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 64 66 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2211 : CertP 7 [0, 1, 1, 1, 2, 2, 3, 1, 1, 0, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, 1, 1, 0, 0, 0, -2, -2] 3 (by decide) (by decide) [95, 18, 0] [0, 0, 0] [126, 112, 64] [0, 0, 0] [3, 0, 0] [96, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 13 18 31 114 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2212 : CertP 7 [0, 1, 1, 1, 2, 2, 3, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, 1, 1, 0, 0, 0, -1, -1] 3 (by decide) (by decide) [127, 82, 0] [0, 0, 0] [126, 112, 64] [0, 0, 0] [3, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 94 95 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 12 82 94 115 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2213 : CertP 7 [0, 1, 1, 1, 2, 2, 3, 1, 1, 1, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, 1, 1, 1, 0, 0, -2, -2] 3 (by decide) (by decide) [95, 22, 0] [0, 0, 0] [126, 112, 64] [0, 0, 0] [7, 0, 0] [96, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 112 118 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 9 22 31 118 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2214 : CertP 7 [0, 1, 1, 1, 2, 2, 3, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, 1, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [127, 86, 0] [0, 0, 0] [126, 112, 64] [0, 0, 0] [7, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 86 87 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 80 87 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 16 64 80 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2215 : CertP 7 [0, 1, 1, 1, 2, 2, 3, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, 2, 2, 1, 1, 1, 0, 0] 3 (by decide) (by decide) [127, 127, 82] [0, 0, 0] [126, 112, 64] [0, 0, 0] [31, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 94 95 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 12 82 94 115 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_2216 : CertP 7 [0, 1, 1, 1, 2, 2, 3, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 3, 2, 2, 2, 1, 1, 0, 0] 3 (by decide) (by decide) [127, 127, 86] [0, 0, 0] [126, 112, 64] [0, 0, 0] [31, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 86 87 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 80 87 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 16 64 80 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_2217 : CertP 7 [0, 1, 1, 1, 2, 2, 4, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 4, 1, 1, 0, -1, -1, -2, -2] 4 (by decide) (by decide) [87, 66, 0, 0] [0, 0, 0, 0] [126, 112, 64, 64] [0, 0, 0, 0] [3, 0, 0, 0] [120, 96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 64 66 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 80 87 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI1 hpc1 16 64 80 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2218 : CertP 7 [0, 1, 1, 1, 2, 2, 4, 1, 1, 0, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 4, 1, 1, 0, 0, 0, -2, -2] 4 (by decide) (by decide) [95, 82, 0, 0] [0, 0, 0, 0] [126, 112, 64, 64] [0, 0, 0, 0] [3, 0, 0, 0] [96, 96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 94 95 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 12 82 94 115 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2219 : CertP 7 [0, 1, 1, 1, 2, 2, 4, 1, 1, 1, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 2, 4, 1, 1, 1, 0, 0, -2, -2] 4 (by decide) (by decide) [95, 86, 0, 0] [0, 0, 0, 0] [126, 112, 64, 64] [0, 0, 0, 0] [7, 0, 0, 0] [96, 96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 86 87 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 80 87 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 16 64 80 (by decide) (by decide)
  have r5 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2220 : CertP 7 [0, 1, 1, 1, 2, 3, 3, 1, 1, 0, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 3, 3, 1, 1, 0, -1, -1, -1, -3] 3 (by decide) (by decide) [55, 34, 0] [0, 0, 0] [126, 112, 96] [0, 0, 0] [3, 0, 0] [120, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (1 : ℝ) * r7 + (3 : ℝ) * q1

theorem cert7_2221 : CertP 7 [0, 1, 1, 1, 2, 3, 3, 1, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 3, 3, 1, 1, 0, -1, -1, -1, -2] 3 (by decide) (by decide) [119, 34, 0] [0, 0, 0] [126, 112, 96] [0, 0, 0] [3, 0, 0] [120, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2222 : CertP 7 [0, 1, 1, 1, 2, 3, 3, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 2, 3, 3, 1, 1, 0, -1, -1, -1, -1] 3 (by decide) (by decide) [119, 98, 0] [0, 0, 0] [126, 112, 96] [0, 0, 0] [3, 0, 0] [120, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 96 98 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2223 : CertP 7 [0, 1, 1, 1, 3, 3, 3, 1, 1, 0, -1, -1, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 3, 3, 3, 1, 1, 0, -1, -1, -3, -3] 3 (by decide) (by decide) [23, 18, 0] [0, 0, 0] [126, 112, 112] [0, 0, 0] [3, 0, 0] [120, 96, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 13 18 31 114 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 104 23 (by decide) (by decide)
  have r8 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2224 : CertP 7 [0, 1, 1, 1, 3, 3, 3, 1, 1, 0, -1, -1, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 3, 3, 3, 1, 1, 0, -1, -1, -2, -3] 3 (by decide) (by decide) [55, 18, 0] [0, 0, 0] [126, 112, 112] [0, 0, 0] [3, 0, 0] [120, 96, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 18 19 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (3 : ℝ) * q1

theorem cert7_2225 : CertP 7 [0, 1, 1, 1, 3, 3, 3, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 3, 3, 3, 1, 1, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [119, 18, 0] [0, 0, 0] [126, 112, 112] [0, 0, 0] [3, 0, 0] [120, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 13 18 31 114 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2226 : CertP 7 [0, 1, 1, 1, 3, 3, 3, 1, 1, 0, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 3, 3, 3, 1, 1, 0, -1, -1, -1, -3] 3 (by decide) (by decide) [55, 50, 0] [0, 0, 0] [126, 112, 112] [0, 0, 0] [3, 0, 0] [120, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 48 50 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * r5 + (1 : ℝ) * r6 + (3 : ℝ) * q1

theorem cert7_2227 : CertP 7 [0, 1, 1, 1, 3, 3, 3, 1, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 3, 3, 3, 1, 1, 0, -1, -1, -1, -2] 3 (by decide) (by decide) [119, 50, 0] [0, 0, 0] [126, 112, 112] [0, 0, 0] [3, 0, 0] [120, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 48 50 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2228 : CertP 7 [0, 1, 1, 1, 3, 3, 3, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 3, 3, 3, 1, 1, 0, -1, -1, -1, -1] 3 (by decide) (by decide) [119, 114, 0] [0, 0, 0] [126, 112, 112] [0, 0, 0] [3, 0, 0] [120, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2229 : CertP 7 [0, 1, 1, 1, 3, 3, 4, 1, 1, 0, -1, -1, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 3, 3, 4, 1, 1, 0, -1, -1, -3, -3] 4 (by decide) (by decide) [87, 18, 0, 0] [0, 0, 0, 0] [126, 112, 112, 64] [0, 0, 0, 0] [3, 0, 0, 0] [120, 96, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 13 18 31 114 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowI1 hpc1 23 64 87 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 104 23 (by decide) (by decide)
  have r9 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (1 : ℝ) * r9 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2230 : CertP 7 [0, 1, 1, 1, 3, 3, 4, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 3, 3, 4, 1, 1, 0, -1, -1, -2, -2] 4 (by decide) (by decide) [119, 82, 0, 0] [0, 0, 0, 0] [126, 112, 112, 64] [0, 0, 0, 0] [3, 0, 0, 0] [120, 96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 94 95 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 12 82 94 115 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2231 : CertP 7 [0, 1, 1, 1, 3, 3, 5, 1, 1, 0, -1, -1, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 1, 3, 3, 5, 1, 1, 0, -1, -1, -3, -3] 5 (by decide) (by decide) [87, 82, 0, 0, 0] [0, 0, 0, 0, 0] [126, 112, 112, 64, 64] [0, 0, 0, 0, 0] [3, 0, 0, 0, 0] [120, 96, 96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 94 95 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 80 87 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 12 82 94 115 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowI1 hpc1 16 64 80 (by decide) (by decide)
  have r7 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r9 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * r8 + (1 : ℝ) * r9 + (3 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2232 : CertP 7 [0, 1, 1, 2, 2, 2, 2, -1, -1, -2, -2, -3, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, -1, -1, -2, -2, -3, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [117, 0, 0] [126, 120, 0] [0, 0, 0] [0, 0, 0] [127, 124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 126 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_2233 : CertP 7 [0, 1, 1, 2, 2, 2, 2, -1, -1, -2, -2, -2, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, -1, -1, -2, -2, -2, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [101, 0, 0] [126, 120, 0] [0, 0, 0] [0, 0, 0] [127, 124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 126 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_2234 : CertP 7 [0, 1, 1, 2, 2, 2, 2, -1, -1, -2, -2, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, -1, -1, -2, -2, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [69, 0, 0] [126, 120, 0] [0, 0, 0] [0, 0, 0] [127, 124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 58 59 69 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 126 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_2235 : CertP 7 [0, 1, 1, 2, 2, 2, 2, -1, -1, -2, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, -1, -1, -2, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [5, 0] [126, 120] [0, 0] [0, 0] [127, 124] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 126 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_2236 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [10, 0] [0, 0] [126, 120] [0, 0] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2237 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [26, 0] [0, 0] [126, 120] [0, 0] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2238 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [58, 0] [0, 0] [126, 120] [0, 0] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 58 59 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 68 59 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2239 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [122, 0] [0, 0] [126, 120] [0, 0] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 120 122 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2240 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [11, 0] [0, 0] [126, 120] [0, 0] [1, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2241 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [27, 0] [0, 0] [126, 120] [0, 0] [1, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 27 31 100 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 100 27 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2242 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [59, 0] [0, 0] [126, 120] [0, 0] [1, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 68 59 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2243 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [123, 0] [0, 0] [126, 120] [0, 0] [1, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2244 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -2, -2, -2] 2 (by decide) (by decide) [15, 10] [0, 0] [126, 120] [0, 0] [3, 0] [112, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2245 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -1, -2, -2] 2 (by decide) (by decide) [31, 10] [0, 0] [126, 120] [0, 0] [3, 0] [112, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2246 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [63, 10] [0, 0] [126, 120] [0, 0] [3, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_2247 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [127, 10] [0, 0] [126, 120] [0, 0] [3, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2248 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, -2, -2] 2 (by decide) (by decide) [31, 26] [0, 0] [126, 120] [0, 0] [3, 0] [96, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2249 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, -1, -2] 2 (by decide) (by decide) [63, 26] [0, 0] [126, 120] [0, 0] [3, 0] [96, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

end FanO
