import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert7_1650 : CertP 7 [-1, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [126, 44] [0, 0] [124, 96] [1, 0] [15, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 44 47 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_1651 : CertP 7 [-1, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [126, 108] [0, 0] [124, 96] [1, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 108 111 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1652 : CertP 7 [-1, 0, 1, 1, 1, 2, 3, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 1, 2, 3, 1, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [110, 68, 0] [0, 0, 0] [124, 96, 64] [1, 0, 0] [7, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 14 15 113 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 68 71 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 64 71 (by decide) (by decide)
  have r4 := rowI1 hpc1 14 96 110 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 113 14 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_1653 : CertP 7 [-1, 0, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1, -1, -3] 3 (by decide) (by decide) [46, 36, 0] [0, 0, 0] [124, 96, 96] [1, 0, 0] [7, 0, 0] [112, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 14 15 113 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 4 32 36 (by decide) (by decide)
  have r4 := rowI1 hpc1 14 32 46 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 113 14 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * r6 + (1 : ℝ) * r7 + (3 : ℝ) * q1

theorem cert7_1654 : CertP 7 [-1, 0, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1, -1, -2] 3 (by decide) (by decide) [110, 36, 0] [0, 0, 0] [124, 96, 96] [1, 0, 0] [7, 0, 0] [112, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 14 15 113 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 4 32 36 (by decide) (by decide)
  have r4 := rowI1 hpc1 14 96 110 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 113 14 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1655 : CertP 7 [-1, 0, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [110, 100, 0] [0, 0, 0] [124, 96, 96] [1, 0, 0] [7, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 14 15 113 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 4 96 100 (by decide) (by decide)
  have r4 := rowI1 hpc1 14 96 110 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 113 14 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_1656 : CertP 7 [-1, 0, 1, 1, 2, 2, 2, 0, -1, -1, -2, -2, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 2, 0, -1, -1, -2, -2, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [107, 0, 0] [124, 112, 0] [1, 0, 0] [0, 0, 0] [126, 120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 126 127 126 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_1657 : CertP 7 [-1, 0, 1, 1, 2, 2, 2, 0, -1, -1, -2, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 2, 0, -1, -1, -2, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [75, 0, 0] [124, 112, 0] [1, 0, 0] [0, 0, 0] [126, 120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 126 127 126 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 52 55 75 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_1658 : CertP 7 [-1, 0, 1, 1, 2, 2, 2, 0, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 2, 0, -1, -1, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [11, 0] [124, 112] [1, 0] [0, 0] [126, 120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 126 127 126 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 112 116 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 116 11 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1659 : CertP 7 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [22, 0] [0, 0] [124, 112] [1, 0] [3, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 124 127 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 9 22 31 105 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 105 22 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1660 : CertP 7 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [54, 0] [0, 0] [124, 112] [1, 0] [3, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 54 55 73 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 124 127 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 73 54 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1661 : CertP 7 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [118, 0] [0, 0] [124, 112] [1, 0] [3, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 6 7 121 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 124 127 (by decide) (by decide)
  have r2 := rowI1 hpc1 6 112 118 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 121 6 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1662 : CertP 7 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -2, -2] 2 (by decide) (by decide) [30, 20] [0, 0] [124, 112] [1, 0] [7, 0] [96, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 30 31 97 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 20 23 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 97 30 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1

theorem cert7_1663 : CertP 7 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -1, -2] 2 (by decide) (by decide) [62, 20] [0, 0] [124, 112] [1, 0] [7, 0] [96, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 62 63 65 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 20 23 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 65 62 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1

theorem cert7_1664 : CertP 7 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [126, 20] [0, 0] [124, 112] [1, 0] [7, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 20 23 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_1665 : CertP 7 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, -2] 2 (by decide) (by decide) [62, 52] [0, 0] [124, 112] [1, 0] [7, 0] [64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 62 63 65 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 52 55 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 65 62 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1

theorem cert7_1666 : CertP 7 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, -1] 2 (by decide) (by decide) [126, 52] [0, 0] [124, 112] [1, 0] [7, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 48 52 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_1667 : CertP 7 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0] 2 (by decide) (by decide) [126, 116] [0, 0] [124, 112] [1, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 112 116 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1668 : CertP 7 [-1, 0, 1, 1, 2, 2, 3, 0, -1, -1, -2, -2, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 3, 0, -1, -1, -2, -2, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [43, 0, 0] [124, 112, 64] [1, 0, 0] [0, 0, 0] [126, 120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 126 127 126 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 20 64 84 107 63 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_1669 : CertP 7 [-1, 0, 1, 1, 2, 2, 3, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 3, 1, 1, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [86, 0, 0] [0, 0, 0] [124, 112, 64] [1, 0, 0] [3, 0, 0] [120, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 124 127 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 9 22 31 105 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 22 64 86 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 105 22 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_1670 : CertP 7 [-1, 0, 1, 1, 2, 2, 3, 1, 1, 1, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 3, 1, 1, 1, 0, 0, -2, -2] 3 (by decide) (by decide) [94, 20, 0] [0, 0, 0] [124, 112, 64] [1, 0, 0] [7, 0, 0] [96, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 30 31 97 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 20 23 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI1 hpc1 30 64 94 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 97 30 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1671 : CertP 7 [-1, 0, 1, 1, 2, 2, 3, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 3, 1, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [126, 84, 0] [0, 0, 0] [124, 112, 64] [1, 0, 0] [7, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 20 23 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 20 64 84 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1672 : CertP 7 [-1, 0, 1, 1, 2, 2, 4, 1, 1, 1, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, 0, 1, 1, 2, 2, 4, 1, 1, 1, 0, 0, -2, -2] 4 (by decide) (by decide) [94, 84, 0, 0] [0, 0, 0, 0] [124, 112, 64, 64] [1, 0, 0, 0] [7, 0, 0, 0] [96, 96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 30 31 97 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 8 20 28 119 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI1 hpc1 20 64 84 (by decide) (by decide)
  have r6 := rowI1 hpc1 30 64 94 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 97 30 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_1673 : CertP 7 [0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [127] [0] [0] [0] [127] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1674 : CertP 7 [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [126] [0] [0] [0] [126] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1675 : CertP 7 [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [124] [0] [0] [0] [124] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1676 : CertP 7 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [120] [0] [0] [0] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1677 : CertP 7 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [112] [0] [0] [0] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1678 : CertP 7 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [96] [0] [0] [0] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1679 : CertP 7 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [64] [0] [0] [0] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1680 : CertP 7 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [1] [0] [0] [0] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1681 : CertP 7 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [3] [0] [0] [0] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1682 : CertP 7 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [7] [0] [0] [0] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1683 : CertP 7 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [15] [0] [0] [0] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1684 : CertP 7 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [31] [0] [0] [0] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1685 : CertP 7 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0] 1 (by decide) (by decide) [63] [0] [0] [0] [63] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1686 : CertP 7 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] 1 (by decide) (by decide) [127] [0] [0] [0] [127] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1687 : CertP 7 [0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, -1, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [63] [64] [0] [0] [127] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1688 : CertP 7 [0, 0, 0, 0, 0, 0, 1, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, 0, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [62] [64] [0] [0] [126] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 64 65 126 63 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1689 : CertP 7 [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [60] [64] [0] [0] [124] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 64 67 124 63 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1690 : CertP 7 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [56] [64] [0] [0] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1691 : CertP 7 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [48] [64] [0] [0] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 15 64 79 112 63 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1692 : CertP 7 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [32] [64] [0] [0] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 31 64 95 96 63 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1693 : CertP 7 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [0] [64] [0] [0] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 63 64 127 64 63 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1694 : CertP 7 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [64] [0] [64] [0] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1695 : CertP 7 [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [65] [0] [64] [0] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 64 65 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1696 : CertP 7 [0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [67] [0] [64] [0] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1697 : CertP 7 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [71] [0] [64] [0] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 64 71 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1698 : CertP 7 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [79] [0] [64] [0] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 15 64 79 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1699 : CertP 7 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [95] [0] [64] [0] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1700 : CertP 7 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0] 1 (by decide) (by decide) [127] [0] [64] [0] [63] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 63 64 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1701 : CertP 7 [0, 0, 0, 0, 0, 1, 1, -1, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, -1, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [95, 0] [96, 0] [0, 0] [0, 0] [127, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1702 : CertP 7 [0, 0, 0, 0, 0, 1, 1, -1, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, -1, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [31] [96] [0] [0] [127] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1703 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 0, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 0, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [94, 0] [96, 0] [0, 0] [0, 0] [126, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 32 33 126 95 94 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1704 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 0, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [30] [96] [0] [0] [126] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 96 97 126 31 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1705 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [92, 0] [96, 0] [0, 0] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 96 99 124 31 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 28 35 63 92 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1706 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [28] [96] [0] [0] [124] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 96 99 124 31 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1707 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [88, 0] [96, 0] [0, 0] [0, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 96 103 120 31 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 24 39 63 88 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1708 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [24] [96] [0] [0] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 7 96 103 120 31 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1709 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [80, 0] [96, 0] [0, 0] [0, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 15 32 47 112 95 80 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1710 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [16] [96] [0] [0] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1711 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [0] [96] [0] [0] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 31 96 127 96 31 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1712 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [32] [0] [96] [0] [0] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1713 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [96] [0] [96] [0] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1714 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [33] [0] [96] [0] [1] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1715 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [97] [0] [96] [0] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 96 97 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1716 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [35] [0] [96] [0] [3] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1717 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [99] [0] [96] [0] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1718 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1] 1 (by decide) (by decide) [39] [0] [96] [0] [7] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1719 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [103] [0] [96] [0] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 96 103 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1720 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1] 1 (by decide) (by decide) [47] [0] [96] [0] [15] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1721 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [111] [0] [96] [0] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1722 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1] 1 (by decide) (by decide) [63] [0] [96] [0] [31] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1723 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [127] [0] [96] [0] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1724 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [127, 32] [0, 0] [96, 0] [0, 0] [63, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert7_1725 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [127, 33] [0, 0] [96, 0] [0, 0] [63, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1726 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [127, 35] [0, 0] [96, 0] [0, 0] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1727 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [127, 39] [0, 0] [96, 0] [0, 0] [63, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1728 : CertP 7 [0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0] 2 (by decide) (by decide) [127, 47] [0, 0] [96, 0] [0, 0] [63, 15] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1729 : CertP 7 [0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [111, 0] [112, 0] [0, 0] [0, 0] [127, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1730 : CertP 7 [0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [79, 0] [112, 0] [0, 0] [0, 0] [127, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1731 : CertP 7 [0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [15] [112] [0] [0] [127] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1732 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [110, 0] [112, 0] [0, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 16 17 126 111 110 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1733 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [78, 0] [112, 0] [0, 0] [0, 0] [126, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 48 49 126 79 78 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1734 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [14] [112] [0] [0] [126] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 112 113 126 15 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1735 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [108, 0] [112, 0] [0, 0] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1736 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [76, 0] [112, 0] [0, 0] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 48 51 124 79 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1737 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [12] [112] [0] [0] [124] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 112 115 124 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1738 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [104, 0] [112, 0] [0, 0] [0, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1739 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [72, 0] [112, 0] [0, 0] [0, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1740 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [8] [112] [0] [0] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1741 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [0] [112] [0] [0] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 15 112 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1742 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [16] [0] [112] [0] [0] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1743 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [48] [0] [112] [0] [0] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1744 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [112] [0] [112] [0] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1745 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [17] [0] [112] [0] [1] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 14 17 31 113 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1746 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [49] [0] [112] [0] [1] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1747 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [113] [0] [112] [0] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1748 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [19] [0] [112] [0] [3] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1749 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [51] [0] [112] [0] [3] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1750 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [115] [0] [112] [0] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1751 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1] 1 (by decide) (by decide) [23] [0] [112] [0] [7] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1752 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1] 1 (by decide) (by decide) [55] [0] [112] [0] [7] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1753 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [119] [0] [112] [0] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1754 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1] 1 (by decide) (by decide) [31] [0] [112] [0] [15] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 15 112 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1755 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1] 1 (by decide) (by decide) [63] [0] [112] [0] [15] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 15 112 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1756 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [127] [0] [112] [0] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 15 112 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1757 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [63, 16] [0, 0] [112, 0] [0, 0] [31, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1758 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 16] [0, 0] [112, 0] [0, 0] [31, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert7_1759 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [127, 48] [0, 0] [112, 0] [0, 0] [63, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert7_1760 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [63, 17] [0, 0] [112, 0] [0, 0] [31, 1] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 14 17 31 113 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1761 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 17] [0, 0] [112, 0] [0, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 14 17 31 113 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1762 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [127, 49] [0, 0] [112, 0] [0, 0] [63, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1763 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [63, 19] [0, 0] [112, 0] [0, 0] [31, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1764 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 19] [0, 0] [112, 0] [0, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1765 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [127, 51] [0, 0] [112, 0] [0, 0] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1766 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1] 2 (by decide) (by decide) [63, 23] [0, 0] [112, 0] [0, 0] [31, 7] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1767 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 23] [0, 0] [112, 0] [0, 0] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1768 : CertP 7 [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [127, 55] [0, 0] [112, 0] [0, 0] [63, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1769 : CertP 7 [0, 0, 0, 0, 1, 1, 2, -1, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 2, -1, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [47, 0] [112, 64] [0, 0] [0, 0] [127, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 16 64 80 111 63 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1770 : CertP 7 [0, 0, 0, 0, 1, 1, 2, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 2, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [46, 0] [112, 64] [0, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 16 17 126 111 110 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 17 64 81 110 63 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1771 : CertP 7 [0, 0, 0, 0, 1, 1, 2, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 2, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [44, 0] [112, 64] [0, 0] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1772 : CertP 7 [0, 0, 0, 0, 1, 1, 2, 0, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 2, 0, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [40, 0] [112, 64] [0, 0] [0, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 23 64 87 104 63 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1773 : CertP 7 [0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [80, 0] [0, 0] [112, 64] [0, 0] [0, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 15 80 95 112 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1774 : CertP 7 [0, 0, 0, 0, 1, 1, 2, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 2, 1, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [81, 0] [0, 0] [112, 64] [0, 0] [1, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 14 81 95 113 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1775 : CertP 7 [0, 0, 0, 0, 1, 1, 2, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 2, 1, 1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [83, 0] [0, 0] [112, 64] [0, 0] [3, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 19 64 83 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1776 : CertP 7 [0, 0, 0, 0, 1, 1, 2, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 2, 1, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [87, 0] [0, 0] [112, 64] [0, 0] [7, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 80 87 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 16 64 80 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1777 : CertP 7 [0, 0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [95, 0] [0, 0] [112, 64] [0, 0] [15, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 15 112 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1778 : CertP 7 [0, 0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 80] [0, 0] [112, 64] [0, 0] [31, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 16 64 80 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1779 : CertP 7 [0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 81] [0, 0] [112, 64] [0, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 14 81 95 113 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1780 : CertP 7 [0, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 83] [0, 0] [112, 64] [0, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 19 64 83 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1781 : CertP 7 [0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 87] [0, 0] [112, 64] [0, 0] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 80 87 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 16 64 80 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1782 : CertP 7 [0, 0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [119, 0] [120, 0] [0, 0] [0, 0] [127, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1783 : CertP 7 [0, 0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [103, 0] [120, 0] [0, 0] [0, 0] [127, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1784 : CertP 7 [0, 0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [71, 0] [120, 0] [0, 0] [0, 0] [127, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 56 63 71 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1785 : CertP 7 [0, 0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [7] [120] [0] [0] [127] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1786 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [118, 0] [120, 0] [0, 0] [0, 0] [126, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 120 121 126 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 6 9 15 118 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1787 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [102, 0] [120, 0] [0, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 24 25 126 103 102 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1788 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [70, 0] [120, 0] [0, 0] [0, 0] [126, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 56 57 126 71 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 56 63 71 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1789 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [6] [120] [0] [0] [126] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 120 121 126 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1790 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [116, 0] [120, 0] [0, 0] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1791 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [100, 0] [120, 0] [0, 0] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 27 31 100 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1792 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [68, 0] [120, 0] [0, 0] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1793 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [4] [120] [0] [0] [124] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1794 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [0] [120] [0] [0] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 120 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1795 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [8] [0] [120] [0] [0] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1796 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [24] [0] [120] [0] [0] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1797 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [56] [0] [120] [0] [0] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 56 63 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1798 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [120] [0] [120] [0] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1799 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [9] [0] [120] [0] [1] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 6 9 15 121 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

end FanO
