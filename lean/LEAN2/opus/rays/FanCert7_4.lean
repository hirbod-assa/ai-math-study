import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert7_600 : CertP 7 [-2, -1, -1, -1, 0, 0, 0, 2, 2, 2, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 0, 2, 2, 2, 1, 1, 1, 1] 2 (by decide) (by decide) [118, 0] [0, 0] [0, 0] [15, 1] [127, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 9 118 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_601 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 45] [64, 0] [15, 1] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 82 83 45 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-2 : ℝ) * q2

theorem cert7_602 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 13] [64, 0] [15, 1] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 114 115 13 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 112 115 124 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_603 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 41] [64, 0] [15, 1] [0, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 86 87 41 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-2 : ℝ) * q2

theorem cert7_604 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 9] [64, 0] [15, 1] [0, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_605 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [125, 40] [64, 0] [15, 1] [3, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 23 64 87 104 63 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-2 : ℝ) * q2

theorem cert7_606 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [61, 8] [64, 0] [15, 1] [3, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 66 67 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_607 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [61, 0] [64, 0] [15, 1] [3, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 66 67 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_608 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [45, 0] [64, 0] [15, 1] [3, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 82 83 45 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 16 67 83 111 60 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_609 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [57, 0] [64, 0] [15, 1] [7, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 70 71 57 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 7 64 71 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 71 56 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_610 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [41, 0] [64, 0] [15, 1] [7, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 86 87 41 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 7 64 71 (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 71 56 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_611 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [82, 0] [0, 0] [64, 0] [15, 1] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 1 94 95 126 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 12 82 94 115 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_612 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [114, 0] [0, 0] [64, 0] [15, 1] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r2 := rowI1 hpc1 63 64 127 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_613 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 2, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [86, 0] [0, 0] [64, 0] [15, 1] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 9 22 31 118 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 22 64 86 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 9 118 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_614 : CertP 7 [-2, -1, -1, -1, 0, 0, 1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 1, 2, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [118, 0] [0, 0] [64, 0] [15, 1] [63, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 63 64 127 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 9 118 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_615 : CertP 7 [-2, -1, -1, -1, 0, 0, 2, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 2, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 45] [64, 64] [15, 1] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 82 83 45 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_616 : CertP 7 [-2, -1, -1, -1, 0, 0, 2, 0, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 2, 0, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 41] [64, 64] [15, 1] [0, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 86 87 41 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 80 87 120 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 16 64 80 111 63 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_617 : CertP 7 [-2, -1, -1, -1, 0, 0, 2, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 0, 2, 1, 1, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [61, 40] [64, 64] [15, 1] [3, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 66 67 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 23 64 87 104 63 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-1 : ℝ) * q0 + (-2 : ℝ) * q2

theorem cert7_618 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [95, 77, 0] [96, 0, 0] [15, 1, 0] [0, 0, 0] [124, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 50 51 77 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 48 51 124 79 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_619 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [95, 13] [96, 0] [15, 1] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 114 115 13 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 112 115 124 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_620 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 13] [96, 0] [15, 1] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 114 115 13 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 112 115 124 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_621 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [95, 73, 0] [96, 0, 0] [15, 1, 0] [0, 0, 0] [120, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 54 55 73 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_622 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [95, 9] [96, 0] [15, 1] [0, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_623 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 9] [96, 0] [15, 1] [0, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_624 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [93, 72, 0] [96, 0, 0] [15, 1, 0] [3, 0, 0] [120, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 34 35 93 92 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 28 35 63 92 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_625 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [93, 8] [96, 0] [15, 1] [3, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 34 35 93 92 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 28 35 63 92 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_626 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [29, 8] [96, 0] [15, 1] [3, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 98 99 29 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_627 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [93, 0] [96, 0] [15, 1] [3, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 34 35 93 92 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 28 35 63 92 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_628 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [29, 0] [96, 0] [15, 1] [3, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 98 99 29 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_629 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [89, 0] [96, 0] [15, 1] [7, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 38 39 89 88 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 7 96 103 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 24 39 63 88 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 103 24 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_630 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [25, 0] [96, 0] [15, 1] [7, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 102 103 25 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 7 96 103 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 103 24 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_631 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [50, 0] [0, 0] [96, 0] [15, 1] [31, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 2 48 50 (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 79 48 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_632 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [114, 0] [0, 0] [96, 0] [15, 1] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r2 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_633 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [114, 32] [0, 0] [96, 0] [15, 1] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_634 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 0, -1] 2 (by decide) (by decide) [54, 0] [0, 0] [96, 0] [15, 1] [31, 7] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 54 55 73 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 73 54 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_635 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [118, 0] [0, 0] [96, 0] [15, 1] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 9 118 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_636 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [118, 32] [0, 0] [96, 0] [15, 1] [63, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 9 118 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_637 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 1, 0] 3 (by decide) (by decide) [115, 34, 0] [0, 0, 0] [96, 0, 0] [15, 1, 0] [63, 3, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_638 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 3, 3, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 3, 3, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [119, 34, 0] [0, 0, 0] [96, 0, 0] [15, 1, 0] [63, 7, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_639 : CertP 7 [-2, -1, -1, -1, 0, 1, 1, 3, 3, 3, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, -1, 0, 1, 1, 3, 3, 3, 1, 1, 1, 0] 3 (by decide) (by decide) [119, 38, 0] [0, 0, 0] [96, 0, 0] [15, 1, 0] [63, 7, 7] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 96 102 (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 25 38 63 102 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_640 : CertP 7 [-2, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 117] [0, 0] [7, 1] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_641 : CertP 7 [-2, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 101] [0, 0] [7, 1] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_642 : CertP 7 [-2, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [127, 69] [0, 0] [7, 1] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 58 59 69 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_643 : CertP 7 [-2, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [127, 5] [0, 0] [7, 1] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_644 : CertP 7 [-2, -1, -1, 0, 0, 0, 0, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [125, 0] [0, 0] [7, 1] [3, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_645 : CertP 7 [-2, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [117, 0] [0, 0] [7, 1] [3, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_646 : CertP 7 [-2, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [101, 0] [0, 0] [7, 1] [3, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_647 : CertP 7 [-2, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1] 2 (by decide) (by decide) [0, 0] [69, 0] [0, 0] [7, 1] [3, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 58 59 69 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_648 : CertP 7 [-2, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] 2 (by decide) (by decide) [0, 0] [5, 0] [0, 0] [7, 1] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_649 : CertP 7 [-2, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [10, 0] [0, 0] [0, 0] [7, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 5 10 15 122 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_650 : CertP 7 [-2, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [26, 0] [0, 0] [0, 0] [7, 1] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 5 26 31 122 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_651 : CertP 7 [-2, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [58, 0] [0, 0] [0, 0] [7, 1] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 5 58 63 122 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_652 : CertP 7 [-2, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 1, 1, 1] 2 (by decide) (by decide) [122, 0] [0, 0] [0, 0] [7, 1] [127, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_653 : CertP 7 [-2, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 53] [64, 0] [7, 1] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 74 75 53 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 11 64 75 116 63 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-2 : ℝ) * q2

theorem cert7_654 : CertP 7 [-2, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 37] [64, 0] [7, 1] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 26 64 90 101 63 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-2 : ℝ) * q2

theorem cert7_655 : CertP 7 [-2, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 5] [64, 0] [7, 1] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_656 : CertP 7 [-2, -1, -1, 0, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [61, 0] [64, 0] [7, 1] [3, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 66 67 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_657 : CertP 7 [-2, -1, -1, 0, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [53, 0] [64, 0] [7, 1] [3, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 74 75 53 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 8 67 75 119 60 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_658 : CertP 7 [-2, -1, -1, 0, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [0, 0] [37, 0] [64, 0] [7, 1] [3, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 90 91 37 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 24 67 91 103 60 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_659 : CertP 7 [-2, -1, -1, 0, 0, 0, 1, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 1, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [74, 0] [0, 0] [64, 0] [7, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 5 10 15 122 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 10 64 74 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_660 : CertP 7 [-2, -1, -1, 0, 0, 0, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [90, 0] [0, 0] [64, 0] [7, 1] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 5 26 31 122 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 26 64 90 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_661 : CertP 7 [-2, -1, -1, 0, 0, 0, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [122, 0] [0, 0] [64, 0] [7, 1] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 63 64 127 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_662 : CertP 7 [-2, -1, -1, 0, 0, 0, 2, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 2, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 53] [64, 64] [7, 1] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 10 64 74 117 63 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_663 : CertP 7 [-2, -1, -1, 0, 0, 0, 2, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 0, 2, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 37] [64, 64] [7, 1] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 26 64 90 101 63 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_664 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [127, 85, 0] [96, 0, 0] [7, 1, 0] [0, 0, 0] [124, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 58 59 69 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 16 42 58 85 69 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_665 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 21] [96, 0] [7, 1] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 106 107 21 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 11 96 107 116 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-2 : ℝ) * q2

theorem cert7_666 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [95, 69, 0] [96, 0, 0] [7, 1, 0] [0, 0, 0] [124, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 58 63 69 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_667 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [95, 5] [96, 0] [7, 1] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_668 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 5] [96, 0] [7, 1] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_669 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [93, 0] [96, 0] [7, 1] [3, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 34 35 93 92 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 28 35 63 92 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_670 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [29, 0] [96, 0] [7, 1] [3, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 98 99 29 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_671 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [85, 0] [96, 0] [7, 1] [3, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 42 43 85 84 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 8 35 43 119 92 84 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 28 35 63 92 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-2 : ℝ) * q2

theorem cert7_672 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [21, 0] [96, 0] [7, 1] [3, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 98 99 29 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 8 98 106 119 29 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_673 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [42, 0] [0, 0] [96, 0] [7, 1] [15, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 2 40 42 (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 56 63 71 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 16 40 56 111 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 71 56 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1

theorem cert7_674 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [106, 0] [0, 0] [96, 0] [7, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 5 106 111 122 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_675 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [58, 0] [0, 0] [96, 0] [7, 1] [31, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 58 59 69 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 69 58 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_676 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [122, 0] [0, 0] [96, 0] [7, 1] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_677 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [122, 32] [0, 0] [96, 0] [7, 1] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_678 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0] 2 (by decide) (by decide) [126, 40] [0, 0] [96, 0] [7, 1] [63, 15] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 40 47 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_679 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 3, 3, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 3, 3, 1, 1, 1, 1, 0] 3 (by decide) (by decide) [123, 34, 0] [0, 0, 0] [96, 0, 0] [7, 1, 0] [63, 3, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_680 : CertP 7 [-2, -1, -1, 0, 0, 1, 1, 3, 3, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 1, 3, 3, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [127, 42, 0] [0, 0, 0] [96, 0, 0] [7, 1, 0] [63, 15, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 5 42 47 122 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_681 : CertP 7 [-2, -1, -1, 0, 0, 1, 2, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 1, 2, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 21] [96, 64] [7, 1] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 106 107 21 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 11 96 107 116 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-2 : ℝ) * q2

theorem cert7_682 : CertP 7 [-2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -2, -2, -4] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -2, -2, -4] 4 (by decide) (by decide) [0, 0, 0, 0] [95, 85, 0, 0] [96, 96, 0, 0] [7, 1, 0, 0] [0, 0, 0, 0] [124, 112, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 58 59 69 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 16 42 58 85 69 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * r7 + (-4 : ℝ) * q2

theorem cert7_683 : CertP 7 [-2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [95, 21, 0] [96, 96, 0] [7, 1, 0] [0, 0, 0] [124, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 106 107 21 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 11 96 107 116 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_684 : CertP 7 [-2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [31, 21] [96, 96] [7, 1] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 10 96 106 117 31 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_685 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [111, 101, 0] [112, 0, 0] [7, 1, 0] [0, 0, 0] [124, 96, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_686 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [111, 69, 0] [112, 0, 0] [7, 1, 0] [0, 0, 0] [124, 96, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 58 59 69 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_687 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [111, 5] [112, 0] [7, 1] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_688 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [79, 69, 0] [112, 0, 0] [7, 1, 0] [0, 0, 0] [124, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 58 59 69 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_689 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [79, 5] [112, 0] [7, 1] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_690 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [15, 5] [112, 0] [7, 1] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_691 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [109, 0] [112, 0] [7, 1] [3, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 114 115 13 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 13 18 31 109 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 115 12 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_692 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [77, 0] [112, 0] [7, 1] [3, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 50 51 77 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 12 51 63 76 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 115 12 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_693 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [13, 0] [112, 0] [7, 1] [3, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 114 115 13 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 115 12 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_694 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [26, 0] [0, 0] [112, 0] [7, 1] [15, 3] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 15 112 127 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 101 26 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_695 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 2, 2, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 2, 2, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [58, 0] [0, 0] [112, 0] [7, 1] [15, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 5 58 63 69 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 15 112 127 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 69 58 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_696 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [122, 0] [0, 0] [112, 0] [7, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 112 127 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_697 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [58, 16] [0, 0] [112, 0] [7, 1] [31, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 58 59 69 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 69 58 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_698 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [122, 16] [0, 0] [112, 0] [7, 1] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_699 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [122, 48] [0, 0] [112, 0] [7, 1] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_700 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 3, 3, 1, 1, 1, 0, -1] 3 (by decide) (by decide) [59, 18, 0] [0, 0, 0] [112, 0, 0] [7, 1, 0] [31, 3, 3] [64, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 18 19 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI1 hpc1 3 56 59 (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 7 56 63 71 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 71 56 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_701 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 3, 3, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 3, 3, 1, 1, 1, 0, 0] 3 (by decide) (by decide) [123, 18, 0] [0, 0, 0] [112, 0, 0] [7, 1, 0] [31, 3, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 18 19 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_702 : CertP 7 [-2, -1, -1, 0, 1, 1, 1, 3, 3, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 1, 3, 3, 1, 1, 1, 1, 0] 3 (by decide) (by decide) [123, 50, 0] [0, 0, 0] [112, 0, 0] [7, 1, 0] [63, 3, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 48 50 (by decide) (by decide)
  have r3 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_703 : CertP 7 [-2, -1, -1, 0, 1, 1, 2, 0, 0, -1, -1, -1, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 2, 0, 0, -1, -1, -1, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [111, 37, 0] [112, 64, 0] [7, 1, 0] [0, 0, 0] [124, 96, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 26 64 90 101 63 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_704 : CertP 7 [-2, -1, -1, 0, 1, 1, 2, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 2, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [47, 5] [112, 64] [7, 1] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 16 64 80 111 63 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-2 : ℝ) * q2

theorem cert7_705 : CertP 7 [-2, -1, -1, 0, 1, 1, 2, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 2, 1, 1, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [45, 0] [112, 64] [7, 1] [3, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 82 83 45 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 12 19 31 108 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 115 12 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-1 : ℝ) * q0 + (-2 : ℝ) * q2

theorem cert7_706 : CertP 7 [-2, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [90, 0] [0, 0] [112, 64] [7, 1] [15, 3] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 0 15 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 26 64 90 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 103 24 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1

theorem cert7_707 : CertP 7 [-2, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [122, 80] [0, 0] [112, 64] [7, 1] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 15 80 95 112 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_708 : CertP 7 [-2, -1, -1, 0, 1, 1, 2, 3, 3, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 2, 3, 3, 1, 1, 1, 0, 0] 3 (by decide) (by decide) [123, 82, 0] [0, 0, 0] [112, 64, 0] [7, 1, 0] [31, 3, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 1 94 95 126 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 12 82 94 115 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_709 : CertP 7 [-2, -1, -1, 0, 1, 1, 3, 0, 0, -1, -1, -1, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, -1, 0, 1, 1, 3, 0, 0, -1, -1, -1, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [47, 37, 0] [112, 64, 64] [7, 1, 0] [0, 0, 0] [124, 96, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 16 64 80 111 63 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 26 64 90 101 63 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_710 : CertP 7 [-2, -1, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [126, 36] [0, 0] [96, 0] [3, 1] [63, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 32 36 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_711 : CertP 7 [-2, -1, 0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, 0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0] 2 (by decide) (by decide) [126, 44] [0, 0] [96, 0] [3, 1] [63, 15] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 44 47 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_712 : CertP 7 [-2, -1, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1] 2 (by decide) (by decide) [62, 20] [0, 0] [112, 0] [3, 1] [31, 7] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 62 63 65 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 20 23 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 65 62 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1

theorem cert7_713 : CertP 7 [-2, -1, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [126, 20] [0, 0] [112, 0] [3, 1] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 20 23 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_714 : CertP 7 [-2, -1, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [126, 52] [0, 0] [112, 0] [3, 1] [63, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 52 55 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_715 : CertP 7 [-2, -1, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, -1, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [126, 84] [0, 0] [112, 64] [3, 1] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 3 20 23 124 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 20 64 84 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_716 : CertP 7 [-2, 0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [126, 34] [0, 0] [96, 0] [1, 1] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 32 34 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_717 : CertP 7 [-2, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [126, 38] [0, 0] [96, 0] [1, 1] [63, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 6 7 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 6 96 102 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 25 38 63 102 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_718 : CertP 7 [-2, 0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0] 2 (by decide) (by decide) [126, 46] [0, 0] [96, 0] [1, 1] [63, 15] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 46 47 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_719 : CertP 7 [-2, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [62, 18] [0, 0] [112, 0] [1, 1] [31, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 62 63 65 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 2 112 114 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 13 18 31 114 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 65 62 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1

theorem cert7_720 : CertP 7 [-2, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [126, 18] [0, 0] [112, 0] [1, 1] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 18 19 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_721 : CertP 7 [-2, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [126, 50] [0, 0] [112, 0] [1, 1] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 48 50 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_722 : CertP 7 [-2, 0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1] 2 (by decide) (by decide) [62, 22] [0, 0] [112, 0] [1, 1] [31, 7] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 62 63 65 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 1 22 23 126 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 65 62 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1

theorem cert7_723 : CertP 7 [-2, 0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [126, 22] [0, 0] [112, 0] [1, 1] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 22 23 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 8 23 31 119 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_724 : CertP 7 [-2, 0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [126, 54] [0, 0] [112, 0] [1, 1] [63, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 54 55 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_725 : CertP 7 [-2, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [126, 82] [0, 0] [112, 64] [1, 1] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 1 94 95 126 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 12 82 94 115 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_726 : CertP 7 [-2, 0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [126, 86] [0, 0] [112, 64] [1, 1] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 1 86 87 126 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 7 80 87 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 15 16 31 112 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 16 64 80 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_727 : CertP 7 [-2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [30, 10] [0, 0] [120, 0] [1, 1] [15, 3] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 30 31 97 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 97 30 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1

theorem cert7_728 : CertP 7 [-2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [62, 10] [0, 0] [120, 0] [1, 1] [15, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 62 63 65 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 65 62 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1

theorem cert7_729 : CertP 7 [-2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [126, 10] [0, 0] [120, 0] [1, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_730 : CertP 7 [-2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [62, 26] [0, 0] [120, 0] [1, 1] [31, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 62 63 65 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 65 62 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1

theorem cert7_731 : CertP 7 [-2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [126, 26] [0, 0] [120, 0] [1, 1] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_732 : CertP 7 [-2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [126, 58] [0, 0] [120, 0] [1, 1] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 120 122 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 5 58 63 122 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_733 : CertP 7 [-2, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [94, 10] [0, 0] [120, 64] [1, 1] [15, 3] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 30 31 97 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 30 64 94 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 97 30 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1

theorem cert7_734 : CertP 7 [-2, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [126, 74] [0, 0] [120, 64] [1, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 10 64 74 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_735 : CertP 7 [-2, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [126, 90] [0, 0] [120, 64] [1, 1] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 26 64 90 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_736 : CertP 7 [-2, 0, 0, 1, 1, 1, 3, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 1, 3, 2, 2, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [94, 74, 0] [0, 0, 0] [120, 64, 64] [1, 1, 0] [15, 3, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 30 31 97 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 64 74 (by decide) (by decide)
  have r5 := rowI1 hpc1 30 64 94 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 97 30 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_737 : CertP 7 [-2, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -2] 2 (by decide) (by decide) [62, 42] [0, 0] [120, 96] [1, 1] [15, 3] [64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 62 63 65 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 11 96 107 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 20 42 62 107 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 65 62 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_738 : CertP 7 [-2, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [126, 42] [0, 0] [120, 96] [1, 1] [15, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 62 63 65 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 11 96 107 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 20 42 62 107 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 65 62 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1

theorem cert7_739 : CertP 7 [-2, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [126, 106] [0, 0] [120, 96] [1, 1] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 2 104 106 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 7 104 111 120 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_740 : CertP 7 [-2, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [126, 126, 40] [0, 0, 0] [120, 96, 0] [1, 1, 0] [63, 15, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 40 47 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_741 : CertP 7 [-2, 0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [126, 126, 36] [0, 0, 0] [124, 96, 0] [1, 1, 0] [63, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 32 36 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_742 : CertP 7 [-2, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [126, 126, 44] [0, 0, 0] [124, 96, 0] [1, 1, 0] [63, 15, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 44 47 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_743 : CertP 7 [-2, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, -2] 3 (by decide) (by decide) [62, 62, 20] [0, 0, 0] [124, 112, 0] [1, 1, 0] [31, 7, 0] [64, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 62 63 65 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 8 20 28 119 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 65 62 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (2 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_744 : CertP 7 [-2, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0] 3 (by decide) (by decide) [126, 126, 20] [0, 0, 0] [124, 112, 0] [1, 1, 0] [31, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 8 20 28 119 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_745 : CertP 7 [-2, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [126, 126, 52] [0, 0, 0] [124, 112, 0] [1, 1, 0] [63, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 52 55 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_746 : CertP 7 [-2, 0, 1, 1, 2, 2, 3, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-2, 0, 1, 1, 2, 2, 3, 2, 2, 2, 1, 1, 0, 0] 3 (by decide) (by decide) [126, 126, 84] [0, 0, 0] [124, 112, 64] [1, 1, 0] [31, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 8 20 28 119 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 20 64 84 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_747 : CertP 7 [-1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [127] [0] [127] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_748 : CertP 7 [-1, -1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [126] [0] [127] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_749 : CertP 7 [-1, -1, -1, -1, -1, -1, -1, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, -1, -1, -1, 1, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [124] [0] [127] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

end FanO
