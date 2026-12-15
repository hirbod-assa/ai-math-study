import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert7_900 : CertP 7 [-1, -1, -1, -1, 0, 0, 0, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, 2, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [55, 0] [0, 0] [0, 0] [15, 0] [63, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_901 : CertP 7 [-1, -1, -1, -1, 0, 0, 0, 2, 2, 2, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 0, 2, 2, 2, 1, 1, 1, 1] 2 (by decide) (by decide) [119, 0] [0, 0] [0, 0] [15, 0] [127, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_902 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 46] [64, 0] [15, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 16 17 126 111 110 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 17 64 81 110 63 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_903 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, -1, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 14] [64, 0] [15, 0] [0, 0] [126, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 112 113 126 15 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_904 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 44] [64, 0] [15, 0] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_905 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 12] [64, 0] [15, 0] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 112 115 124 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_906 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 40] [64, 0] [15, 0] [0, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_907 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 8] [64, 0] [15, 0] [0, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_908 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [63] [64] [15] [0] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_909 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [47] [64] [15] [0] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 16 64 80 111 63 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert7_910 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [126, 44] [64, 0] [15, 0] [1, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_911 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [62, 12] [64, 0] [15, 0] [1, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 64 65 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 112 115 124 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 65 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_912 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [126, 40] [64, 0] [15, 0] [1, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_913 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [62, 8] [64, 0] [15, 0] [1, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 64 65 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 65 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_914 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [62] [64] [15] [1] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 64 65 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 65 62 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_915 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [46] [64] [15] [1] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 64 65 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 16 65 81 111 62 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 65 62 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_916 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [124, 40] [64, 0] [15, 0] [3, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_917 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [60, 8] [64, 0] [15, 0] [3, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_918 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [60] [64] [15] [3] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_919 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [44] [64] [15] [3] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 16 67 83 111 60 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_920 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [56] [64] [15] [7] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 64 71 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 71 56 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_921 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [40] [64] [15] [7] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 64 71 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 71 56 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_922 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [80] [0] [64] [15] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 15 80 95 112 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_923 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0] 1 (by decide) (by decide) [112] [0] [64] [15] [63] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 63 64 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_924 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 2, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 2, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [81, 0] [0, 0] [64, 0] [15, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 14 81 95 113 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_925 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 2, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 2, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [113, 0] [0, 0] [64, 0] [15, 0] [63, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have r1 := rowI1 hpc1 63 64 127 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_926 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [83, 0] [0, 0] [64, 0] [15, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 12 83 95 115 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_927 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [115, 0] [0, 0] [64, 0] [15, 0] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r1 := rowI1 hpc1 63 64 127 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_928 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 2, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [87, 0] [0, 0] [64, 0] [15, 0] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 80 87 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 15 80 95 112 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_929 : CertP 7 [-1, -1, -1, -1, 0, 0, 1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 1, 2, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [119, 0] [0, 0] [64, 0] [15, 0] [63, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r1 := rowI1 hpc1 63 64 127 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_930 : CertP 7 [-1, -1, -1, -1, 0, 0, 2, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 2, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 46] [64, 64] [15, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 16 17 126 111 110 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 17 64 81 110 63 46 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (2 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_931 : CertP 7 [-1, -1, -1, -1, 0, 0, 2, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 2, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 44] [64, 64] [15, 0] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (2 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_932 : CertP 7 [-1, -1, -1, -1, 0, 0, 2, 0, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 2, 0, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 40] [64, 64] [15, 0] [0, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 23 64 87 104 63 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (2 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_933 : CertP 7 [-1, -1, -1, -1, 0, 0, 2, 1, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 2, 1, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [62, 44] [64, 64] [15, 0] [1, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 64 65 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 65 62 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-1 : ℝ) * q0 + (-2 : ℝ) * q2

theorem cert7_934 : CertP 7 [-1, -1, -1, -1, 0, 0, 2, 1, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 2, 1, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [62, 40] [64, 64] [15, 0] [1, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 64 65 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 23 64 87 104 63 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 65 62 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-1 : ℝ) * q0 + (-2 : ℝ) * q2

theorem cert7_935 : CertP 7 [-1, -1, -1, -1, 0, 0, 2, 1, 1, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 0, 2, 1, 1, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [60, 40] [64, 64] [15, 0] [3, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-1 : ℝ) * q0 + (-2 : ℝ) * q2

theorem cert7_936 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [95, 78, 0] [96, 0, 0] [15, 0, 0] [0, 0, 0] [126, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 48 49 126 79 78 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_937 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [95, 14] [96, 0] [15, 0] [0, 0] [126, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 112 113 126 15 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_938 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 14] [96, 0] [15, 0] [0, 0] [126, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 112 113 126 15 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_939 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [95, 76, 0] [96, 0, 0] [15, 0, 0] [0, 0, 0] [124, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 48 51 124 79 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_940 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [95, 12] [96, 0] [15, 0] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 112 115 124 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_941 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 12] [96, 0] [15, 0] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 112 115 124 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_942 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [95, 72, 0] [96, 0, 0] [15, 0, 0] [0, 0, 0] [120, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_943 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [95, 8] [96, 0] [15, 0] [0, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_944 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [31, 8] [96, 0] [15, 0] [0, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_945 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [95, 0] [96, 0] [15, 0] [0, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_946 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 0, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [31] [96] [15] [0] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_947 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [94, 76, 0] [96, 0, 0] [15, 0, 0] [1, 0, 0] [124, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 96 97 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 48 51 124 79 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 30 33 63 94 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 97 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_948 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [94, 12] [96, 0] [15, 0] [1, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 96 97 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 112 115 124 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 30 33 63 94 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 97 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_949 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [30, 12] [96, 0] [15, 0] [1, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 96 97 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 112 115 124 15 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 97 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_950 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [94, 72, 0] [96, 0, 0] [15, 0, 0] [1, 0, 0] [120, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 96 97 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 30 33 63 94 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 97 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_951 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [94, 8] [96, 0] [15, 0] [1, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 96 97 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 30 33 63 94 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 97 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_952 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [30, 8] [96, 0] [15, 0] [1, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 96 97 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 97 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_953 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [94, 0] [96, 0] [15, 0] [1, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 96 97 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 30 33 63 94 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 97 30 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_954 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [30] [96] [15] [1] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 96 97 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 97 30 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_955 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -3] 3 (by decide) (by decide) [0, 0, 0] [92, 72, 0] [96, 0, 0] [15, 0, 0] [3, 0, 0] [120, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 28 35 63 92 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_956 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [92, 8] [96, 0] [15, 0] [3, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 28 35 63 92 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_957 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [28, 8] [96, 0] [15, 0] [3, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_958 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [92, 0] [96, 0] [15, 0] [3, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 28 35 63 92 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_959 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [28] [96] [15] [3] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 99 28 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_960 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [88, 0] [96, 0] [15, 0] [7, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 96 103 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 24 39 63 88 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 103 24 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_961 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [24] [96] [15] [7] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 96 103 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 15 112 127 112 15 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 103 24 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_962 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1] 1 (by decide) (by decide) [48] [0] [96] [15] [31] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 79 48 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_963 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [112] [0] [96] [15] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_964 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [112, 32] [0, 0] [96, 0] [15, 0] [63, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_965 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 2, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 2, 1, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [49, 0] [0, 0] [96, 0] [15, 0] [31, 1] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 79 48 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_966 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 2, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 2, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [113, 0] [0, 0] [96, 0] [15, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have r1 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_967 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 2, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 2, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [113, 32] [0, 0] [96, 0] [15, 0] [63, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_968 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [51, 0] [0, 0] [96, 0] [15, 0] [31, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 48 51 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 79 48 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_969 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [115, 0] [0, 0] [96, 0] [15, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r1 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_970 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [115, 32] [0, 0] [96, 0] [15, 0] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_971 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 0, -1] 2 (by decide) (by decide) [55, 0] [0, 0] [96, 0] [15, 0] [31, 7] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 79 48 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_972 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 0, 0] 2 (by decide) (by decide) [119, 0] [0, 0] [96, 0] [15, 0] [31, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r1 := rowI1 hpc1 31 96 127 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_973 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0] 2 (by decide) (by decide) [119, 32] [0, 0] [96, 0] [15, 0] [63, 7] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_974 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 3, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 3, 1, 1, 1, 1, 1, 0] 3 (by decide) (by decide) [113, 33, 0] [0, 0, 0] [96, 0, 0] [15, 0, 0] [63, 1, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have r2 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_975 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 3, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 3, 2, 1, 1, 1, 1, 0] 3 (by decide) (by decide) [115, 33, 0] [0, 0, 0] [96, 0, 0] [15, 0, 0] [63, 3, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r2 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_976 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 3, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 3, 2, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [119, 33, 0] [0, 0, 0] [96, 0, 0] [15, 0, 0] [63, 7, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r2 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_977 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 3, 3, 1, 1, 1, 1, 0] 3 (by decide) (by decide) [115, 35, 0] [0, 0, 0] [96, 0, 0] [15, 0, 0] [63, 3, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_978 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 3, 3, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 3, 3, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [119, 35, 0] [0, 0, 0] [96, 0, 0] [15, 0, 0] [63, 7, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r2 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_979 : CertP 7 [-1, -1, -1, -1, 0, 1, 1, 3, 3, 3, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, -1, 0, 1, 1, 3, 3, 3, 1, 1, 1, 0] 3 (by decide) (by decide) [119, 39, 0] [0, 0, 0] [96, 0, 0] [15, 0, 0] [63, 7, 7] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r2 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_980 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 118] [0, 0] [7, 0] [0, 0] [126, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 120 121 126 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 6 9 15 118 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_981 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 102] [0, 0] [7, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 24 25 126 103 102 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_982 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [127, 70] [0, 0] [7, 0] [0, 0] [126, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 56 57 126 71 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 56 63 71 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_983 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [127, 6] [0, 0] [7, 0] [0, 0] [126, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 120 121 126 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_984 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 116] [0, 0] [7, 0] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_985 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 100] [0, 0] [7, 0] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 27 31 100 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_986 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [127, 68] [0, 0] [7, 0] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_987 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [127, 4] [0, 0] [7, 0] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_988 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [127] [0] [7] [0] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_989 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [119] [0] [7] [0] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_990 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [103] [0] [7] [0] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_991 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [71] [0] [7] [0] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 56 63 71 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_992 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [7] [0] [7] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_993 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [126, 116] [0, 0] [7, 0] [1, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_994 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [126, 100] [0, 0] [7, 0] [1, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 27 31 100 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_995 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [126, 68] [0, 0] [7, 0] [1, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_996 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [126, 4] [0, 0] [7, 0] [1, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_997 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [126] [0] [7] [1] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_998 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [118] [0] [7] [1] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 120 121 126 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 6 9 15 118 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert7_999 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [102] [0] [7] [1] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 24 25 126 103 102 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert7_1000 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [70] [0] [7] [1] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 56 57 126 71 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 56 63 71 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert7_1001 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [6] [0] [7] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 120 121 126 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1002 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [124] [0] [7] [3] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1003 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [116] [0] [7] [3] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert7_1004 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [100] [0] [7] [3] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 4 27 31 100 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert7_1005 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [0] [68] [0] [7] [3] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert7_1006 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [4] [0] [7] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1007 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [0] [0] [0] [7] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1008 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [8] [0] [0] [7] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1009 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [24] [0] [0] [7] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1010 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0] 1 (by decide) (by decide) [56] [0] [0] [7] [63] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 56 63 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1011 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] 1 (by decide) (by decide) [120] [0] [0] [7] [127] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1012 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [9, 0] [0, 0] [0, 0] [7, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 6 9 15 121 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1013 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [25, 0] [0, 0] [0, 0] [7, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 6 25 31 121 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1014 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [57, 0] [0, 0] [0, 0] [7, 0] [63, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 6 57 63 121 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1015 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 1] 2 (by decide) (by decide) [121, 0] [0, 0] [0, 0] [7, 0] [127, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1016 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [11, 0] [0, 0] [0, 0] [7, 0] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1017 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [27, 0] [0, 0] [0, 0] [7, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 27 31 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1018 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [59, 0] [0, 0] [0, 0] [7, 0] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 59 63 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1019 : CertP 7 [-1, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 0, 2, 2, 1, 1, 1, 1, 1] 2 (by decide) (by decide) [123, 0] [0, 0] [0, 0] [7, 0] [127, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1020 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 54] [64, 0] [7, 0] [0, 0] [126, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 120 121 126 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 6 9 15 118 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 9 64 73 118 63 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1021 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 38] [64, 0] [7, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 88 89 126 39 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1022 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, -1, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 6] [64, 0] [7, 0] [0, 0] [126, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 120 121 126 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1023 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 52] [64, 0] [7, 0] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 11 64 75 116 63 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1024 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [127, 36] [64, 0] [7, 0] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 88 91 124 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1025 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [63, 4] [64, 0] [7, 0] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1026 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [63] [64] [7] [0] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1027 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [55] [64] [7] [0] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 7 72 79 55 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 15 64 79 112 63 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert7_1028 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [39] [64] [7] [0] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q2

theorem cert7_1029 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 1, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [126, 52] [64, 0] [7, 0] [1, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 11 64 75 116 63 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1030 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 1, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [126, 36] [64, 0] [7, 0] [1, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 88 91 124 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1031 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 1, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [0, 0] [62, 4] [64, 0] [7, 0] [1, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 64 65 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 65 62 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1032 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [62] [64] [7] [1] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 64 65 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 65 62 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_1033 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [54] [64] [7] [1] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 64 65 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 8 65 73 119 62 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 65 62 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_1034 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [38] [64] [7] [1] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 64 65 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 24 65 89 103 62 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 65 62 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_1035 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [60] [64] [7] [3] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 120 127 120 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_1036 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [0] [52] [64] [7] [3] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 8 67 75 119 60 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_1037 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [0] [36] [64] [7] [3] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 24 67 91 103 60 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-1 : ℝ) * q0 + (-1 : ℝ) * q2

theorem cert7_1038 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0] 1 (by decide) (by decide) [72] [0] [64] [7] [15] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 8 64 72 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1039 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0] 1 (by decide) (by decide) [88] [0] [64] [7] [31] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 7 88 95 120 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1040 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0] 1 (by decide) (by decide) [120] [0] [64] [7] [63] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 63 64 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1041 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 2, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 2, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [73, 0] [0, 0] [64, 0] [7, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 72 73 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 8 64 72 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1042 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 2, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 2, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [89, 0] [0, 0] [64, 0] [7, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 6 89 95 121 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1043 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 2, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 2, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [121, 0] [0, 0] [64, 0] [7, 0] [63, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r1 := rowI1 hpc1 63 64 127 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1044 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [75, 0] [0, 0] [64, 0] [7, 0] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 11 64 75 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1045 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [91, 0] [0, 0] [64, 0] [7, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 24 67 91 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1046 : CertP 7 [-1, -1, -1, 0, 0, 0, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [123, 0] [0, 0] [64, 0] [7, 0] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI1 hpc1 63 64 127 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1047 : CertP 7 [-1, -1, -1, 0, 0, 0, 2, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 2, 0, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 54] [64, 64] [7, 0] [0, 0] [126, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 120 121 126 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 6 9 15 118 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 9 64 73 118 63 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (2 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1048 : CertP 7 [-1, -1, -1, 0, 0, 0, 2, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 2, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 38] [64, 64] [7, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 88 89 126 39 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (2 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1049 : CertP 7 [-1, -1, -1, 0, 0, 0, 2, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-1, -1, -1, 0, 0, 0, 2, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [63, 52] [64, 64] [7, 0] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 11 64 75 116 63 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (2 : ℝ) * r3 + (-2 : ℝ) * q2

end FanO
