import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert7_1800 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [25] [0] [120] [0] [1] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 6 25 31 121 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1801 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [57] [0] [120] [0] [1] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 6 57 63 121 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1802 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [121] [0] [120] [0] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1803 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [11] [0] [120] [0] [3] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1804 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [27] [0] [120] [0] [3] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 4 27 31 123 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1805 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [59] [0] [120] [0] [3] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 4 59 63 123 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1806 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [123] [0] [120] [0] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1807 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1] 1 (by decide) (by decide) [15] [0] [120] [0] [7] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 120 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1808 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1] 1 (by decide) (by decide) [31] [0] [120] [0] [7] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 120 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1809 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1] 1 (by decide) (by decide) [63] [0] [120] [0] [7] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 120 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1810 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] 1 (by decide) (by decide) [127] [0] [120] [0] [7] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 120 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1811 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [31, 8] [0, 0] [120, 0] [0, 0] [15, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1812 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [63, 8] [0, 0] [120, 0] [0, 0] [15, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1813 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 8] [0, 0] [120, 0] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert7_1814 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [63, 24] [0, 0] [120, 0] [0, 0] [31, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1815 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 24] [0, 0] [120, 0] [0, 0] [31, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert7_1816 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [127, 56] [0, 0] [120, 0] [0, 0] [63, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 56 63 120 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert7_1817 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [31, 9] [0, 0] [120, 0] [0, 0] [15, 1] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 6 9 15 121 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1818 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [63, 9] [0, 0] [120, 0] [0, 0] [15, 1] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 6 9 15 121 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1819 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 9] [0, 0] [120, 0] [0, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 6 9 15 121 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1820 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [63, 25] [0, 0] [120, 0] [0, 0] [31, 1] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 6 25 31 121 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1821 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 25] [0, 0] [120, 0] [0, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 6 25 31 121 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1822 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [127, 57] [0, 0] [120, 0] [0, 0] [63, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 6 57 63 121 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1823 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [31, 11] [0, 0] [120, 0] [0, 0] [15, 3] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1824 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [63, 11] [0, 0] [120, 0] [0, 0] [15, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1825 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 11] [0, 0] [120, 0] [0, 0] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1826 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [63, 27] [0, 0] [120, 0] [0, 0] [31, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 27 31 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1827 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 27] [0, 0] [120, 0] [0, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 27 31 123 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1828 : CertP 7 [0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [127, 59] [0, 0] [120, 0] [0, 0] [63, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 59 63 123 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1829 : CertP 7 [0, 0, 0, 1, 1, 1, 2, -1, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, -1, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [55, 0] [120, 64] [0, 0] [0, 0] [127, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 8 64 72 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 72 55 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1830 : CertP 7 [0, 0, 0, 1, 1, 1, 2, -1, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, -1, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [39, 0] [120, 64] [0, 0] [0, 0] [127, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1831 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 0, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [54, 0] [120, 64] [0, 0] [0, 0] [126, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 120 121 126 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 6 9 15 118 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 9 64 73 118 63 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1832 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [38, 0] [120, 64] [0, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 88 89 126 39 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1833 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [52, 0] [120, 64] [0, 0] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 72 75 124 55 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 8 64 72 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 72 55 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1834 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [36, 0] [120, 64] [0, 0] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 88 91 124 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1835 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 0, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [72, 0] [0, 0] [120, 64] [0, 0] [0, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 8 64 72 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1836 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 0, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [88, 0] [0, 0] [120, 64] [0, 0] [0, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 88 95 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1837 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 1, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [73, 0] [0, 0] [120, 64] [0, 0] [1, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 6 73 79 121 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 64 79 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1838 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 1, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [89, 0] [0, 0] [120, 64] [0, 0] [1, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 6 89 95 121 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1839 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 1, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [75, 0] [0, 0] [120, 64] [0, 0] [3, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 11 64 75 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1840 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 1, 1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [91, 0] [0, 0] [120, 64] [0, 0] [3, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 24 67 91 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1841 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [79, 0] [0, 0] [120, 64] [0, 0] [7, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 120 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 64 79 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1842 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [95, 0] [0, 0] [120, 64] [0, 0] [7, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 120 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1843 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [95, 8] [0, 0] [120, 64] [0, 0] [15, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1844 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 72] [0, 0] [120, 64] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 8 64 72 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1845 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 88] [0, 0] [120, 64] [0, 0] [31, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 24 64 88 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1846 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [95, 9] [0, 0] [120, 64] [0, 0] [15, 1] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 6 9 15 121 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1847 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 73] [0, 0] [120, 64] [0, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 72 73 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 8 64 72 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1848 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 89] [0, 0] [120, 64] [0, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 6 89 95 121 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1849 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [95, 11] [0, 0] [120, 64] [0, 0] [15, 3] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1850 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 75] [0, 0] [120, 64] [0, 0] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 11 64 75 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1851 : CertP 7 [0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 91] [0, 0] [120, 64] [0, 0] [31, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 24 67 91 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1852 : CertP 7 [0, 0, 0, 1, 1, 1, 3, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 3, 1, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [95, 72, 0] [0, 0, 0] [120, 64, 64] [0, 0, 0] [15, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 8 64 72 (by decide) (by decide)
  have r3 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_1853 : CertP 7 [0, 0, 0, 1, 1, 1, 3, 2, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 3, 2, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [95, 73, 0] [0, 0, 0] [120, 64, 64] [0, 0, 0] [15, 1, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 72 73 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 8 64 72 (by decide) (by decide)
  have r3 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_1854 : CertP 7 [0, 0, 0, 1, 1, 1, 3, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 1, 3, 2, 2, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [95, 75, 0] [0, 0, 0] [120, 64, 64] [0, 0, 0] [15, 3, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 11 64 75 (by decide) (by decide)
  have r3 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_1855 : CertP 7 [0, 0, 0, 1, 1, 2, 2, -1, -1, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, -1, -1, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [87, 0, 0] [120, 96, 0] [0, 0, 0] [0, 0, 0] [127, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 104 111 23 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 23 40 63 87 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_1856 : CertP 7 [0, 0, 0, 1, 1, 2, 2, -1, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, -1, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [23, 0] [120, 96] [0, 0] [0, 0] [127, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 104 111 23 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1857 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 0, -1, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 0, -1, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [86, 0, 0] [120, 96, 0] [0, 0, 0] [0, 0, 0] [126, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 40 41 126 87 86 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 104 111 23 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 23 40 63 87 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_1858 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 0, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [22, 0] [120, 96] [0, 0] [0, 0] [126, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 104 105 126 23 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 104 111 23 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1859 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 0, 0, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 0, 0, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [84, 0, 0] [120, 96, 0] [0, 0, 0] [0, 0, 0] [124, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 40 43 124 87 84 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 7 104 111 120 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 23 40 63 87 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 104 23 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_1860 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [20, 0] [120, 96] [0, 0] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 11 96 107 116 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 96 31 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1861 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [40, 0] [0, 0] [120, 96] [0, 0] [0, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 40 47 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_1862 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [104, 0] [0, 0] [120, 96] [0, 0] [0, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 104 111 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1863 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 1, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 1, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [41, 0] [0, 0] [120, 96] [0, 0] [1, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 6 41 47 121 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_1864 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 1, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [105, 0] [0, 0] [120, 96] [0, 0] [1, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 96 97 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 8 97 105 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1865 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [43, 0] [0, 0] [120, 96] [0, 0] [3, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 11 32 43 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1

theorem cert7_1866 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [107, 0] [0, 0] [120, 96] [0, 0] [3, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 11 96 107 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1867 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, -1, -1, -2] 2 (by decide) (by decide) [47, 0] [0, 0] [120, 96] [0, 0] [7, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 120 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_1868 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [111, 0] [0, 0] [120, 96] [0, 0] [7, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 7 120 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1869 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, -2] 2 (by decide) (by decide) [63, 40] [0, 0] [120, 96] [0, 0] [15, 0] [64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 40 47 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_1870 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [127, 40] [0, 0] [120, 96] [0, 0] [15, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 40 47 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1871 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 104] [0, 0] [120, 96] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 104 111 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1872 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -2] 2 (by decide) (by decide) [63, 41] [0, 0] [120, 96] [0, 0] [15, 1] [64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 6 41 47 121 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_1873 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [127, 41] [0, 0] [120, 96] [0, 0] [15, 1] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 6 41 47 121 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1874 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 105] [0, 0] [120, 96] [0, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 96 97 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 8 97 105 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1875 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -2] 2 (by decide) (by decide) [63, 43] [0, 0] [120, 96] [0, 0] [15, 3] [64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 11 32 43 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_1876 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [127, 43] [0, 0] [120, 96] [0, 0] [15, 3] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 11 32 43 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1877 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 107] [0, 0] [120, 96] [0, 0] [15, 3] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 11 96 107 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1878 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [127, 127, 40] [0, 0, 0] [120, 96, 0] [0, 0, 0] [63, 15, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 7 40 47 120 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert7_1879 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 3, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 3, 2, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [127, 127, 41] [0, 0, 0] [120, 96, 0] [0, 0, 0] [63, 15, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 6 41 47 121 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_1880 : CertP 7 [0, 0, 0, 1, 1, 2, 2, 3, 3, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 0, 1, 1, 2, 2, 3, 3, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [127, 127, 43] [0, 0, 0] [120, 96, 0] [0, 0, 0] [63, 15, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 11 32 43 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_1881 : CertP 7 [0, 0, 1, 1, 1, 1, 1, -1, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, -1, -1, -1, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [123, 0] [124, 0] [0, 0] [0, 0] [127, 120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1882 : CertP 7 [0, 0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [115, 0] [124, 0] [0, 0] [0, 0] [127, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1883 : CertP 7 [0, 0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [99, 0] [124, 0] [0, 0] [0, 0] [127, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 28 31 99 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1884 : CertP 7 [0, 0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [67, 0] [124, 0] [0, 0] [0, 0] [127, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 60 63 67 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1885 : CertP 7 [0, 0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [3] [124] [0] [0] [127] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1886 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 0, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, -1, -1, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [122, 0] [124, 0] [0, 0] [0, 0] [126, 120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 124 125 126 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 2 5 7 122 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1887 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [114, 0] [124, 0] [0, 0] [0, 0] [126, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 12 13 126 115 114 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1888 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [98, 0] [124, 0] [0, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 28 29 126 99 98 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 28 31 99 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1889 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [0, 0] [66, 0] [124, 0] [0, 0] [0, 0] [126, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 60 61 126 67 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 60 63 67 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-2 : ℝ) * q2

theorem cert7_1890 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [2] [124] [0] [0] [126] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 124 125 126 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1891 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [0] [124] [0] [0] [124] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 124 127 124 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_1892 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [4] [0] [124] [0] [0] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1893 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [12] [0] [124] [0] [0] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 12 15 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1894 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [28] [0] [124] [0] [0] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1895 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [60] [0] [124] [0] [0] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 60 63 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1896 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [124] [0] [124] [0] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1897 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [5] [0] [124] [0] [1] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1898 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [13] [0] [124] [0] [1] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 2 13 15 125 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1899 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [29] [0] [124] [0] [1] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 28 29 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1900 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [61] [0] [124] [0] [1] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 2 61 63 125 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1

theorem cert7_1901 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [125] [0] [124] [0] [1] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1902 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [7] [0] [124] [0] [3] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 124 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1903 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [15] [0] [124] [0] [3] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 124 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1904 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [31] [0] [124] [0] [3] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 124 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1905 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [63] [0] [124] [0] [3] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 124 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_1906 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [127] [0] [124] [0] [3] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 124 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_1907 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [15, 4] [0, 0] [124, 0] [0, 0] [7, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1908 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [31, 4] [0, 0] [124, 0] [0, 0] [7, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1909 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1] 2 (by decide) (by decide) [63, 4] [0, 0] [124, 0] [0, 0] [7, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1910 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] 2 (by decide) (by decide) [127, 4] [0, 0] [124, 0] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert7_1911 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [31, 12] [0, 0] [124, 0] [0, 0] [15, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 12 15 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1912 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [63, 12] [0, 0] [124, 0] [0, 0] [15, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 12 15 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1913 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 12] [0, 0] [124, 0] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 12 15 124 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert7_1914 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [63, 28] [0, 0] [124, 0] [0, 0] [31, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1915 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 28] [0, 0] [124, 0] [0, 0] [31, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert7_1916 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [127, 60] [0, 0] [124, 0] [0, 0] [63, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 60 63 124 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (-2 : ℝ) * q2

theorem cert7_1917 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [15, 5] [0, 0] [124, 0] [0, 0] [7, 1] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1918 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [31, 5] [0, 0] [124, 0] [0, 0] [7, 1] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1919 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, -1] 2 (by decide) (by decide) [63, 5] [0, 0] [124, 0] [0, 0] [7, 1] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1920 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, 0] 2 (by decide) (by decide) [127, 5] [0, 0] [124, 0] [0, 0] [7, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1921 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [31, 13] [0, 0] [124, 0] [0, 0] [15, 1] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 12 13 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 12 15 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1922 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, -1] 2 (by decide) (by decide) [63, 13] [0, 0] [124, 0] [0, 0] [15, 1] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 12 13 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 12 15 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1923 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 13] [0, 0] [124, 0] [0, 0] [15, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 12 13 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 12 15 124 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1924 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, -1] 2 (by decide) (by decide) [63, 29] [0, 0] [124, 0] [0, 0] [31, 1] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 28 29 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1925 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 29] [0, 0] [124, 0] [0, 0] [31, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 28 29 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1926 : CertP 7 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0] 2 (by decide) (by decide) [127, 61] [0, 0] [124, 0] [0, 0] [63, 1] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 61 63 125 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1927 : CertP 7 [0, 0, 1, 1, 1, 1, 2, -1, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, -1, -1, -1, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [59, 0] [124, 64] [0, 0] [0, 0] [127, 120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 68 71 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1928 : CertP 7 [0, 0, 1, 1, 1, 1, 2, -1, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, -1, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [51, 0] [124, 64] [0, 0] [0, 0] [127, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 12 64 76 115 63 51 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1929 : CertP 7 [0, 0, 1, 1, 1, 1, 2, -1, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, -1, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [35, 0] [124, 64] [0, 0] [0, 0] [127, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 28 64 92 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 92 35 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1930 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 0, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 0, -1, -1, -2, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [58, 0] [124, 64] [0, 0] [0, 0] [126, 120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 124 125 126 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 2 5 7 122 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 5 64 69 122 63 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1931 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 0, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [0, 0] [50, 0] [124, 64] [0, 0] [0, 0] [126, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 76 77 126 51 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 12 64 76 115 63 51 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-2 : ℝ) * q2

theorem cert7_1932 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [0, 0] [34, 0] [124, 64] [0, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 92 93 126 35 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 28 64 92 (by decide) (by decide)
  have r3 := rowIIIb h3 127 (by decide) 92 35 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1933 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 0, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [68, 0] [0, 0] [124, 64] [0, 0] [0, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 64 68 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1934 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [76, 0] [0, 0] [124, 64] [0, 0] [0, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 12 15 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 12 64 76 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1935 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [92, 0] [0, 0] [124, 64] [0, 0] [0, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 28 64 92 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1936 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 1, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [69, 0] [0, 0] [124, 64] [0, 0] [1, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 5 64 69 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1937 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 1, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [77, 0] [0, 0] [124, 64] [0, 0] [1, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 2 13 15 125 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 13 64 77 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1938 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 1, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [93, 0] [0, 0] [124, 64] [0, 0] [1, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 2 93 95 125 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1939 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [71, 0] [0, 0] [124, 64] [0, 0] [3, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 124 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 64 71 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1940 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [79, 0] [0, 0] [124, 64] [0, 0] [3, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 124 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 64 79 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1941 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [95, 0] [0, 0] [124, 64] [0, 0] [3, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 3 124 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1942 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [79, 4] [0, 0] [124, 64] [0, 0] [7, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 64 79 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1943 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [95, 4] [0, 0] [124, 64] [0, 0] [7, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1944 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, 0, 0] 2 (by decide) (by decide) [127, 68] [0, 0] [124, 64] [0, 0] [7, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 4 64 68 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1945 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, -1, -1] 2 (by decide) (by decide) [95, 12] [0, 0] [124, 64] [0, 0] [15, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 12 15 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1946 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0] 2 (by decide) (by decide) [127, 76] [0, 0] [124, 64] [0, 0] [15, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 12 15 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 12 64 76 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1947 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0] 2 (by decide) (by decide) [127, 92] [0, 0] [124, 64] [0, 0] [31, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 28 31 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 28 64 92 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_1948 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, -1, -1, -1] 2 (by decide) (by decide) [79, 5] [0, 0] [124, 64] [0, 0] [7, 1] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 15 64 79 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_1949 : CertP 7 [0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 0, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, -1, -1] 2 (by decide) (by decide) [95, 5] [0, 0] [124, 64] [0, 0] [7, 1] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

end FanO
