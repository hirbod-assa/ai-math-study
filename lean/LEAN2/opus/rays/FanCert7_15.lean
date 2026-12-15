import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert7_2250 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [127, 26] [0, 0] [126, 120] [0, 0] [3, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2251 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, -2] 2 (by decide) (by decide) [63, 58] [0, 0] [126, 120] [0, 0] [3, 0] [64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 120 122 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 5 58 63 122 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2252 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, -1] 2 (by decide) (by decide) [127, 58] [0, 0] [126, 120] [0, 0] [3, 0] [64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 120 122 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 5 58 63 122 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2253 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0] 2 (by decide) (by decide) [127, 122] [0, 0] [126, 120] [0, 0] [3, 0] [0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 120 122 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (-2 : ℝ) * q2

theorem cert7_2254 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, -2, -2] 3 (by decide) (by decide) [31, 31, 10] [0, 0, 0] [126, 120, 0] [0, 0, 0] [15, 3, 0] [96, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2255 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0, -2] 3 (by decide) (by decide) [63, 63, 10] [0, 0, 0] [126, 120, 0] [0, 0, 0] [15, 3, 0] [64, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2256 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0] 3 (by decide) (by decide) [127, 127, 10] [0, 0, 0] [126, 120, 0] [0, 0, 0] [15, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert7_2257 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, -2] 3 (by decide) (by decide) [63, 63, 26] [0, 0, 0] [126, 120, 0] [0, 0, 0] [31, 3, 0] [64, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2258 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0] 3 (by decide) (by decide) [127, 127, 26] [0, 0, 0] [126, 120, 0] [0, 0, 0] [31, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert7_2259 : CertP 7 [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0] 3 (by decide) (by decide) [127, 127, 58] [0, 0, 0] [126, 120, 0] [0, 0, 0] [63, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 120 122 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 5 58 63 122 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (-3 : ℝ) * q2

theorem cert7_2260 : CertP 7 [0, 1, 1, 2, 2, 2, 3, -1, -1, -2, -2, -3, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 3, -1, -1, -2, -2, -3, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [53, 0, 0] [126, 120, 64] [0, 0, 0] [0, 0, 0] [127, 124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 14 15 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 74 78 53 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 14 64 78 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 78 49 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2261 : CertP 7 [0, 1, 1, 2, 2, 2, 3, -1, -1, -2, -2, -2, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 3, -1, -1, -2, -2, -2, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [37, 0, 0] [126, 120, 64] [0, 0, 0] [0, 0, 0] [127, 124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 26 64 90 101 63 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 126 1 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_2262 : CertP 7 [0, 1, 1, 2, 2, 2, 3, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 3, 0, 0, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [74, 0, 0] [0, 0, 0] [126, 120, 64] [0, 0, 0] [0, 0, 0] [124, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 64 74 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2263 : CertP 7 [0, 1, 1, 2, 2, 2, 3, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 3, 0, 0, -1, -1, -1, -2, -2] 3 (by decide) (by decide) [90, 0, 0] [0, 0, 0] [126, 120, 64] [0, 0, 0] [0, 0, 0] [124, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 90 91 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 27 31 100 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 27 64 91 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 100 27 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2264 : CertP 7 [0, 1, 1, 2, 2, 2, 3, 1, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 3, 1, 0, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [75, 0, 0] [0, 0, 0] [126, 120, 64] [0, 0, 0] [1, 0, 0] [124, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 11 64 75 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2265 : CertP 7 [0, 1, 1, 2, 2, 2, 3, 1, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 3, 1, 0, -1, -1, -1, -2, -2] 3 (by decide) (by decide) [91, 0, 0] [0, 0, 0] [126, 120, 64] [0, 0, 0] [1, 0, 0] [124, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 27 31 100 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 27 64 91 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 100 27 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2266 : CertP 7 [0, 1, 1, 2, 2, 2, 3, 1, 1, 0, 0, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 3, 1, 1, 0, 0, -2, -2, -2] 3 (by decide) (by decide) [79, 10, 0] [0, 0, 0] [126, 120, 64] [0, 0, 0] [3, 0, 0] [112, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 64 79 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2267 : CertP 7 [0, 1, 1, 2, 2, 2, 3, 1, 1, 0, 0, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 3, 1, 1, 0, 0, -1, -2, -2] 3 (by decide) (by decide) [95, 10, 0] [0, 0, 0] [126, 120, 64] [0, 0, 0] [3, 0, 0] [112, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2268 : CertP 7 [0, 1, 1, 2, 2, 2, 3, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 3, 1, 1, 0, 0, -1, -1, -1] 3 (by decide) (by decide) [127, 74, 0] [0, 0, 0] [126, 120, 64] [0, 0, 0] [3, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 64 74 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2269 : CertP 7 [0, 1, 1, 2, 2, 2, 3, 1, 1, 0, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 3, 1, 1, 0, 0, 0, -2, -2] 3 (by decide) (by decide) [95, 26, 0] [0, 0, 0] [126, 120, 64] [0, 0, 0] [3, 0, 0] [96, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2270 : CertP 7 [0, 1, 1, 2, 2, 2, 3, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 3, 1, 1, 0, 0, 0, -1, -1] 3 (by decide) (by decide) [127, 90, 0] [0, 0, 0] [126, 120, 64] [0, 0, 0] [3, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 26 64 90 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2271 : CertP 7 [0, 1, 1, 2, 2, 2, 3, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 3, 2, 2, 1, 1, 0, 0, 0] 3 (by decide) (by decide) [127, 127, 74] [0, 0, 0] [126, 120, 64] [0, 0, 0] [15, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 64 74 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_2272 : CertP 7 [0, 1, 1, 2, 2, 2, 3, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 3, 2, 2, 1, 1, 1, 0, 0] 3 (by decide) (by decide) [127, 127, 90] [0, 0, 0] [126, 120, 64] [0, 0, 0] [31, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 26 64 90 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_2273 : CertP 7 [0, 1, 1, 2, 2, 2, 4, 1, 1, 0, 0, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 4, 1, 1, 0, 0, -2, -2, -2] 4 (by decide) (by decide) [79, 74, 0, 0] [0, 0, 0, 0] [126, 120, 64, 64] [0, 0, 0, 0] [3, 0, 0, 0] [112, 112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 64 74 (by decide) (by decide)
  have r5 := rowI1 hpc1 15 64 79 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2274 : CertP 7 [0, 1, 1, 2, 2, 2, 4, 1, 1, 0, 0, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 4, 1, 1, 0, 0, -1, -2, -2] 4 (by decide) (by decide) [95, 74, 0, 0] [0, 0, 0, 0] [126, 120, 64, 64] [0, 0, 0, 0] [3, 0, 0, 0] [112, 96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 64 74 (by decide) (by decide)
  have r5 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2275 : CertP 7 [0, 1, 1, 2, 2, 2, 4, 1, 1, 0, 0, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 4, 1, 1, 0, 0, 0, -2, -2] 4 (by decide) (by decide) [95, 90, 0, 0] [0, 0, 0, 0] [126, 120, 64, 64] [0, 0, 0, 0] [3, 0, 0, 0] [96, 96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 24 26 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 24 31 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 26 64 90 (by decide) (by decide)
  have r5 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2276 : CertP 7 [0, 1, 1, 2, 2, 2, 4, 2, 2, 1, 1, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 4, 2, 2, 1, 1, 0, -2, -2] 4 (by decide) (by decide) [95, 95, 10, 0] [0, 0, 0, 0] [126, 120, 64, 64] [0, 0, 0, 0] [15, 3, 0, 0] [96, 96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2277 : CertP 7 [0, 1, 1, 2, 2, 2, 5, 2, 2, 1, 1, 0, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 2, 5, 2, 2, 1, 1, 0, -2, -2] 5 (by decide) (by decide) [95, 95, 74, 0, 0] [0, 0, 0, 0, 0] [126, 120, 64, 64, 64] [0, 0, 0, 0, 0] [15, 3, 0, 0, 0] [96, 96, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 64 74 (by decide) (by decide)
  have r5 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * r6 + (2 : ℝ) * q1 + (-3 : ℝ) * q2

theorem cert7_2278 : CertP 7 [0, 1, 1, 2, 2, 3, 3, -1, -1, -2, -2, -3, -3, -4] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, -1, -1, -2, -2, -3, -3, -4] 4 (by decide) (by decide) [0, 0, 0, 0] [85, 0, 0, 0] [126, 120, 96, 0] [0, 0, 0, 0] [0, 0, 0, 0] [127, 124, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 2 104 106 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 7 104 111 120 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r6 := rowII2 hpc2 hl 127 (by decide) 21 42 63 85 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 106 21 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r9 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (1 : ℝ) * r9 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2279 : CertP 7 [0, 1, 1, 2, 2, 3, 3, -1, -1, -2, -2, -3, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, -1, -1, -2, -2, -3, -3, -3] 3 (by decide) (by decide) [0, 0, 0] [21, 0, 0] [126, 120, 96] [0, 0, 0] [0, 0, 0] [127, 124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 104 106 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 104 111 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 106 21 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2280 : CertP 7 [0, 1, 1, 2, 2, 3, 3, 0, 0, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, 0, 0, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [42, 0, 0] [0, 0, 0] [126, 120, 96] [0, 0, 0] [0, 0, 0] [124, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 104 106 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 104 111 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 21 42 63 106 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (3 : ℝ) * q1

theorem cert7_2281 : CertP 7 [0, 1, 1, 2, 2, 3, 3, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, 0, 0, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [106, 0, 0] [0, 0, 0] [126, 120, 96] [0, 0, 0] [0, 0, 0] [124, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 104 106 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 104 111 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2282 : CertP 7 [0, 1, 1, 2, 2, 3, 3, 1, 0, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, 1, 0, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [43, 0, 0] [0, 0, 0] [126, 120, 96] [0, 0, 0] [1, 0, 0] [124, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 11 32 43 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (3 : ℝ) * q1

theorem cert7_2283 : CertP 7 [0, 1, 1, 2, 2, 3, 3, 1, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, 1, 0, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [107, 0, 0] [0, 0, 0] [126, 120, 96] [0, 0, 0] [1, 0, 0] [124, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 126 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 11 96 107 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2284 : CertP 7 [0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, -2, -2, -3] 3 (by decide) (by decide) [47, 10, 0] [0, 0, 0] [126, 120, 96] [0, 0, 0] [3, 0, 0] [112, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * r7 + (3 : ℝ) * q1

theorem cert7_2285 : CertP 7 [0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, -2, -2, -2] 3 (by decide) (by decide) [111, 10, 0] [0, 0, 0] [126, 120, 96] [0, 0, 0] [3, 0, 0] [112, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2286 : CertP 7 [0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, -1, -1, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, -1, -1, -3] 3 (by decide) (by decide) [63, 42, 0] [0, 0, 0] [126, 120, 96] [0, 0, 0] [3, 0, 0] [112, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 32 42 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (1 : ℝ) * r7 + (3 : ℝ) * q1

theorem cert7_2287 : CertP 7 [0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, -1, -1, -2] 3 (by decide) (by decide) [127, 42, 0] [0, 0, 0] [126, 120, 96] [0, 0, 0] [3, 0, 0] [112, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 104 106 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 104 111 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 21 42 63 106 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2288 : CertP 7 [0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, -1, -1, -1] 3 (by decide) (by decide) [127, 106, 0] [0, 0, 0] [126, 120, 96] [0, 0, 0] [3, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 104 106 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 104 111 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2289 : CertP 7 [0, 1, 1, 2, 2, 3, 3, 2, 2, 1, 1, 0, 0, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, 2, 2, 1, 1, 0, 0, -3] 3 (by decide) (by decide) [63, 63, 42] [0, 0, 0] [126, 120, 96] [0, 0, 0] [15, 3, 0] [64, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 32 42 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (3 : ℝ) * r6 + (3 : ℝ) * q1

theorem cert7_2290 : CertP 7 [0, 1, 1, 2, 2, 3, 3, 2, 2, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, 2, 2, 1, 1, 0, 0, -1] 3 (by decide) (by decide) [127, 127, 42] [0, 0, 0] [126, 120, 96] [0, 0, 0] [15, 3, 0] [64, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 32 42 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2291 : CertP 7 [0, 1, 1, 2, 2, 3, 3, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, 2, 2, 1, 1, 0, 0, 0] 3 (by decide) (by decide) [127, 127, 106] [0, 0, 0] [126, 120, 96] [0, 0, 0] [15, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 104 106 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 104 111 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_2292 : CertP 7 [0, 1, 1, 2, 2, 3, 3, 3, 3, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 3, 3, 3, 2, 2, 1, 1, 0] 4 (by decide) (by decide) [127, 127, 127, 42] [0, 0, 0, 0] [126, 120, 96, 0] [0, 0, 0, 0] [63, 15, 3, 0] [0, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 32 42 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-4 : ℝ) * q2

theorem cert7_2293 : CertP 7 [0, 1, 1, 2, 2, 3, 4, 1, 1, 0, 0, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 3, 4, 1, 1, 0, 0, -2, -2, -2] 4 (by decide) (by decide) [111, 74, 0, 0] [0, 0, 0, 0] [126, 120, 96, 64] [0, 0, 0, 0] [3, 0, 0, 0] [112, 112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 64 74 (by decide) (by decide)
  have r5 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2294 : CertP 7 [0, 1, 1, 2, 2, 4, 4, 1, 1, 0, 0, -2, -2, -4] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 4, 4, 1, 1, 0, 0, -2, -2, -4] 4 (by decide) (by decide) [47, 42, 0, 0] [0, 0, 0, 0] [126, 120, 96, 96] [0, 0, 0, 0] [3, 0, 0, 0] [112, 112, 64, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 104 106 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 104 111 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r5 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r6 := rowI2 hpc1 127 (by decide) 21 42 63 106 (by decide) (by decide) (by decide) (by decide)
  have r7 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r9 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * r8 + (2 : ℝ) * r9 + (4 : ℝ) * q1

theorem cert7_2295 : CertP 7 [0, 1, 1, 2, 2, 4, 4, 1, 1, 0, 0, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 4, 4, 1, 1, 0, 0, -2, -2, -3] 4 (by decide) (by decide) [111, 42, 0, 0] [0, 0, 0, 0] [126, 120, 96, 96] [0, 0, 0, 0] [3, 0, 0, 0] [112, 112, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 10 11 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 32 42 (by decide) (by decide)
  have r5 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r6 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * r8 + (3 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2296 : CertP 7 [0, 1, 1, 2, 2, 4, 4, 1, 1, 0, 0, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [0, 1, 1, 2, 2, 4, 4, 1, 1, 0, 0, -2, -2, -2] 4 (by decide) (by decide) [111, 106, 0, 0] [0, 0, 0, 0] [126, 120, 96, 96] [0, 0, 0, 0] [3, 0, 0, 0] [112, 112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 104 106 (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 104 111 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (2 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2297 : CertP 7 [1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [0] [0] [127] [0] [0] [127] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowIIIb h3 127 (by decide) 127 0 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (-1 : ℝ) * q2

theorem cert7_2298 : CertP 7 [1, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [1] [0] [127] [0] [0] [126] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_2299 : CertP 7 [1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1] 1 (by decide) (by decide) [3] [0] [127] [0] [0] [124] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_2300 : CertP 7 [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, -1, -1, -1, -1] 1 (by decide) (by decide) [7] [0] [127] [0] [0] [120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_2301 : CertP 7 [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, -1, -1] 1 (by decide) (by decide) [15] [0] [127] [0] [0] [112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_2302 : CertP 7 [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1] 1 (by decide) (by decide) [31] [0] [127] [0] [0] [96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_2303 : CertP 7 [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1] 1 (by decide) (by decide) [63] [0] [127] [0] [0] [64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * q1

theorem cert7_2304 : CertP 7 [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] 1 (by decide) (by decide) [127] [0] [127] [0] [0] [0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (-1 : ℝ) * q2

theorem cert7_2305 : CertP 7 [1, 1, 1, 1, 1, 1, 2, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 2, 0, -1, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [65, 0] [0, 0] [127, 64] [0, 0] [0, 0] [126, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 64 65 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2306 : CertP 7 [1, 1, 1, 1, 1, 1, 2, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 2, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [67, 0] [0, 0] [127, 64] [0, 0] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2307 : CertP 7 [1, 1, 1, 1, 1, 1, 2, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 2, 0, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [71, 0] [0, 0] [127, 64] [0, 0] [0, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 64 71 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2308 : CertP 7 [1, 1, 1, 1, 1, 1, 2, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 2, 0, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [79, 0] [0, 0] [127, 64] [0, 0] [0, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 64 79 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2309 : CertP 7 [1, 1, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, -1, -1] 2 (by decide) (by decide) [95, 0] [0, 0] [127, 64] [0, 0] [0, 0] [96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2310 : CertP 7 [1, 1, 1, 1, 1, 2, 2, 0, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 2, 2, 0, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [33, 0] [0, 0] [127, 96] [0, 0] [0, 0] [126, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 32 33 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2311 : CertP 7 [1, 1, 1, 1, 1, 2, 2, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 2, 2, 0, -1, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [97, 0] [0, 0] [127, 96] [0, 0] [0, 0] [126, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 96 97 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2312 : CertP 7 [1, 1, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [35, 0] [0, 0] [127, 96] [0, 0] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2313 : CertP 7 [1, 1, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 2, 2, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [99, 0] [0, 0] [127, 96] [0, 0] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 96 99 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2314 : CertP 7 [1, 1, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [39, 0] [0, 0] [127, 96] [0, 0] [0, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 32 39 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2315 : CertP 7 [1, 1, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 2, 2, 0, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [103, 0] [0, 0] [127, 96] [0, 0] [0, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 96 103 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2316 : CertP 7 [1, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, -1, -1, -2] 2 (by decide) (by decide) [47, 0] [0, 0] [127, 96] [0, 0] [0, 0] [112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2317 : CertP 7 [1, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 1, 2, 2, 0, 0, 0, 0, -1, -1, -1] 2 (by decide) (by decide) [111, 0] [0, 0] [127, 96] [0, 0] [0, 0] [112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 15 96 111 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2318 : CertP 7 [1, 1, 1, 1, 2, 2, 2, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 2, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [17, 0] [0, 0] [127, 112] [0, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 14 17 31 113 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2319 : CertP 7 [1, 1, 1, 1, 2, 2, 2, 0, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 2, 0, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [49, 0] [0, 0] [127, 112] [0, 0] [0, 0] [126, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 48 49 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2320 : CertP 7 [1, 1, 1, 1, 2, 2, 2, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 2, 0, -1, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [113, 0] [0, 0] [127, 112] [0, 0] [0, 0] [126, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2321 : CertP 7 [1, 1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [19, 0] [0, 0] [127, 112] [0, 0] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 12 19 31 115 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2322 : CertP 7 [1, 1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [51, 0] [0, 0] [127, 112] [0, 0] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 48 51 124 79 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 76 51 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2323 : CertP 7 [1, 1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 2, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [115, 0] [0, 0] [127, 112] [0, 0] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2324 : CertP 7 [1, 1, 1, 1, 2, 2, 2, 0, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 2, 0, 0, 0, -1, -1, -2, -2] 2 (by decide) (by decide) [23, 0] [0, 0] [127, 112] [0, 0] [0, 0] [120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 104 23 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2325 : CertP 7 [1, 1, 1, 1, 2, 2, 2, 0, 0, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 2, 0, 0, 0, -1, -1, -1, -2] 2 (by decide) (by decide) [55, 0] [0, 0] [127, 112] [0, 0] [0, 0] [120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 48 55 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 15 48 63 112 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2326 : CertP 7 [1, 1, 1, 1, 2, 2, 2, 0, 0, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 2, 0, 0, 0, -1, -1, -1, -1] 2 (by decide) (by decide) [119, 0] [0, 0] [127, 112] [0, 0] [0, 0] [120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 7 112 119 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2327 : CertP 7 [1, 1, 1, 1, 2, 2, 3, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 3, 0, -1, -1, -1, -1, -2, -2] 3 (by decide) (by decide) [81, 0, 0] [0, 0, 0] [127, 112, 64] [0, 0, 0] [0, 0, 0] [126, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 112 113 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 14 81 95 113 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2328 : CertP 7 [1, 1, 1, 1, 2, 2, 3, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 3, 0, 0, -1, -1, -1, -2, -2] 3 (by decide) (by decide) [83, 0, 0] [0, 0, 0] [127, 112, 64] [0, 0, 0] [0, 0, 0] [124, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 112 115 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 12 83 95 115 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2329 : CertP 7 [1, 1, 1, 1, 2, 2, 3, 0, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 1, 2, 2, 3, 0, 0, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [87, 0, 0] [0, 0, 0] [127, 112, 64] [0, 0, 0] [0, 0, 0] [120, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 23 64 87 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 104 23 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2330 : CertP 7 [1, 1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [9, 0] [0, 0] [127, 120] [0, 0] [0, 0] [126, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 6 9 15 121 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2331 : CertP 7 [1, 1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [25, 0] [0, 0] [127, 120] [0, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 24 25 126 103 102 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 102 25 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2332 : CertP 7 [1, 1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [57, 0] [0, 0] [127, 120] [0, 0] [0, 0] [126, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 56 57 126 71 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 56 63 71 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 70 57 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2333 : CertP 7 [1, 1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 2, 0, -1, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [121, 0] [0, 0] [127, 120] [0, 0] [0, 0] [126, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2334 : CertP 7 [1, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [11, 0] [0, 0] [127, 120] [0, 0] [0, 0] [124, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * q1

theorem cert7_2335 : CertP 7 [1, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [27, 0] [0, 0] [127, 120] [0, 0] [0, 0] [124, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 27 31 100 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 100 27 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2336 : CertP 7 [1, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [59, 0] [0, 0] [127, 120] [0, 0] [0, 0] [124, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 68 59 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2337 : CertP 7 [1, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 2, 0, 0, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [123, 0] [0, 0] [127, 120] [0, 0] [0, 0] [124, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2338 : CertP 7 [1, 1, 1, 2, 2, 2, 3, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 3, 0, -1, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [73, 0, 0] [0, 0, 0] [127, 120, 64] [0, 0, 0] [0, 0, 0] [126, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 72 73 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 8 64 72 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2339 : CertP 7 [1, 1, 1, 2, 2, 2, 3, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 3, 0, -1, -1, -1, -1, -2, -2] 3 (by decide) (by decide) [89, 0, 0] [0, 0, 0] [127, 120, 64] [0, 0, 0] [0, 0, 0] [126, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 24 25 126 103 102 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 25 64 89 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 102 25 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2340 : CertP 7 [1, 1, 1, 2, 2, 2, 3, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 3, 0, 0, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [75, 0, 0] [0, 0, 0] [127, 120, 64] [0, 0, 0] [0, 0, 0] [124, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 11 64 75 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2341 : CertP 7 [1, 1, 1, 2, 2, 2, 3, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 2, 3, 0, 0, -1, -1, -1, -2, -2] 3 (by decide) (by decide) [91, 0, 0] [0, 0, 0] [127, 120, 64] [0, 0, 0] [0, 0, 0] [124, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 27 31 100 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 27 64 91 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 100 27 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2342 : CertP 7 [1, 1, 1, 2, 2, 3, 3, 0, -1, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 3, 3, 0, -1, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [41, 0, 0] [0, 0, 0] [127, 120, 96] [0, 0, 0] [0, 0, 0] [126, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 6 41 47 121 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (3 : ℝ) * q1

theorem cert7_2343 : CertP 7 [1, 1, 1, 2, 2, 3, 3, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 3, 3, 0, -1, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [105, 0, 0] [0, 0, 0] [127, 120, 96] [0, 0, 0] [0, 0, 0] [126, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 96 97 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 7 8 15 120 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 8 97 105 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2344 : CertP 7 [1, 1, 1, 2, 2, 3, 3, 0, 0, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 3, 3, 0, 0, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [43, 0, 0] [0, 0, 0] [127, 120, 96] [0, 0, 0] [0, 0, 0] [124, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 11 32 43 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (3 : ℝ) * q1

theorem cert7_2345 : CertP 7 [1, 1, 1, 2, 2, 3, 3, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 1, 2, 2, 3, 3, 0, 0, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [107, 0, 0] [0, 0, 0] [127, 120, 96] [0, 0, 0] [0, 0, 0] [124, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 11 96 107 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 112 15 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2346 : CertP 7 [1, 1, 2, 2, 2, 2, 2, 0, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 2, 2, 0, -1, -1, -2, -2, -2, -2] 2 (by decide) (by decide) [5, 0] [0, 0] [127, 124] [0, 0] [0, 0] [126, 120] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 124 125 126 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 2 5 7 122 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 122 5 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2347 : CertP 7 [1, 1, 2, 2, 2, 2, 2, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 2, 2, 0, -1, -1, -1, -2, -2, -2] 2 (by decide) (by decide) [13, 0] [0, 0] [127, 124] [0, 0] [0, 0] [126, 112] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 12 13 126 115 114 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 114 13 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2348 : CertP 7 [1, 1, 2, 2, 2, 2, 2, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 2, 2, 0, -1, -1, -1, -1, -2, -2] 2 (by decide) (by decide) [29, 0] [0, 0] [127, 124] [0, 0] [0, 0] [126, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 28 29 126 99 98 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 28 31 99 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 98 29 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2349 : CertP 7 [1, 1, 2, 2, 2, 2, 2, 0, -1, -1, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 2, 2, 0, -1, -1, -1, -1, -1, -2] 2 (by decide) (by decide) [61, 0] [0, 0] [127, 124] [0, 0] [0, 0] [126, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 60 61 126 67 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 60 63 67 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowIIIa h3 127 (by decide) 66 61 (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2350 : CertP 7 [1, 1, 2, 2, 2, 2, 2, 0, -1, -1, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 2, 2, 0, -1, -1, -1, -1, -1, -1] 2 (by decide) (by decide) [125, 0] [0, 0] [127, 124] [0, 0] [0, 0] [126, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2351 : CertP 7 [1, 1, 2, 2, 2, 2, 3, 0, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 2, 3, 0, -1, -1, -2, -2, -2, -2] 3 (by decide) (by decide) [69, 0, 0] [0, 0, 0] [127, 124, 64] [0, 0, 0] [0, 0, 0] [126, 120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 5 64 69 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2352 : CertP 7 [1, 1, 2, 2, 2, 2, 3, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 2, 3, 0, -1, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [77, 0, 0] [0, 0, 0] [127, 124, 64] [0, 0, 0] [0, 0, 0] [126, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 12 13 126 115 114 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 13 64 77 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 114 13 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2353 : CertP 7 [1, 1, 2, 2, 2, 2, 3, 0, -1, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 2, 3, 0, -1, -1, -1, -1, -2, -2] 3 (by decide) (by decide) [93, 0, 0] [0, 0, 0] [127, 124, 64] [0, 0, 0] [0, 0, 0] [126, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 93 95 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 31 64 95 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 96 31 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2354 : CertP 7 [1, 1, 2, 2, 2, 3, 3, 0, -1, -1, -2, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 3, 3, 0, -1, -1, -2, -2, -2, -3] 3 (by decide) (by decide) [37, 0, 0] [0, 0, 0] [127, 124, 96] [0, 0, 0] [0, 0, 0] [126, 120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 60 61 126 67 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 60 63 67 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 96 103 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 24 37 61 103 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 66 61 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2355 : CertP 7 [1, 1, 2, 2, 2, 3, 3, 0, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 3, 3, 0, -1, -1, -2, -2, -2, -2] 3 (by decide) (by decide) [101, 0, 0] [0, 0, 0] [127, 124, 96] [0, 0, 0] [0, 0, 0] [126, 120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 5 96 101 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2356 : CertP 7 [1, 1, 2, 2, 2, 3, 3, 0, -1, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 3, 3, 0, -1, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [45, 0, 0] [0, 0, 0] [127, 124, 96] [0, 0, 0] [0, 0, 0] [126, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 12 13 126 115 114 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 13 32 45 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 64 63 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 114 13 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2357 : CertP 7 [1, 1, 2, 2, 2, 3, 3, 0, -1, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 2, 3, 3, 0, -1, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [109, 0, 0] [0, 0, 0] [127, 124, 96] [0, 0, 0] [0, 0, 0] [126, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 12 13 126 115 114 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 13 96 109 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 114 13 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2358 : CertP 7 [1, 1, 2, 2, 3, 3, 3, 0, -1, -1, -2, -2, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 3, 3, 3, 0, -1, -1, -2, -2, -3, -3] 3 (by decide) (by decide) [21, 0, 0] [0, 0, 0] [127, 124, 112] [0, 0, 0] [0, 0, 0] [126, 120, 96] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 116 117 126 11 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 4 112 116 (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 10 21 31 106 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 106 21 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 116 11 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2359 : CertP 7 [1, 1, 2, 2, 3, 3, 3, 0, -1, -1, -2, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 3, 3, 3, 0, -1, -1, -2, -2, -2, -3] 3 (by decide) (by decide) [53, 0, 0] [0, 0, 0] [127, 124, 112] [0, 0, 0] [0, 0, 0] [126, 120, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 52 53 126 75 74 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 52 55 75 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 74 53 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 112 15 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 124 3 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_2360 : CertP 7 [1, 1, 2, 2, 3, 3, 3, 0, -1, -1, -2, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 3, 3, 3, 0, -1, -1, -2, -2, -2, -2] 3 (by decide) (by decide) [117, 0, 0] [0, 0, 0] [127, 124, 112] [0, 0, 0] [0, 0, 0] [126, 120, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 5 112 117 (by decide) (by decide)
  have r4 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 126 1 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_2361 : CertP 7 [1, 1, 2, 2, 3, 3, 4, 0, -1, -1, -2, -2, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [1, 1, 2, 2, 3, 3, 4, 0, -1, -1, -2, -2, -3, -3] 4 (by decide) (by decide) [85, 0, 0, 0] [0, 0, 0, 0] [127, 124, 112, 64] [0, 0, 0, 0] [0, 0, 0, 0] [126, 120, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 116 117 126 11 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 4 112 116 (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 10 21 31 106 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI1 hpc1 21 64 85 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 106 21 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 116 11 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 120 7 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

end FanO
