import FanCertBase

set_option linter.all false
set_option maxHeartbeats 1000000

namespace FanO

theorem cert7_0 : CertP 7 [-5, -3, -3, -1, -1, -1, 0, 3, 3, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-5, -3, -3, -1, -1, -1, 0, 3, 3, 1, 1, 0, -1, -1] 5 (by decide) (by decide) [0, 0, 0, 0, 0] [117, 37, 0, 0, 0] [0, 0, 0, 0, 0] [63, 7, 7, 1, 1] [15, 3, 3, 0, 0] [96, 0, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 26 64 90 101 63 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (2 : ℝ) * r1 + (2 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (1 : ℝ) * r7 + (-5 : ℝ) * q2

theorem cert7_1 : CertP 7 [-5, -2, -2, -2, -1, -1, 0, 2, 2, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-5, -2, -2, -2, -1, -1, 0, 2, 2, 0, -1, -1, -2, -2] 5 (by decide) (by decide) [0, 0, 0, 0, 0] [125, 125, 41, 0, 0] [0, 0, 0, 0, 0] [63, 15, 1, 1, 1] [3, 3, 0, 0, 0] [120, 96, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 86 87 41 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (3 : ℝ) * r0 + (1 : ℝ) * r1 + (2 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (-5 : ℝ) * q2

theorem cert7_2 : CertP 7 [-4, -4, -2, -2, -1, -1, 0, 2, 2, 2, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -4, -2, -2, -1, -1, 0, 2, 2, 2, 0, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [123, 43, 0, 0] [0, 0, 0, 0] [63, 15, 3, 3] [7, 7, 0, 0] [96, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 20 64 84 107 63 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (2 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-4 : ℝ) * q2

theorem cert7_3 : CertP 7 [-4, -4, -2, -2, -1, -1, 0, 3, 2, 2, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -4, -2, -2, -1, -1, 0, 3, 2, 2, 0, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [123, 42, 0, 0] [0, 0, 0, 0] [63, 15, 3, 3] [7, 7, 1, 0] [96, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 5 64 69 122 63 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowII1 hpc2 hl 127 (by decide) 16 69 85 111 58 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r8 := rowIIIb h3 127 (by decide) 5 122 (by decide) (by decide)
  have r9 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (1 : ℝ) * r9 + (1 : ℝ) * q1 + (-3 : ℝ) * q2

theorem cert7_4 : CertP 7 [-4, -4, -2, -2, -1, -1, 0, 4, 2, 2, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -4, -2, -2, -1, -1, 0, 4, 2, 2, 0, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [122, 42, 0, 0] [0, 0, 0, 0] [63, 15, 3, 3] [7, 7, 1, 1] [96, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 5 64 69 122 63 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 16 69 85 111 58 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (2 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (2 : ℝ) * r6 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_5 : CertP 7 [-4, -3, -3, -2, -2, -1, -1, 3, 3, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -3, -3, -2, -2, -1, -1, 3, 3, 2, 2, 1, 1, 0] 4 (by decide) (by decide) [0, 0, 0, 0] [85, 0, 0, 0] [0, 0, 0, 0] [127, 31, 7, 1] [63, 15, 3, 0] [0, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 5 42 47 85 80 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r6 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 31 96 (by decide) (by decide)
  have r9 := rowIIIb h3 127 (by decide) 47 80 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (1 : ℝ) * r9 + (1 : ℝ) * q1 + (-3 : ℝ) * q2

theorem cert7_6 : CertP 7 [-4, -3, -3, -1, -1, -1, 0, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -3, -3, -1, -1, -1, 0, 2, 2, 1, 1, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [119, 37, 0, 0] [0, 0, 0, 0] [63, 7, 7, 1] [15, 3, 0, 0] [96, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 26 64 90 101 63 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-4 : ℝ) * q2

theorem cert7_7 : CertP 7 [-4, -3, -3, -1, -1, -1, 0, 3, 3, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -3, -3, -1, -1, -1, 0, 3, 3, 1, 1, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [117, 36, 0, 0] [0, 0, 0, 0] [63, 7, 7, 1] [15, 3, 3, 0] [96, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 88 91 124 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r8 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * r7 + (1 : ℝ) * r8 + (-4 : ℝ) * q2

theorem cert7_8 : CertP 7 [-4, -3, -2, -2, -1, -1, 0, 2, 2, 2, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -3, -2, -2, -1, -1, 0, 2, 2, 2, 0, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [123, 41, 0, 0] [0, 0, 0, 0] [63, 15, 3, 1] [7, 7, 0, 0] [96, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 86 87 41 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (-4 : ℝ) * q2

theorem cert7_9 : CertP 7 [-4, -2, -2, -2, -1, -1, 0, 2, 2, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -2, -2, -2, -1, -1, 0, 2, 2, 0, -1, -1, -2, -2] 4 (by decide) (by decide) [0, 0, 0, 0] [125, 125, 40, 0] [0, 0, 0, 0] [63, 15, 1, 1] [3, 3, 0, 0] [120, 96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 23 64 87 104 63 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (2 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-4 : ℝ) * q2

theorem cert7_10 : CertP 7 [-4, -2, -2, -2, -1, -1, 0, 2, 2, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -2, -2, -2, -1, -1, 0, 2, 2, 0, 0, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [125, 45, 0, 0] [0, 0, 0, 0] [63, 15, 1, 1] [3, 3, 0, 0] [96, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 82 83 45 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (-4 : ℝ) * q2

theorem cert7_11 : CertP 7 [-4, -2, -2, -2, -1, -1, 0, 2, 2, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -2, -2, -2, -1, -1, 0, 2, 2, 1, 0, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [125, 41, 0, 0] [0, 0, 0, 0] [63, 15, 1, 1] [7, 3, 0, 0] [96, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 86 87 41 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-4 : ℝ) * q2

theorem cert7_12 : CertP 7 [-4, -2, -2, -2, -1, -1, 0, 2, 2, 2, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -2, -2, -2, -1, -1, 0, 2, 2, 2, 0, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [121, 41, 0, 0] [0, 0, 0, 0] [63, 15, 1, 1] [7, 7, 0, 0] [96, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 86 87 41 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 6 7 121 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (-4 : ℝ) * q2

theorem cert7_13 : CertP 7 [-4, -2, -2, -1, -1, -1, 0, 2, 2, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -2, -2, -1, -1, -1, 0, 2, 2, 0, 0, -1, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [125, 53, 0, 0] [0, 0, 0, 0] [63, 7, 1, 1] [3, 3, 0, 0] [112, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 10 64 74 117 63 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (-4 : ℝ) * q2

theorem cert7_14 : CertP 7 [-4, -2, -2, -1, -1, -1, 0, 2, 2, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -2, -2, -1, -1, -1, 0, 2, 2, 0, 0, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [125, 37, 0, 0] [0, 0, 0, 0] [63, 7, 1, 1] [3, 3, 0, 0] [96, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 26 64 90 101 63 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (-4 : ℝ) * q2

theorem cert7_15 : CertP 7 [-4, -2, -2, -1, -1, -1, 0, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -2, -2, -1, -1, -1, 0, 2, 2, 1, 1, 0, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [117, 33, 0, 0] [0, 0, 0, 0] [63, 7, 1, 1] [15, 3, 0, 0] [96, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 94 95 33 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 31 64 95 96 63 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-4 : ℝ) * q2

theorem cert7_16 : CertP 7 [-4, -2, -2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -2, -2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -2] 4 (by decide) (by decide) [0, 0, 0, 0] [125, 85, 0, 0] [0, 0, 0, 0] [31, 7, 1, 1] [3, 3, 0, 0] [112, 64, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 58 59 69 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowII2 hpc2 hl 127 (by decide) 16 42 58 85 69 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * r7 + (-4 : ℝ) * q2

theorem cert7_17 : CertP 7 [-4, -2, -2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -2, -2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [125, 21, 0, 0] [0, 0, 0, 0] [31, 7, 1, 1] [3, 3, 0, 0] [112, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 10 96 106 117 31 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (-4 : ℝ) * q2

theorem cert7_18 : CertP 7 [-4, -2, -2, -1, -1, 0, 1, 2, 2, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -2, -2, -1, -1, 0, 1, 2, 2, 0, 0, -1, -1, -1] 4 (by decide) (by decide) [0, 0, 0, 0] [61, 21, 0, 0] [64, 0, 0, 0] [31, 7, 1, 1] [3, 3, 0, 0] [112, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 106 107 21 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 66 67 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowII1 hpc2 hl 127 (by decide) 11 96 107 116 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r8 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (-4 : ℝ) * q2

theorem cert7_19 : CertP 7 [-4, -2, -2, 0, 0, 1, 1, 4, 4, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-4, -2, -2, 0, 0, 1, 1, 4, 4, 2, 2, 1, 1, 0] 4 (by decide) (by decide) [122, 42, 0, 0] [0, 0, 0, 0] [96, 0, 0, 0] [7, 7, 1, 1] [63, 15, 3, 3] [0, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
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
  linear_combination (1 : ℝ) * r0 + (2 : ℝ) * r1 + (2 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (2 : ℝ) * r7 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_20 : CertP 7 [-3, -3, -3, -2, -2, -1, -1, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -3, -2, -2, -1, -1, 2, 2, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [87, 0, 0] [0, 0, 0] [127, 31, 7] [63, 15, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 104 111 23 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 23 40 63 87 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 63 64 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_21 : CertP 7 [-3, -3, -3, -2, -2, -1, -1, 3, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -3, -2, -2, -1, -1, 3, 2, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [86, 0, 0] [0, 0, 0] [127, 31, 7] [63, 15, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 56 57 126 71 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 56 63 71 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 16 41 57 86 70 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 63 64 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_22 : CertP 7 [-3, -3, -3, -2, -2, -1, -1, 3, 3, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -3, -2, -2, -1, -1, 3, 3, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [84, 0, 0] [0, 0, 0] [127, 31, 7] [63, 15, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 40 43 124 87 84 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 104 111 23 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 23 40 63 87 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 63 64 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_23 : CertP 7 [-3, -3, -3, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -3, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [119, 39, 0] [0, 0, 0] [63, 7, 7] [15, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_24 : CertP 7 [-3, -3, -3, -1, -1, -1, 0, 2, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -3, -1, -1, -1, 0, 2, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [119, 38, 0] [0, 0, 0] [63, 7, 7] [15, 1, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 88 89 126 39 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_25 : CertP 7 [-3, -3, -3, -1, -1, -1, 0, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -3, -1, -1, -1, 0, 2, 2, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [119, 36, 0] [0, 0, 0] [63, 7, 7] [15, 3, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 88 91 124 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_26 : CertP 7 [-3, -3, -3, -1, -1, -1, 0, 3, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -3, -1, -1, -1, 0, 3, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [118, 38, 0] [0, 0, 0] [63, 7, 7] [15, 1, 1] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 120 121 126 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 88 89 126 39 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 6 9 15 118 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_27 : CertP 7 [-3, -3, -3, -1, -1, -1, 0, 3, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -3, -1, -1, -1, 0, 3, 2, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [118, 36, 0] [0, 0, 0] [63, 7, 7] [15, 3, 1] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 120 121 126 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 27 31 100 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 6 9 15 118 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 27 64 91 100 63 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_28 : CertP 7 [-3, -3, -3, -1, -1, -1, 0, 3, 3, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -3, -1, -1, -1, 0, 3, 3, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [116, 36, 0] [0, 0, 0] [63, 7, 7] [15, 3, 3] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 88 91 124 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_29 : CertP 7 [-3, -3, -2, -2, -2, -1, -1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -2, -1, -1, 2, 2, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [91, 0, 0] [0, 0, 0] [127, 31, 3] [63, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 4 96 100 123 31 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 27 36 63 91 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 63 64 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_30 : CertP 7 [-3, -3, -2, -2, -2, -1, -1, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -2, -1, -1, 2, 2, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [83, 0, 0] [0, 0, 0] [127, 31, 3] [63, 15, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 60 63 67 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 16 44 60 83 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 63 64 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_31 : CertP 7 [-3, -3, -2, -2, -2, -1, -1, 3, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -2, -1, -1, 3, 2, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [90, 0, 0] [0, 0, 0] [127, 31, 3] [63, 7, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 5 32 37 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 31 96 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 37 90 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_32 : CertP 7 [-3, -3, -2, -2, -2, -1, -1, 3, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -2, -1, -1, 3, 2, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [82, 0, 0] [0, 0, 0] [127, 31, 3] [63, 15, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 61 63 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 16 45 61 82 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 61 66 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_33 : CertP 7 [-3, -3, -2, -2, -1, -1, -1, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, -1, 2, 2, 2, 1, 1, 0, 0] 3 (by decide) (by decide) [0, 0, 0] [107, 0, 0] [0, 0, 0] [127, 15, 3] [31, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_34 : CertP 7 [-3, -3, -2, -2, -1, -1, -1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, -1, 2, 2, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [75, 0, 0] [0, 0, 0] [127, 15, 3] [63, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 52 55 75 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 63 64 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_35 : CertP 7 [-3, -3, -2, -2, -1, -1, -1, 3, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, -1, 3, 2, 2, 1, 1, 0, 0] 3 (by decide) (by decide) [0, 0, 0] [106, 0, 0] [0, 0, 0] [127, 15, 3] [31, 7, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 5 112 117 122 15 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 10 21 31 106 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 5 122 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_36 : CertP 7 [-3, -3, -2, -2, -1, -1, -1, 3, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, -1, 3, 2, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [74, 0, 0] [0, 0, 0] [127, 15, 3] [63, 7, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 52 53 126 75 74 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 52 55 75 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 63 64 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_37 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 0, -1, -1, -2, -2, -3, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 0, -1, -1, -2, -2, -3, -3] 4 (by decide) (by decide) [0, 0, 0, 0] [127, 127, 127, 42] [0, 0, 0, 0] [63, 15, 3, 0] [0, 0, 0, 0] [126, 120, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 84 85 126 43 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 20 64 84 107 63 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (3 : ℝ) * r6 + (-4 : ℝ) * q2

theorem cert7_38 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 0, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 0, 0, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [0, 0, 0] [127, 127, 43] [0, 0, 0] [63, 15, 3] [0, 0, 0] [120, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 20 64 84 107 63 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_39 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 1, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 1, 0, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [0, 0, 0] [127, 127, 42] [0, 0, 0] [63, 15, 3] [1, 0, 0] [120, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 84 85 126 43 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 20 64 84 107 63 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_40 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [127, 43, 0] [0, 0, 0] [63, 15, 3] [7, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 20 64 84 107 63 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_41 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 2, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 2, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [127, 42, 0] [0, 0, 0] [63, 15, 3] [7, 1, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 5 64 69 122 63 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 16 69 85 111 58 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_42 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 2, 2, 2, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 2, 2, 2, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [123, 40, 0] [0, 0, 0] [63, 15, 3] [7, 7, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 23 64 87 104 63 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_43 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 2, 2, 2, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 2, 2, 2, 1, 1, 0, -1] 3 (by decide) (by decide) [0, 0, 0] [107, 0, 0] [0, 0, 0] [63, 15, 3] [31, 7, 0] [64, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 63 64 127 64 63 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_44 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 2, 2, 2, 1, 1, 0, 0] 3 (by decide) (by decide) [0, 0, 0] [43, 0, 0] [0, 0, 0] [63, 15, 3] [31, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 20 64 84 107 63 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_45 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 3, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 3, 0, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [0, 0, 0] [126, 126, 42] [0, 0, 0] [63, 15, 3] [1, 1, 1] [120, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 84 85 126 43 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 20 64 84 107 63 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (3 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_46 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 3, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 3, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [126, 42, 0] [0, 0, 0] [63, 15, 3] [7, 1, 1] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 84 85 126 43 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 20 64 84 107 63 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_47 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 3, 2, 2, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 3, 2, 2, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [122, 40, 0] [0, 0, 0] [63, 15, 3] [7, 7, 1] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 23 64 87 104 63 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 5 122 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_48 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 3, 2, 2, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 3, 2, 2, 1, 1, 0, -1] 3 (by decide) (by decide) [0, 0, 0] [106, 0, 0] [0, 0, 0] [63, 15, 3] [31, 7, 1] [64, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 5 112 117 122 15 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 10 21 31 106 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 63 64 127 64 63 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 5 122 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_49 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 3, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 3, 2, 2, 1, 1, 0, 0] 3 (by decide) (by decide) [0, 0, 0] [42, 0, 0] [0, 0, 0] [63, 15, 3] [31, 7, 1] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 5 64 69 122 63 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 16 69 85 111 58 42 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 5 122 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_50 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 3, 3, 3, 2, 2, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 3, 3, 3, 2, 2, 1, 1] 3 (by decide) (by decide) [84, 0, 0] [0, 0, 0] [0, 0, 0] [63, 15, 3] [127, 31, 7] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 20 64 84 107 63 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 43 84 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_51 : CertP 7 [-3, -3, -2, -2, -1, -1, 0, 4, 3, 3, 2, 2, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -2, -1, -1, 0, 4, 3, 3, 2, 2, 1, 1] 4 (by decide) (by decide) [85, 0, 0, 0] [0, 0, 0, 0] [0, 0, 0, 0] [63, 15, 3, 0] [127, 31, 7, 1] [0, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 84 85 (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 4 16 20 123 111 107 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 20 64 84 107 63 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 43 84 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (1 : ℝ) * q1 + (-3 : ℝ) * q2

theorem cert7_52 : CertP 7 [-3, -3, -2, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [119, 35, 0] [0, 0, 0] [63, 7, 3] [15, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 28 31 99 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 28 64 92 99 63 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_53 : CertP 7 [-3, -3, -2, -1, -1, -1, 0, 2, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -1, -1, -1, 0, 2, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [119, 34, 0] [0, 0, 0] [63, 7, 3] [15, 1, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 92 93 126 35 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 28 31 99 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 28 64 92 99 63 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_54 : CertP 7 [-3, -3, -2, -1, -1, -1, 0, 3, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -2, -1, -1, -1, 0, 3, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [118, 34, 0] [0, 0, 0] [63, 7, 3] [15, 1, 1] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 120 121 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 92 93 126 35 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 28 31 99 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 6 9 15 121 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 28 64 92 99 63 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 9 118 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_55 : CertP 7 [-3, -3, -1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [123, 51, 0] [0, 0, 0] [63, 3, 3] [7, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 12 64 76 115 63 51 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_56 : CertP 7 [-3, -3, -1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [123, 35, 0] [0, 0, 0] [63, 3, 3] [7, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 28 31 99 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 28 64 92 99 63 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_57 : CertP 7 [-3, -3, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [115, 35, 0] [0, 0, 0] [63, 3, 3] [15, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 28 31 99 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 28 64 92 99 63 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_58 : CertP 7 [-3, -3, -1, -1, -1, -1, 0, 2, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, -1, 0, 2, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [123, 50, 0] [0, 0, 0] [63, 3, 3] [7, 1, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 76 77 126 51 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 12 64 76 115 63 51 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_59 : CertP 7 [-3, -3, -1, -1, -1, -1, 0, 2, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, -1, 0, 2, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [123, 34, 0] [0, 0, 0] [63, 3, 3] [7, 1, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 92 93 126 35 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 28 31 99 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 28 64 92 99 63 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_60 : CertP 7 [-3, -3, -1, -1, -1, -1, 0, 2, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, -1, 0, 2, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [115, 34, 0] [0, 0, 0] [63, 3, 3] [15, 1, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 92 93 126 35 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 28 31 99 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 28 64 92 99 63 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_61 : CertP 7 [-3, -3, -1, -1, -1, -1, 0, 3, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, -1, 0, 3, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [122, 50, 0] [0, 0, 0] [63, 3, 3] [7, 1, 1] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 76 77 126 51 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 12 64 76 115 63 51 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_62 : CertP 7 [-3, -3, -1, -1, -1, -1, 0, 3, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, -1, 0, 3, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [122, 34, 0] [0, 0, 0] [63, 3, 3] [7, 1, 1] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 92 93 126 35 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 3 28 31 99 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 28 64 92 99 63 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_63 : CertP 7 [-3, -3, -1, -1, -1, -1, 0, 3, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, -1, 0, 3, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [114, 34, 0] [0, 0, 0] [63, 3, 3] [15, 1, 1] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 92 93 126 35 34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 12 13 126 115 114 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 28 31 99 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 28 64 92 99 63 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_64 : CertP 7 [-3, -3, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -2] 3 (by decide) (by decide) [0, 0, 0] [123, 83, 0] [0, 0, 0] [31, 3, 3] [7, 0, 0] [112, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 60 63 67 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 16 44 60 83 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_65 : CertP 7 [-3, -3, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [123, 19, 0] [0, 0, 0] [31, 3, 3] [7, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 12 96 108 115 31 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_66 : CertP 7 [-3, -3, -1, -1, -1, 0, 0, 2, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, 0, 0, 2, 1, 1, 0, -1, -1, -2] 3 (by decide) (by decide) [0, 0, 0] [123, 82, 0] [0, 0, 0] [31, 3, 3] [7, 1, 0] [112, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 60 61 126 67 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 60 63 67 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 16 45 61 82 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_67 : CertP 7 [-3, -3, -1, -1, -1, 0, 0, 2, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, 0, 0, 2, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [123, 18, 0] [0, 0, 0] [31, 3, 3] [7, 1, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 96 97 126 31 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 12 97 109 115 30 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_68 : CertP 7 [-3, -3, -1, -1, -1, 0, 0, 3, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, 0, 0, 3, 1, 1, 0, -1, -1, -2] 3 (by decide) (by decide) [0, 0, 0] [122, 82, 0] [0, 0, 0] [31, 3, 3] [7, 1, 1] [112, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 60 61 126 67 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 3 60 63 67 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 16 45 61 82 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r8 := rowIIIb h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_69 : CertP 7 [-3, -3, -1, -1, -1, 0, 0, 3, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, 0, 0, 3, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [122, 18, 0] [0, 0, 0] [31, 3, 3] [7, 1, 1] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 96 97 126 31 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 12 97 109 115 30 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 5 122 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_70 : CertP 7 [-3, -3, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [59, 19, 0] [64, 0, 0] [31, 3, 3] [7, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 68 71 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 64 71 (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 12 96 108 115 31 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 71 56 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_71 : CertP 7 [-3, -3, -1, -1, -1, 0, 1, 2, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, 0, 1, 2, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [59, 18, 0] [64, 0, 0] [31, 3, 3] [7, 1, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII1 hpc2 hl 127 (by decide) 1 96 97 126 31 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 3 68 71 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 64 71 (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 12 97 109 115 30 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 71 56 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_72 : CertP 7 [-3, -3, -1, -1, -1, 0, 1, 3, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, -1, 0, 1, 3, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [58, 18, 0] [64, 0, 0] [31, 3, 3] [7, 1, 1] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 1 96 97 126 31 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 5 64 69 (by decide) (by decide)
  have r5 := rowII1 hpc2 hl 127 (by decide) 12 97 109 115 30 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 1 126 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r8 := rowIIIb h3 127 (by decide) 69 58 (by decide) (by decide)
  have q0 := norm_vp0 (n := 7) hvp0
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (-1 : ℝ) * q0 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_73 : CertP 7 [-3, -3, -1, -1, 0, 1, 1, 3, 3, 3, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, 0, 1, 1, 3, 3, 3, 1, 1, 1, 0] 3 (by decide) (by decide) [116, 36, 0] [0, 0, 0] [96, 0, 0] [15, 3, 3] [63, 7, 7] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 4 112 116 123 15 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 4 32 36 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 11 116 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_74 : CertP 7 [-3, -3, -1, -1, 0, 1, 1, 4, 3, 3, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, 0, 1, 1, 4, 3, 3, 1, 1, 1, 0] 4 (by decide) (by decide) [117, 36, 0, 0] [0, 0, 0, 0] [96, 0, 0, 0] [15, 3, 3, 0] [63, 7, 7, 1] [0, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 4 32 36 (by decide) (by decide)
  have r5 := rowI1 hpc1 5 112 117 (by decide) (by decide)
  have r6 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (2 : ℝ) * r7 + (1 : ℝ) * r8 + (3 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_75 : CertP 7 [-3, -3, -1, -1, 0, 1, 1, 5, 3, 3, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -3, -1, -1, 0, 1, 1, 5, 3, 3, 1, 1, 1, 0] 5 (by decide) (by decide) [117, 37, 0, 0, 0] [0, 0, 0, 0, 0] [96, 0, 0, 0, 0] [15, 3, 3, 0, 0] [63, 7, 7, 1, 1] [0, 0, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI1 hpc1 1 124 125 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 2 5 7 125 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 5 112 117 (by decide) (by decide)
  have r4 := rowI1 hpc1 5 32 37 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 15 112 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (2 : ℝ) * r1 + (2 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (1 : ℝ) * r7 + (3 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_76 : CertP 7 [-3, -2, -2, -2, -2, -1, -1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -2, -1, -1, 2, 2, 1, 1, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [93, 0, 0] [0, 0, 0] [127, 31, 1] [63, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 34 35 93 92 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 3 32 35 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 31 96 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 35 92 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_77 : CertP 7 [-3, -2, -2, -2, -2, -1, -1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -2, -1, -1, 2, 2, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [89, 0, 0] [0, 0, 0] [127, 31, 1] [63, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 38 39 89 88 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 96 103 120 31 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 24 39 63 88 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 63 64 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_78 : CertP 7 [-3, -2, -2, -2, -2, -1, -1, 2, 2, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -2, -1, -1, 2, 2, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [81, 0, 0] [0, 0, 0] [127, 31, 1] [63, 15, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 46 47 81 80 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 31 96 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 47 80 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_79 : CertP 7 [-3, -2, -2, -2, -1, -1, -1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, -1, 2, 2, 1, 1, 1, 0, 0] 3 (by decide) (by decide) [0, 0, 0] [109, 0, 0] [0, 0, 0] [127, 15, 1] [31, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 2 112 114 125 15 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 13 18 31 109 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_80 : CertP 7 [-3, -2, -2, -2, -1, -1, -1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, -1, 2, 2, 1, 1, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [77, 0, 0] [0, 0, 0] [127, 15, 1] [63, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 50 51 77 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 48 51 124 79 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 63 64 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_81 : CertP 7 [-3, -2, -2, -2, -1, -1, -1, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, -1, 2, 2, 2, 1, 1, 0, 0] 3 (by decide) (by decide) [0, 0, 0] [105, 0, 0] [0, 0, 0] [127, 15, 1] [31, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 9 22 31 105 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_82 : CertP 7 [-3, -2, -2, -2, -1, -1, -1, 2, 2, 2, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, -1, 2, 2, 2, 1, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [73, 0, 0] [0, 0, 0] [127, 15, 1] [63, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 54 55 73 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 48 55 120 79 72 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 15 48 63 79 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 63 64 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_83 : CertP 7 [-3, -2, -2, -2, -1, -1, 0, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, 0, 0, 0, -1, -1, -1, -2, -2] 3 (by decide) (by decide) [0, 0, 0] [127, 127, 45] [0, 0, 0] [63, 15, 1] [0, 0, 0] [124, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 82 83 45 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_84 : CertP 7 [-3, -2, -2, -2, -1, -1, 0, 0, 0, 0, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, 0, 0, 0, 0, -1, -1, -2, -2] 3 (by decide) (by decide) [0, 0, 0] [127, 127, 41] [0, 0, 0] [63, 15, 1] [0, 0, 0] [120, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 86 87 41 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_85 : CertP 7 [-3, -2, -2, -2, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [127, 45, 0] [0, 0, 0] [63, 15, 1] [3, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 82 83 45 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_86 : CertP 7 [-3, -2, -2, -2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [127, 41, 0] [0, 0, 0] [63, 15, 1] [7, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 86 87 41 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 80 87 120 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 16 64 80 111 63 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_87 : CertP 7 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 0, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [125, 44, 0] [0, 0, 0] [63, 15, 1] [3, 3, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_88 : CertP 7 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [125, 40, 0] [0, 0, 0] [63, 15, 1] [7, 3, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 16 71 87 111 56 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_89 : CertP 7 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 1, 1, 1, 0, -1] 3 (by decide) (by decide) [0, 0, 0] [109, 0, 0] [0, 0, 0] [63, 15, 1] [31, 3, 0] [64, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 2 112 114 125 15 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 13 18 31 109 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 63 64 127 64 63 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_90 : CertP 7 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 1, 1, 1, 0, 0] 3 (by decide) (by decide) [0, 0, 0] [45, 0, 0] [0, 0, 0] [63, 15, 1] [31, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 82 83 45 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_91 : CertP 7 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 2, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 2, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [121, 40, 0] [0, 0, 0] [63, 15, 1] [7, 7, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 6 7 121 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 16 23 120 111 104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 23 64 87 104 63 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_92 : CertP 7 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 2, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 2, 1, 1, 0, -1] 3 (by decide) (by decide) [0, 0, 0] [105, 0, 0] [0, 0, 0] [63, 15, 1] [31, 7, 0] [64, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 9 22 31 105 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 63 64 127 64 63 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_93 : CertP 7 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 2, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, 0, 2, 2, 2, 1, 1, 0, 0] 3 (by decide) (by decide) [0, 0, 0] [41, 0, 0] [0, 0, 0] [63, 15, 1] [31, 7, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 86 87 41 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 7 80 87 120 47 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 16 64 80 111 63 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_94 : CertP 7 [-3, -2, -2, -2, -1, -1, 0, 3, 3, 2, 2, 2, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, 0, 3, 3, 2, 2, 2, 1, 1] 3 (by decide) (by decide) [82, 0, 0] [0, 0, 0] [0, 0, 0] [63, 15, 1] [127, 31, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 82 83 45 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 16 19 124 111 108 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 19 64 83 108 63 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 45 82 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_95 : CertP 7 [-3, -2, -2, -2, -1, -1, 0, 3, 3, 3, 2, 2, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -2, -1, -1, 0, 3, 3, 3, 2, 2, 1, 1] 3 (by decide) (by decide) [86, 0, 0] [0, 0, 0] [0, 0, 0] [63, 15, 1] [127, 31, 7] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 86 87 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 7 80 87 (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 15 16 31 111 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 16 64 80 111 63 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 47 80 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_96 : CertP 7 [-3, -2, -2, -1, -1, -1, -1, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, -1, 2, 2, 1, 1, 0, 0, 0] 3 (by decide) (by decide) [0, 0, 0] [117, 0, 0] [0, 0, 0] [127, 7, 1] [15, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_97 : CertP 7 [-3, -2, -2, -1, -1, -1, -1, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, -1, 2, 2, 1, 1, 1, 0, 0] 3 (by decide) (by decide) [0, 0, 0] [101, 0, 0] [0, 0, 0] [127, 7, 1] [31, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_98 : CertP 7 [-3, -2, -2, -1, -1, -1, -1, 2, 2, 1, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, -1, 2, 2, 1, 1, 1, 1, 0] 3 (by decide) (by decide) [0, 0, 0] [69, 0, 0] [0, 0, 0] [127, 7, 1] [63, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 0 127 127 127 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 58 59 69 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 63 64 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_99 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 0, 0, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [0, 0, 0] [127, 127, 53] [0, 0, 0] [63, 7, 1] [0, 0, 0] [124, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 10 64 74 117 63 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_100 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 0, 0, -1, -1, -1, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 0, 0, -1, -1, -1, -2, -2] 3 (by decide) (by decide) [0, 0, 0] [127, 127, 37] [0, 0, 0] [63, 7, 1] [0, 0, 0] [124, 96, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 26 64 90 101 63 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_101 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [127, 53, 0] [0, 0, 0] [63, 7, 1] [3, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 10 64 74 117 63 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_102 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [127, 37, 0] [0, 0, 0] [63, 7, 1] [3, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 26 64 90 101 63 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_103 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [119, 33, 0] [0, 0, 0] [63, 7, 1] [15, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 94 95 33 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 8 15 119 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 31 64 95 96 63 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_104 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 0, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [125, 52, 0] [0, 0, 0] [63, 7, 1] [3, 3, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 11 64 75 116 63 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_105 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 0, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [125, 36, 0] [0, 0, 0] [63, 7, 1] [3, 3, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 88 91 124 39 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 7 24 31 103 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 24 64 88 103 63 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_106 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [117, 32, 0] [0, 0, 0] [63, 7, 1] [15, 3, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 31 64 95 96 63 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_107 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 1, 1, 0, 0, -1] 3 (by decide) (by decide) [0, 0, 0] [117, 0, 0] [0, 0, 0] [63, 7, 1] [15, 3, 0] [64, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 63 64 127 64 63 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_108 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 1, 1, 0, 0, 0] 3 (by decide) (by decide) [0, 0, 0] [53, 0, 0] [0, 0, 0] [63, 7, 1] [15, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 10 64 74 117 63 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_109 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 1, 1, 1, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 1, 1, 1, 0, -1] 3 (by decide) (by decide) [0, 0, 0] [101, 0, 0] [0, 0, 0] [63, 7, 1] [31, 3, 0] [64, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 63 64 127 64 63 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_110 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 1, 1, 1, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 2, 2, 1, 1, 1, 0, 0] 3 (by decide) (by decide) [0, 0, 0] [37, 0, 0] [0, 0, 0] [63, 7, 1] [31, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 26 64 90 101 63 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_111 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 3, 3, 2, 2, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 3, 3, 2, 2, 1, 1, 1] 3 (by decide) (by decide) [74, 0, 0] [0, 0, 0] [0, 0, 0] [63, 7, 1] [127, 15, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 5 10 15 122 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 10 64 74 (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 63 64 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_112 : CertP 7 [-3, -2, -2, -1, -1, -1, 0, 3, 3, 2, 2, 2, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, -1, 0, 3, 3, 2, 2, 2, 1, 1] 3 (by decide) (by decide) [90, 0, 0] [0, 0, 0] [0, 0, 0] [63, 7, 1] [127, 31, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 26 31 101 96 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 26 64 90 101 63 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 31 96 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 37 90 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_113 : CertP 7 [-3, -2, -2, -1, -1, 0, 0, 0, 0, -1, -1, -2, -2, -3] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 0, 0, 0, -1, -1, -2, -2, -3] 3 (by decide) (by decide) [0, 0, 0] [127, 127, 85] [0, 0, 0] [31, 7, 1] [0, 0, 0] [124, 112, 64] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 58 59 69 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 16 42 58 85 69 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_114 : CertP 7 [-3, -2, -2, -1, -1, 0, 0, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 0, 0, 0, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [0, 0, 0] [127, 127, 21] [0, 0, 0] [31, 7, 1] [0, 0, 0] [124, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 106 107 21 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 11 96 107 116 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_115 : CertP 7 [-3, -2, -2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -2] 3 (by decide) (by decide) [0, 0, 0] [127, 85, 0] [0, 0, 0] [31, 7, 1] [3, 0, 0] [112, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 58 59 69 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 59 63 68 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 16 42 58 85 69 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_116 : CertP 7 [-3, -2, -2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [127, 21, 0] [0, 0, 0] [31, 7, 1] [3, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 10 96 106 117 31 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 0 127 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_117 : CertP 7 [-3, -2, -2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -2] 3 (by decide) (by decide) [0, 0, 0] [125, 84, 0] [0, 0, 0] [31, 7, 1] [3, 3, 0] [112, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 40 43 124 87 84 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 7 104 111 23 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 23 40 63 87 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (2 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_118 : CertP 7 [-3, -2, -2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 0, 2, 2, 0, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [125, 20, 0] [0, 0, 0] [31, 7, 1] [3, 3, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 11 96 107 116 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_119 : CertP 7 [-3, -2, -2, -1, -1, 0, 0, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 0, 2, 2, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [117, 0, 0] [0, 0, 0] [31, 7, 1] [15, 3, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 31 96 127 96 31 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_120 : CertP 7 [-3, -2, -2, -1, -1, 0, 0, 2, 2, 1, 1, 0, 0, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 0, 2, 2, 1, 1, 0, 0, -1] 3 (by decide) (by decide) [0, 0, 0] [85, 0, 0] [0, 0, 0] [31, 7, 1] [15, 3, 0] [64, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 58 63 69 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowII2 hpc2 hl 127 (by decide) 16 42 58 85 69 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (-3 : ℝ) * q2

theorem cert7_121 : CertP 7 [-3, -2, -2, -1, -1, 0, 0, 2, 2, 1, 1, 0, 0, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 0, 2, 2, 1, 1, 0, 0, 0] 3 (by decide) (by decide) [0, 0, 0] [21, 0, 0] [0, 0, 0] [31, 7, 1] [15, 3, 0] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 106 107 21 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 11 96 107 116 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_122 : CertP 7 [-3, -2, -2, -1, -1, 0, 0, 3, 3, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 0, 3, 3, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [42, 0, 0] [0, 0, 0] [0, 0, 0] [31, 7, 1] [63, 15, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 5 42 47 122 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 31 96 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_123 : CertP 7 [-3, -2, -2, -1, -1, 0, 0, 3, 3, 2, 2, 1, 1, 1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 0, 3, 3, 2, 2, 1, 1, 1] 3 (by decide) (by decide) [106, 0, 0] [0, 0, 0] [0, 0, 0] [31, 7, 1] [127, 15, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 2 104 106 (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 7 104 111 23 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 23 104 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_124 : CertP 7 [-3, -2, -2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [63, 21, 0] [64, 0, 0] [31, 7, 1] [3, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 5 10 15 117 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 10 96 106 117 31 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_125 : CertP 7 [-3, -2, -2, -1, -1, 0, 1, 2, 2, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 1, 2, 2, 0, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [61, 20, 0] [64, 0, 0] [31, 7, 1] [3, 3, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 66 67 61 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 64 67 (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 11 96 107 116 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 67 60 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (-3 : ℝ) * q2

theorem cert7_126 : CertP 7 [-3, -2, -2, -1, -1, 0, 1, 2, 2, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 1, 2, 2, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [53, 0, 0] [64, 0, 0] [31, 7, 1] [15, 3, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowII2 hpc2 hl 127 (by decide) 1 74 75 53 52 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 4 11 15 123 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 11 64 75 (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 31 96 127 96 31 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 75 52 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_127 : CertP 7 [-3, -2, -2, -1, -1, 0, 1, 3, 3, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 1, 3, 3, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [106, 0, 0] [0, 0, 0] [64, 0, 0] [31, 7, 1] [63, 15, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI2 hpc1 127 (by decide) 1 2 3 126 (by decide) (by decide) (by decide) (by decide)
  have r1 := rowI1 hpc1 2 104 106 (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 7 104 111 23 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 63 64 127 (by decide) (by decide)
  have r5 := rowIIIa h3 127 (by decide) 1 126 (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 23 104 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_128 : CertP 7 [-3, -2, -2, -1, -1, 0, 2, 0, 0, -1, -1, -2, -2, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, -1, -1, 0, 2, 0, 0, -1, -1, -2, -2, -2] 3 (by decide) (by decide) [0, 0, 0] [63, 63, 21] [64, 64, 0] [31, 7, 1] [0, 0, 0] [124, 112, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 106 107 21 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII2 hpc2 hl 127 (by decide) 4 11 15 116 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 11 96 107 116 31 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 64 63 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (2 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_129 : CertP 7 [-3, -2, -2, 0, 0, 1, 1, 3, 3, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, 0, 0, 1, 1, 3, 3, 2, 2, 1, 1, 0] 3 (by decide) (by decide) [122, 40, 0] [0, 0, 0] [96, 0, 0] [7, 7, 1] [63, 15, 3] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI2 hpc1 127 (by decide) 7 40 47 120 (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_130 : CertP 7 [-3, -2, -2, 0, 0, 1, 1, 4, 4, 2, 2, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -2, 0, 0, 1, 1, 4, 4, 2, 2, 1, 1, 0] 4 (by decide) (by decide) [123, 42, 0, 0] [0, 0, 0, 0] [96, 0, 0, 0] [7, 7, 1, 0] [63, 15, 3, 3] [0, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 122 123 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI1 hpc1 3 120 123 (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 3 120 123 124 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowI2 hpc1 127 (by decide) 5 42 47 122 (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI1 hpc1 15 32 47 (by decide) (by decide)
  have r6 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 5 122 (by decide) (by decide)
  have r9 := rowIIIa h3 127 (by decide) 7 120 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (1 : ℝ) * r9 + (2 : ℝ) * q1 + (-2 : ℝ) * q2

theorem cert7_131 : CertP 7 [-3, -2, -1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [123, 49, 0] [0, 0, 0] [63, 3, 1] [7, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 14 15 113 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 14 64 78 113 63 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_132 : CertP 7 [-3, -2, -1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [123, 33, 0] [0, 0, 0] [63, 3, 1] [7, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 94 95 33 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 31 64 95 96 63 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_133 : CertP 7 [-3, -2, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [115, 33, 0] [0, 0, 0] [63, 3, 1] [15, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 94 95 33 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 12 15 115 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 31 64 95 96 63 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_134 : CertP 7 [-3, -2, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -2] 3 (by decide) (by decide) [0, 0, 0] [123, 81, 0] [0, 0, 0] [31, 3, 1] [7, 0, 0] [112, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 110 111 17 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 17 46 63 81 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_135 : CertP 7 [-3, -2, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [123, 17, 0] [0, 0, 0] [31, 3, 1] [7, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 110 111 17 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 4 7 123 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_136 : CertP 7 [-3, -2, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [59, 17, 0] [64, 0, 0] [31, 3, 1] [7, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 110 111 17 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 3 68 71 59 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 7 64 71 (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 71 56 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_137 : CertP 7 [-3, -2, -1, -1, 0, 1, 1, 3, 3, 3, 1, 1, 1, 0] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -2, -1, -1, 0, 1, 1, 3, 3, 3, 1, 1, 1, 0] 3 (by decide) (by decide) [118, 36, 0] [0, 0, 0] [96, 0, 0] [15, 3, 1] [63, 7, 7] [0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 118 119 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowI2 hpc1 127 (by decide) 3 4 7 124 (by decide) (by decide) (by decide) (by decide)
  have r3 := rowI1 hpc1 4 32 36 (by decide) (by decide)
  have r4 := rowII1 hpc2 hl 127 (by decide) 7 112 119 120 15 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowI2 hpc1 127 (by decide) 31 32 63 96 (by decide) (by decide) (by decide) (by decide)
  have r6 := rowIIIa h3 127 (by decide) 3 124 (by decide) (by decide)
  have r7 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have r8 := rowIIIa h3 127 (by decide) 9 118 (by decide) (by decide)
  have q1 := norm_vp1 127 (by decide) hvp1
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (1 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (1 : ℝ) * r6 + (1 : ℝ) * r7 + (1 : ℝ) * r8 + (2 : ℝ) * q1 + (-1 : ℝ) * q2

theorem cert7_138 : CertP 7 [-3, -1, -1, -1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -1, -1, -1, -1, -1, 0, 1, 1, 0, -1, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [125, 57, 0] [0, 0, 0] [63, 1, 1] [3, 0, 0] [120, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 70 71 57 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 64 71 120 63 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_139 : CertP 7 [-3, -1, -1, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -1, -1, -1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [125, 49, 0] [0, 0, 0] [63, 1, 1] [3, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 14 15 113 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 14 64 78 113 63 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_140 : CertP 7 [-3, -1, -1, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -1, -1, -1, -1, -1, 0, 1, 1, 0, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [125, 33, 0] [0, 0, 0] [63, 1, 1] [3, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 94 95 33 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 31 64 95 96 63 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_141 : CertP 7 [-3, -1, -1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -1, -1, -1, -1, -1, 0, 1, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [121, 49, 0] [0, 0, 0] [63, 1, 1] [7, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 14 15 113 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 6 7 121 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 14 64 78 113 63 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_142 : CertP 7 [-3, -1, -1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -1, -1, -1, -1, -1, 0, 1, 1, 1, 0, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [121, 33, 0] [0, 0, 0] [63, 1, 1] [7, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 94 95 33 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 6 7 121 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 31 64 95 96 63 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_143 : CertP 7 [-3, -1, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -1, -1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [113, 33, 0] [0, 0, 0] [63, 1, 1] [15, 0, 0] [96, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 94 95 33 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 14 15 113 112 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 31 64 95 96 63 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 15 112 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_144 : CertP 7 [-3, -1, -1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -1, -1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -2] 3 (by decide) (by decide) [0, 0, 0] [125, 89, 0] [0, 0, 0] [31, 1, 1] [3, 0, 0] [120, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 38 39 89 88 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 96 103 120 31 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 24 39 63 88 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_145 : CertP 7 [-3, -1, -1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -1, -1, -1, -1, 0, 0, 1, 1, 0, -1, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [125, 25, 0] [0, 0, 0] [31, 1, 1] [3, 0, 0] [120, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 102 103 25 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 7 96 103 120 31 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_146 : CertP 7 [-3, -1, -1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -1, -1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -2] 3 (by decide) (by decide) [0, 0, 0] [125, 81, 0] [0, 0, 0] [31, 1, 1] [3, 0, 0] [112, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 46 47 81 80 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 32 47 112 95 80 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 31 32 63 95 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_147 : CertP 7 [-3, -1, -1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -1, -1, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [125, 17, 0] [0, 0, 0] [31, 1, 1] [3, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 110 111 17 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 2 3 125 124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 3 124 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

theorem cert7_148 : CertP 7 [-3, -1, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -2] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -1, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -2] 3 (by decide) (by decide) [0, 0, 0] [121, 81, 0] [0, 0, 0] [31, 1, 1] [7, 0, 0] [112, 64, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 110 111 17 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 6 7 121 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowII2 hpc2 hl 127 (by decide) 17 46 63 81 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (1 : ℝ) * r5 + (-3 : ℝ) * q2

theorem cert7_149 : CertP 7 [-3, -1, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1] := by
  intro vp vm lam hvp0 hvp1 hvm0 hvm1 hA
  obtain ⟨hpc1, hpc2, h3⟩ := hA
  have hl := lam_nonneg h3 hvp0 hvm1
  rw [Fgap_masks lam hvp0 hvm0 [-3, -1, -1, -1, -1, 0, 0, 1, 1, 1, 0, -1, -1, -1] 3 (by decide) (by decide) [0, 0, 0] [121, 17, 0] [0, 0, 0] [31, 1, 1] [7, 0, 0] [112, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have r0 := rowI1 hpc1 0 127 127 (by decide) (by decide)
  have r1 := rowII2 hpc2 hl 127 (by decide) 1 110 111 17 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rowII2 hpc2 hl 127 (by decide) 1 6 7 121 120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := rowII1 hpc2 hl 127 (by decide) 15 96 111 112 31 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := rowIIIb h3 127 (by decide) 7 120 (by decide) (by decide)
  have q2 := norm_vm0 (lam := lam) hvm0
  linear_combination (2 : ℝ) * r0 + (1 : ℝ) * r1 + (1 : ℝ) * r2 + (1 : ℝ) * r3 + (1 : ℝ) * r4 + (-3 : ℝ) * q2

end FanO
