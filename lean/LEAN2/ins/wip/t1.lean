import Mathlib
open Set Filter Topology
example (s0 a x : ℝ) (hx : x ∈ Ioo s0 a) : AccPt x (𝓟 (Ioo s0 a)) := by
  rw [accPt_principal_iff_nhdsWithin]
  have h : Ioo s0 a ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have : 𝓝[Ioo s0 a \ {x}] x = 𝓝[≠] x := by
    rw [diff_eq_compl_inter, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds h)]
    rfl
  rw [this]; infer_instance
