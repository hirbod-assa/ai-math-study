/-
eq:layer:main. For an S-shaped distortion and two agents, each allocation
cost is bounded below by the layer convolution; the reverse bound holds
on atomless spaces. This file checks the finite bottom-layer peeling
argument used for the lower bound. A record (m,w) has shifted mass m and
base tail w. Valid lists the inequalities on these data in the written
proof, with the highest level first. The increment quasi-concavity
lemma is an explicit hypothesis. Rounding, atomless realisation, and
the grid and general-payoff limits are outside the file.
-/
import Mathlib
namespace EqLayerMain

def increment (h : ℝ → ℝ) (m w : ℝ) : ℝ := h (w+m) - h w

def mass (levels : List (ℝ × ℝ)) : ℝ := (levels.map Prod.fst).sum

def incrementCost (h : ℝ → ℝ) (levels : List (ℝ × ℝ)) : ℝ :=
  (levels.map (fun x => increment h x.1 x.2)).sum

def Valid (a : ℝ) (s : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | (m,w) :: tail => 0 ≤ m ∧ s ≤ w ∧ w ≤ a ∧ Valid a (s+m) tail

def QConcaveIncrements (h : ℝ → ℝ) : Prop :=
  ∀ m l w r : ℝ, 0 ≤ m → 0 ≤ l → l ≤ w → w ≤ r → r+m ≤ 1 →
    min (increment h m l) (increment h m r) ≤ increment h m w

private theorem mass_nonneg {a s : ℝ} {levels : List (ℝ × ℝ)}
    (hv : Valid a s levels) : 0 ≤ mass levels := by
  induction levels generalizing s with
  | nil => simp [mass]
  | cons p tail ih =>
    obtain ⟨m,w⟩ := p
    have hh := hv.1
    have ht := ih hv.2.2.2
    exact add_nonneg hh ht

theorem peel_bound (h : ℝ → ℝ) (hqc : QConcaveIncrements h)
    (a s l r : ℝ) (levels : List (ℝ × ℝ))
    (hl : 0 ≤ l) (hls : l ≤ s) (hr : a ≤ r) (ha : 0 ≤ a)
    (hs : l+r=a+s) (hv : Valid a s levels) (htot : a+s+mass levels ≤ 1) :
    ∃ L R : ℝ, 0 ≤ L ∧ 0 ≤ R ∧ L+R = a+s+mass levels ∧
      h L+h R ≤ h l+h r+incrementCost h levels := by
  induction levels generalizing s l r with
  | nil =>
    exact ⟨l,r,hl,ha.trans hr,by simpa [mass] using hs,by simp [incrementCost]⟩
  | cons p tail ih =>
    obtain ⟨m,w⟩ := p
    obtain ⟨hm,hsw,hwa,hvalid⟩ := hv
    have hmass : mass ((m,w)::tail) = m + mass tail := rfl
    have hcost : incrementCost h ((m,w)::tail) =
        increment h m w + incrementCost h tail := rfl
    have htail0 := mass_nonneg hvalid
    have hroom : r + m ≤ 1 := by rw [hmass] at htot; linarith
    have hqc' := hqc m l w r hm hl (hls.trans hsw) (hwa.trans hr) hroom
    have ht : a+(s+m)+mass tail ≤ 1 := by rw [hmass] at htot; linarith
    rcases le_total (increment h m l) (increment h m r) with hcmp | hcmp
    · rw [min_eq_left hcmp] at hqc'
      obtain ⟨L,R,hL,hR,hsum,hval⟩ :=
        ih (s+m) (l+m) r (by linarith) (by linarith) hr (by linarith) hvalid ht
      refine ⟨L,R,hL,hR,by rw [hmass]; linarith,?_⟩
      rw [hcost]
      unfold increment at hqc' ⊢
      linarith
    · rw [min_eq_right hcmp] at hqc'
      obtain ⟨L,R,hL,hR,hsum,hval⟩ :=
        ih (s+m) l (r+m) hl (by linarith) (by linarith) (by linarith) hvalid ht
      refine ⟨L,R,hL,hR,by rw [hmass]; linarith,?_⟩
      rw [hcost]
      unfold increment at hqc' ⊢
      linarith

theorem bottom_layer (h g : ℝ → ℝ) (h0 : h 0 = 0)
    (hqc : QConcaveIncrements h)
    (hconv : ∀ l r, 0 ≤ l → 0 ≤ r → l+r ≤ 1 → g (l+r) ≤ h l+h r)
    (a : ℝ) (levels : List (ℝ × ℝ)) (ha : 0 ≤ a)
    (hv : Valid a 0 levels) (htot : a+mass levels ≤ 1) :
    g (a+mass levels) ≤ h a+incrementCost h levels := by
  obtain ⟨L,R,hL,hR,hs,hc⟩ := peel_bound h hqc a 0 0 a levels
    le_rfl le_rfl le_rfl ha (by ring) hv (by simpa using htot)
  simp only [add_zero] at hs
  rw [← hs]
  exact (hconv L R hL hR (hs ▸ htot)).trans (by simpa only [h0,zero_add] using hc)

#print axioms peel_bound
#print axioms bottom_layer
end EqLayerMain
