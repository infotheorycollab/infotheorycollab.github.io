import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Curve

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

def invCurve (p : ℝ) := Function.invFunOn (mglFun p) (Icc 0 1)

def overhead (p x : ℝ) := x - invCurve p x

def binaryHull (p : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ ((fun u => (mglFun p u, mglFun p u - u)) '' Icc 0 1)

variable {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
include hp hp'

theorem entropy_interval : binaryEntropy p ∈ Ioo (0 : ℝ) 1 := by
  have h := binaryEntropy_strictMonoOn (left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1/2))
    ⟨hp.le, hp'.le⟩ hp
  have g := binaryEntropy_strictMonoOn ⟨hp.le, hp'.le⟩
    (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1/2)) hp'
  rw [Known.binaryEntropy_half] at g
  exact ⟨by simpa [binaryEntropy, negPLogP, log2] using h, g⟩

theorem inverse_curve {x : ℝ} (hx : x ∈ Icc (binaryEntropy p) 1) :
    invCurve p x ∈ Icc (0:ℝ) 1 ∧ mglFun p (invCurve p x) = x := by
  have h := intermediate_value_Icc zero_le_one (continuous_curve hp.le hp'.le)
  rw [curve_zero, curve_one] at h
  exact Function.invFunOn_pos (h hx)

theorem overhead_curve {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    overhead p (mglFun p u) = mglFun p u - u := by
  have h : invCurve p (mglFun p u) = u :=
    (increasing_curve hp hp').injOn.leftInvOn_invFunOn hu
  rw [overhead, h]

theorem decreasing_overhead :
    StrictAntiOn (overhead p) (Icc (binaryEntropy p) 1) := by
  intro x hx y hy hxy
  obtain ⟨ha, ha'⟩ := inverse_curve hp hp' hx
  obtain ⟨hb, hb'⟩ := inverse_curve hp hp' hy
  have h := (increasing_curve hp hp').lt_iff_lt ha hb
  rw [ha', hb'] at h
  have g := decreasing_cost hp hp' ha hb (h.mp hxy)
  dsimp only at g
  rw [ha', hb'] at g
  exact g

theorem convex_overhead : ConvexOn ℝ (Icc (binaryEntropy p) 1) (overhead p) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨hu, hu'⟩ := inverse_curve hp hp' hx
  obtain ⟨hv, hv'⟩ := inverse_curve hp hp' hy
  obtain ⟨hw, hw'⟩ := inverse_curve hp hp' ((convex_Icc _ _) hx hy ha hb hab)
  have h := (convexOn_mglFun hp.le hp'.le).2 hu hv ha hb hab
  rw [hu', hv'] at h
  have hh := ((increasing_curve hp hp').le_iff_le
    ((convex_Icc _ _) hu hv ha hb hab) hw).mp (h.trans_eq hw'.symm)
  simp only [overhead, smul_eq_mul] at hh ⊢
  linarith

theorem hull_criterion (x y : ℝ) :
    (∃ z ∈ binaryHull p, z.1 ≤ x ∧ z.2 ≤ y) ↔
      binaryEntropy p ≤ x ∧ overhead p (min 1 x) ≤ y := by
  have hb := (entropy_interval hp hp').2.le
  constructor
  · rintro ⟨z,hz,hx,hy⟩
    have hsub : binaryHull p ⊆ {z | z.1 ∈ Icc (binaryEntropy p) 1 ∧ overhead p z.1 ≤ z.2} := by
      apply convexHull_min _ (convex_overhead hp hp').convex_epigraph
      rintro _ ⟨u,hu,rfl⟩
      have hm := (increasing_curve hp hp').monotoneOn
      have hl := hm (left_mem_Icc.mpr zero_le_one) hu hu.1
      have hr := hm hu (right_mem_Icc.mpr zero_le_one) hu.2
      rw [curve_zero] at hl
      rw [curve_one] at hr
      exact ⟨⟨hl, hr⟩, (overhead_curve hp hp' hu).le⟩
    obtain ⟨hz', hg⟩ := hsub hz
    have hh := hz'.1.trans hx
    exact ⟨hh, ((decreasing_overhead hp hp').antitoneOn hz'
      ⟨le_min hb hh, min_le_left _ _⟩ (le_min hz'.2 hx)).trans (hg.trans hy)⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨hu, hu'⟩ := inverse_curve hp hp' (x := min 1 x) ⟨le_min hb hx, min_le_left _ _⟩
    refine ⟨(min 1 x, overhead p (min 1 x)), subset_convexHull ℝ _ ?_, min_le_right _ _, hy⟩
    exact ⟨_, hu, Prod.ext hu' (congrArg (fun t => t - invCurve p (min 1 x)) hu')⟩

theorem strict_frontier {x : ℝ} (hx : x ∈ Ioo (binaryEntropy p) 1) :
    1 < 1 + overhead p x ∧
    1 + overhead p x < 1 + binaryEntropy p * (1-x)/(1-binaryEntropy p) := by
  obtain ⟨hu,hu'⟩ := inverse_curve hp hp' (Ioo_subset_Icc_self hx)
  have hlo := (increasing_curve hp hp').lt_iff_lt (left_mem_Icc.mpr zero_le_one) hu
  have hhi := (increasing_curve hp hp').lt_iff_lt hu (right_mem_Icc.mpr zero_le_one)
  rw [curve_zero, hu'] at hlo
  rw [curve_one, hu'] at hhi
  have hc := chord hp hp' (u := invCurve p x) ⟨hlo.mp hx.1, hhi.mp hx.2⟩
  rw [hu'] at hc
  have hd := decreasing_cost hp hp' hu (right_mem_Icc.mpr zero_le_one) (hhi.mp hx.2)
  dsimp only at hd
  rw [hu', curve_one] at hd
  unfold overhead
  refine ⟨by linarith, add_lt_add_of_le_of_lt le_rfl ?_⟩
  apply (lt_div_iff₀ (sub_pos.mpr (entropy_interval hp hp').2)).2
  linarith

open Lean in
run_cmd do
  for n in #[``inverse_curve, ``overhead_curve, ``decreasing_overhead, ``convex_overhead, ``hull_criterion, ``strict_frontier] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
