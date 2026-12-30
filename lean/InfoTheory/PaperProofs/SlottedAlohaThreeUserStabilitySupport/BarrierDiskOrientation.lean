import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue
import Lean.Util.CollectAxioms

/-! The real and upper sections of a conjugation-equivariant disk
chart are determined by injectivity and a single orientation test. -/

open Complex Metric Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem barrier_disk_real_image_iff {f : ℂ → ℂ}
    (hinj : InjOn f (closedBall 0 1))
    (heq : ∀ z ∈ closedBall (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (f z).im = 0 ↔ z.im = 0 := by
  have hstar : starRingEnd ℂ z ∈ closedBall (0 : ℂ) 1 := by
    simpa only [mem_closedBall_zero_iff,Complex.norm_conj] using hz
  constructor
  · intro h
    have hf : starRingEnd ℂ (f z) = f z := by
      apply Complex.ext <;> simp [h]
    have hZ := hinj hstar hz ((heq z hz).trans hf)
    have him := congrArg Complex.im hZ
    simp only [Complex.conj_im] at him
    linarith only [him]
  · intro h
    have hi : starRingEnd ℂ z = z := by
      apply Complex.ext <;> simp [h]
    have he := heq z hz
    rw [hi] at he
    have him := congrArg Complex.im he
    simp only [Complex.conj_im] at him
    linarith only [him]

theorem barrier_closed_disk_upper_orientation {f : ℂ → ℂ}
    (hcont : ContinuousOn f (closedBall 0 1))
    (hinj : InjOn f (closedBall 0 1))
    (heq : ∀ z ∈ closedBall (0 : ℂ) 1, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ closedBall 0 1) (hy₀ : 0 < z₀.im) (hF₀ : 0 < (f z₀).im) :
    ∀ z ∈ closedBall (0 : ℂ) 1, 0 < z.im ↔ 0 < (f z).im := by
  let U := closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im}
  have hU : Convex ℝ U :=
    (convex_closedBall (0 : ℂ) 1).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)
  have hV : IsPreconnected ((fun z => (f z).im) '' U) :=
    hU.isPreconnected.image _ (Complex.continuous_im.comp_continuousOn
      (hcont.mono inter_subset_left))
  have hpos (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (hi : 0 < z.im) :
      0 < (f z).im := by
    by_contra! hn
    have hzero : (0 : ℝ) ∈ (fun z => (f z).im) '' U := hV.ordConnected.out
      ⟨z,⟨hz,hi⟩,rfl⟩ ⟨z₀,⟨hz₀,hy₀⟩,rfl⟩ ⟨hn,hF₀.le⟩
    obtain ⟨w,hw,hwf⟩ := hzero
    exact hw.2.ne' ((barrier_disk_real_image_iff hinj heq hw.1).mp hwf)
  intro z hz
  refine ⟨hpos z hz, ?_⟩
  intro hf
  by_contra! hz'
  have hn : z.im ≠ 0 := fun h => hf.ne' ((barrier_disk_real_image_iff hinj heq hz).mpr h)
  have hstar : starRingEnd ℂ z ∈ closedBall (0 : ℂ) 1 := by
    simpa only [mem_closedBall_zero_iff,Complex.norm_conj] using hz
  have hneg : 0 < (starRingEnd ℂ z).im := by
    rw [Complex.conj_im]
    exact neg_pos.mpr (lt_of_le_of_ne hz' hn)
  have hh := hpos _ hstar hneg
  rw [heq z hz,Complex.conj_im] at hh
  linarith only [hf,hh]

open Lean Elab Command in
run_cmd do
  for n in [``barrier_disk_real_image_iff, ``barrier_closed_disk_upper_orientation] do
    let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless axioms.isEmpty do
      throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
