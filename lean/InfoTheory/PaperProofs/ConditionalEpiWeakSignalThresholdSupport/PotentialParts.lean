import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialEnergy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped ContDiff RealInnerProductSpace
namespace Potential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
  {V : E → ℝ} {v : E}

/-- Both moments are obtained using the same integration by parts
formula. Neither step assumes moments of the observation itself. -/
theorem Law.directional (h : Law V Q) {L : ℝ} (hl : 0 ≤ L)
    (hu : ∀ x, slope (slope V v) v x ≤ L) :
    Integrable (slope V v) Q ∧ Integrable (fun x => slope V v x ^ 2) Q ∧
    Integrable (slope (slope V v) v) Q ∧ (∫ x, slope V v x ∂Q) = 0 ∧
    (∫ x, slope (slope V v) v x ∂Q) = (∫ x, slope V v x ^ 2 ∂Q) ∧
    (∫ x, slope V v x ^ 2 ∂Q) ≤ L := by
  obtain ⟨hs,hd⟩ := h.square_bound hl hu
  have hi : Integrable (slope V v) Q := by
    refine (hs.add (integrable_const 1)).mono'
      (h.slope_smooth v).continuous.aestronglyMeasurable ?_
    filter_upwards with x
    change ‖slope V v x‖ ≤ slope V v x ^ 2 + 1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (slope V v x + 1)],
      by nlinarith [sq_nonneg (slope V v x - 1)]⟩
  have he := h.parts ((h.slope_smooth v).differentiable (by simp)) hi hd
    (by simpa only [sq] using hs)
  simp only [← sq] at he
  refine ⟨hi,hs,hd,?_,he,?_⟩
  · have hz : slope (fun _ : E => (1:ℝ)) v = 0 := by ext; simp [slope]
    have hp := h.parts (g := fun _ : E => (1:ℝ)) (v := v) (differentiable_const _)
      (integrable_const _) (by rw [hz]; exact integrable_zero _ _ _) (by simpa using hi)
    simpa [hz] using hp.symm
  rw [← he]
  simpa using integral_mono hd (integrable_const L) hu

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.Law.directional] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
