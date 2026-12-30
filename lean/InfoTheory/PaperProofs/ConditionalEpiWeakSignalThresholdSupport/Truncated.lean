import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Variational
import Mathlib.MeasureTheory.Function.L2Space
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Weak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (P : Measure E) [IsProbabilityMeasure P] {R : ℝ}

def clip (R : ℝ) (w : E) := if ‖w‖ ≤ R then w else 0

def psi (R : ℝ) (w : E) := clip R w - ∫ y, clip R y ∂P

theorem measurable_clip : Measurable (clip R : E → E) :=
  Measurable.ite (measurableSet_le measurable_id.norm measurable_const) measurable_id measurable_const

theorem clip_bound (hr : 0 ≤ R) (w : E) : ‖clip R w‖ ≤ R := by
  unfold clip
  split
  · assumption
  simpa using hr

theorem clip_integrable (hr : 0 ≤ R) : Integrable (clip R) P :=
  (integrable_const R).mono' measurable_clip.aestronglyMeasurable
    (Eventually.of_forall (clip_bound hr))

theorem mean_bound (hr : 0 ≤ R) : ‖∫ y, clip R y ∂P‖ ≤ R := by
  simpa using norm_integral_le_of_norm_le (μ := P) (f := clip R)
    (integrable_const R) (Eventually.of_forall (clip_bound hr))

theorem psi_bound (hr : 0 ≤ R) (w : E) : ‖psi P R w‖ ≤ 2*R :=
  (norm_sub_le (clip R w) (∫ y, clip R y ∂P)).trans (by linarith [clip_bound hr w,mean_bound P hr])

theorem measurable_psi : Measurable (psi P R) :=
  measurable_clip.sub measurable_const

theorem psi_integrable (hr : 0 ≤ R) : Integrable (psi P R) P :=
  (clip_integrable P hr).sub (integrable_const _)

theorem psi_centered (hr : 0 ≤ R) : (∫ w, psi P R w ∂P) = 0 := by
  unfold psi
  rw [integral_sub (clip_integrable P hr) (integrable_const _)]
  simp

theorem projected (hr : 0 ≤ R) (v : E) : (∫ w, ⟪v, psi P R w⟫ ∂P) = 0 := by
  rw [integral_inner (psi_integrable P hr),psi_centered P hr,inner_zero_right]

theorem proj_bound (hr : 0 ≤ R) (v w : E) : ‖⟪v, psi P R w⟫‖ ≤ ‖v‖ * (2*R) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (psi_bound P hr w) (norm_nonneg _))

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.measurable_clip, ``Weak.clip_bound, ``Weak.clip_integrable, ``Weak.mean_bound, ``Weak.psi_bound, ``Weak.measurable_psi, ``Weak.psi_integrable, ``Weak.psi_centered, ``Weak.projected, ``Weak.proj_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
