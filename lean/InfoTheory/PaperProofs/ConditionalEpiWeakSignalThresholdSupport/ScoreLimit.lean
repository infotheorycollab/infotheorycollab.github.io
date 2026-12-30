import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ScoreApprox
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialScore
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

theorem bilinear_limit (C : E →L[ℝ] E) {b : E → E}
    (hi : Integrable (fun x => ‖b x‖^2) Q) {F G : ℕ → E → E}
    (hf : ∀ n, Continuous (F n)) (hg : ∀ n, Continuous (G n))
    (hu : ∀ n x, ‖F n x‖ ≤ ‖b x‖ + 1) (hv : ∀ n x, ‖G n x‖ ≤ ‖b x‖ + 1)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (b x)))
    (hk : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (b x))) :
    Tendsto (fun n => ∫ x, ⟪C (F n x),G n x⟫ ∂Q) atTop
      (𝓝 (∫ x, ⟪C (b x),b x⟫ ∂Q)) := by
  have hm : Integrable (fun x => ‖C‖ * (2 * ‖b x‖^2 + 2)) Q :=
    ((hi.const_mul 2).add (integrable_const 2)).const_mul _
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((C.continuous.comp (hf n)).inner (hg n)).aestronglyMeasurable) hm ?_
    (Eventually.of_forall fun x => ((C.continuous.tendsto _).comp (hl x)).inner (hk x))
  intro n
  filter_upwards with x
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul ((C.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hu n x) (norm_nonneg _))) (hv n x) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖b x‖-1)]) (norm_nonneg _)

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.bilinear_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
