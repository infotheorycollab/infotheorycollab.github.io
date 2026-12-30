import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.JointHessian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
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

theorem Law.mixed_eq (h : Law V Q) (v w x : E) :
    slope (slope V v) w x = fderiv ℝ (fderiv ℝ V) x w v := by
  have hd : ContDiff ℝ 1 (fderiv ℝ V) := h.smooth.fderiv_right (by norm_num)
  have hf := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
    ((hd.differentiable (by simp)) x).hasFDerivAt
  exact (congrArg (fun A : E →L[ℝ] ℝ => A w) hf.fderiv).trans rfl

theorem Law.mixed (h : Law V Q) {A : E →L[ℝ] E} (ha : Upper V A) (v w : E) :
    Integrable (slope (slope V v) w) Q ∧
    Integrable (fun x => slope V v x * slope V w x) Q ∧
    (∫ x, slope (slope V v) w x ∂Q) = ∫ x, slope V v x * slope V w x ∂Q := by
  have hd := fun a => h.directional (ha a).1 (ha a).2
  have hi := fun a => (hd a).2.2.1
  have hm : Integrable (slope (slope V v) w) Q := by
    refine ((((hi (v+w)).sub (hi v)).sub (hi w)).div_const 2).congr
      (Eventually.of_forall fun x => ?_)
    have hs := (h.smooth.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    simp only [Pi.sub_apply,h.mixed_eq,map_add,ContinuousLinearMap.add_apply,hs v w]
    ring
  have hp : Integrable (fun x => slope V v x * slope V w x) Q :=
    ((hd v).2.1.add (hd w).2.1).mono'
      ((h.slope_smooth v).continuous.mul (h.slope_smooth w).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => CR.young _ _)
  exact ⟨hm,hp,h.parts ((h.slope_smooth v).differentiable (by simp)) (hd v).1 hm hp⟩

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.Law.mixed_eq, ``Potential.Law.mixed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
