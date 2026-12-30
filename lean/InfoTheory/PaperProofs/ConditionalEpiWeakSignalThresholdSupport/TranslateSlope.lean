import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TranslateBounds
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

variable {f : E → ℝ} (P : Measure E) [IsProbabilityMeasure P]

theorem conv_slope (hf : Bounded f) (hd : Differentiable ℝ f)
    (hb : Bounded (fderiv ℝ f)) (v : E) :
    slope (conv P f) v = conv P (slope f v) := by
  ext x
  rw [slope,(hf.conv_deriv P hd hb x).fderiv,conv,
    ContinuousLinearMap.integral_apply (hb.int P x)]
  rfl

theorem bounded_slope (hb : Bounded (fderiv ℝ f)) (v : E) : Bounded (slope f v) := by
  obtain ⟨B,hu⟩ := hb.2
  exact ⟨hb.1.clm_apply continuous_const,B*‖v‖,fun x =>
    ((fderiv ℝ f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hu x) (norm_nonneg _))⟩

theorem bounded_slope_deriv (h : ContDiff ℝ 2 f)
    (hh : Bounded (fderiv ℝ (fderiv ℝ f))) (v : E) :
    Differentiable ℝ (slope f v) ∧ Bounded (fderiv ℝ (slope f v)) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have hs : ContDiff ℝ 1 (slope f v) := hd.clm_apply contDiff_const
  obtain ⟨B,hb⟩ := hh.2
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  refine ⟨hs.differentiable (by simp),hs.continuous_fderiv (by simp),‖L‖*B,fun x => ?_⟩
  have he := L.hasFDerivAt.comp x ((hd.differentiable (by simp)) x).hasFDerivAt
  change ‖fderiv ℝ (L ∘ fderiv ℝ f) x‖ ≤ _
  rw [he.fderiv]
  exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.conv_slope, ``Potential.bounded_slope, ``Potential.bounded_slope_deriv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
