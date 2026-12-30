import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TranslateSlope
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

variable {f : E → ℝ} {A : E →L[ℝ] E} (P : Measure E) [IsProbabilityMeasure P]

theorem admissible_conv (h : Admissible A f) (hf : Bounded f)
    (hd : Bounded (fderiv ℝ f)) (hh : Bounded (fderiv ℝ (fderiv ℝ f))) :
    Admissible A (conv P f) := by
  refine ⟨conv_smooth P h.1 hf hd hh,?_,?_⟩
  · intro x
    apply (integral_pos_iff_support_of_nonneg (fun y => (h.2.1 (x-y)).le) (hf.int P x)).mpr
    rw [show Function.support (fun y => f (x-y)) = Set.univ from
      Set.eq_univ_of_forall fun _ => (h.2.1 _).ne',measure_univ]
    exact zero_lt_one
  intro x v b
  obtain ⟨hs,hu⟩ := bounded_slope_deriv h.1 hh v
  have h₁ := bounded_slope hd v
  have h₂ := bounded_slope hu v
  rw [testCurvature,conv_slope P hf (h.1.differentiable (by norm_num)) hd,
    conv_slope P h₁ hs hu]
  unfold conv
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add' (h₂.int P x) ((h₁.int P x).const_mul _),
    ← integral_add ((h₂.int P x).add ((h₁.int P x).const_mul _)) ((hf.int P x).const_mul _)]
  exact integral_nonneg fun y => h.2.2 (x-y) v b

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.admissible_conv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
