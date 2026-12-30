import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.DensityTest
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : E → F} (P : Measure E) [IsProbabilityMeasure P]

def Bounded (f : E → F) := Continuous f ∧ ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B

def conv (P : Measure E) (f : E → F) (x : E) := ∫ y, f (x-y) ∂P

theorem Bounded.int (hf : Bounded f) (x : E) : Integrable (fun y => f (x-y)) P := by
  obtain ⟨B,hb⟩ := hf.2
  exact (integrable_const B).mono' (hf.1.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => hb _)

theorem Bounded.conv_cont (hf : Bounded f) : Continuous (conv P f) := by
  obtain ⟨B,hb⟩ := hf.2
  exact continuous_of_dominated (F := fun x y => f (x-y)) (fun x => (hf.int P x).1)
    (fun x => Eventually.of_forall fun _ => hb _) (integrable_const B)
    (Eventually.of_forall fun _ => hf.1.comp (continuous_id.sub continuous_const))

theorem Bounded.conv_deriv (hf : Bounded f) (hd : Differentiable ℝ f)
    (hb : Bounded (fderiv ℝ f)) (x : E) :
    HasFDerivAt (conv P f) (conv P (fderiv ℝ f) x) x := by
  obtain ⟨B,hu⟩ := hb.2
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y => f (x-y)) (F' := fun x y => fderiv ℝ f (x-y)) univ_mem
    (Eventually.of_forall fun z => (hf.int P z).1) (hf.int P x) (hb.int P x).1
    (Eventually.of_forall fun _ _ _ => hu _) (integrable_const B) ?_
  filter_upwards with y z _
  simpa [Function.comp_def] using
    (hd (z-y)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y)

theorem conv_smooth (h : ContDiff ℝ 2 f) (hf : Bounded f) (hd : Bounded (fderiv ℝ f))
    (hh : Bounded (fderiv ℝ (fderiv ℝ f))) : ContDiff ℝ 2 (conv P f) := by
  have ht := h.differentiable (by norm_num)
  have hu := (show ContDiff ℝ 1 (fderiv ℝ f) from h.fderiv_right
    (by norm_num)).differentiable (by simp)
  have he := hf.conv_deriv P ht hd
  have hk := hd.conv_deriv P hu hh
  rw [show (2 : ℕ∞ω) = 1+1 by norm_num,contDiff_succ_iff_fderiv]
  refine ⟨fun x => (he x).differentiableAt, by simp,?_⟩
  rw [show fderiv ℝ (conv P f) = _ from funext fun x => (he x).fderiv,
    show (1 : ℕ∞ω) = 0+1 by simp,contDiff_succ_iff_fderiv]
  refine ⟨fun x => (hk x).differentiableAt, by simp,?_⟩
  rw [show fderiv ℝ (conv P (fderiv ℝ f)) = _ from funext fun x => (hk x).fderiv,
    contDiff_zero]
  exact hh.conv_cont P

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.Bounded.int, ``Potential.Bounded.conv_cont, ``Potential.Bounded.conv_deriv, ``Potential.conv_smooth] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
