import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Student
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Logistic
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FiniteMixture
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MixedHessian
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MixtureLaw
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PowerRegular
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Potential

/-- A fixed Gaussian mixture works for the entire superquadratic family. -/
theorem negative_regime :
    (∀ x, 0 < output x ∧ AnalyticAt ℝ output x) ∧
    Law potential mixture ∧ Ent.Regular volume mixture ∧
    Integrable (fun x => ‖x‖^2) mixture ∧
    Integrable (fun x => Potential.slope potential 1 x ^ 2) mixture ∧
    (∫ x, Potential.slope potential 1 x ^ 2 ∂mixture) ≤ 1 ∧
    ∀ α : ℝ, 2 < α → ∃ (U : Measure ℝ) (c : ℝ), IsProbabilityMeasure U ∧
      Law (powerV α c) U ∧
      (∀ x, 0 < dens (powerV α c) x ∧ AnalyticAt ℝ (dens (powerV α c)) x ∧
        α ≤ Potential.slope (Potential.slope (powerV α c) 1) 1 x) ∧
      (∀ k : ℕ, Integrable (fun x => |x| ^ k) U) ∧
      Integrable (fun x => Potential.slope (powerV α c) 1 x ^ 2) U ∧
      limsup (Weak.scaled mixture U) (𝓝[>] 0) = ∞ := by
  refine ⟨fun x => ⟨output_admissible.2.1 x,output_analytic x⟩,output_law,mixture_regular,
    mixture_second,output_fisher.1,output_fisher.2,?_⟩
  intro α ha
  obtain ⟨U,c,hU,h⟩ := power_exists ha
  refine ⟨U,c,hU,h,fun x => ⟨exp_pos _,power_analytic _ _ _,?_⟩,all_moments ha h,
    power_fisher ha h,power_divergence ha h⟩
  rw [scalar_hess (first_deriv α c) (second_deriv α),one_pow,mul_one]
  exact (second_compare (by linarith : 0 < α) x).2 ha.le

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.negative_regime] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
