import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.NormalLaw
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntireKernel
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.NoiseDensity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Potential Weak

def output := conv discrete normal
def potential (x : ℝ) := -log (output x)

theorem output_admissible : Admissible precision output :=
  gaussian_conv normalizer discrete zero_lt_one precision_bound precision_symm

theorem output_analytic (x : ℝ) : AnalyticAt ℝ output x := by
  let F (z : ℂ) := ∫ t, kernel z t ∂discrete
  have hd : Differentiable ℂ F := kernel_diff (first_moment discrete_second).norm
  have he : output = fun y : ℝ => (√(2 * π))⁻¹ * (F y).re := by
    funext y
    have ha (t : ℝ) : kernel y t = (exp (-(y-t)^2/2) : ℂ) := by
      rw [kernel,Complex.ofReal_exp]
      push_cast
      rfl
    unfold output conv F
    simp_rw [ha]
    rw [integral_complex_ofReal,Complex.ofReal_re,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [normal_pdf,ProbabilityTheory.gaussianPDFReal] <;> ring_nf <;> simp
  rw [he]
  exact analyticAt_const.mul (hd.analyticAt (x:ℂ)).re_ofReal

theorem output_law : Law potential mixture := by
  have hp := from_density output_admissible (fun x => by rw [precision_eq];positivity)
  refine ⟨hp.1,?_⟩
  have he : dens potential = output := by
    ext x
    rw [dens,potential,neg_neg,exp_log (output_admissible.2.1 x)]
  rw [he]
  exact noisy_density (g := normal) (gauss_bounded normalizer zero_lt_one
    precision_bound precision_symm).1 (fun _ => (exp_pos _).le) normal_law.density discrete

theorem output_fisher : Integrable (fun x => Potential.slope potential 1 x ^ 2) mixture ∧
    (∫ x, Potential.slope potential 1 x ^ 2 ∂mixture) ≤ 1 := by
  have hu : Upper potential precision :=
    (from_density output_admissible (fun x => by rw [precision_eq];positivity)).2
  have hd := output_law.directional (hu 1).1 (hu 1).2
  exact ⟨hd.2.1,hd.2.2.2.2.2.trans (by simp [precision])⟩

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.output_admissible, ``Rare.output_analytic, ``Rare.output_law, ``Rare.output_fisher] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
