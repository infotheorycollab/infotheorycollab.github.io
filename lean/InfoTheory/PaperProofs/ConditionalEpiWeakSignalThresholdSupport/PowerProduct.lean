import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PowerMoment
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PowerTest
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Perturb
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
variable {P} {C : E →L[ℝ] E} {φ : E → E} {B D H ε : ℝ}

variable {p : ℝ}

theorem probe_power (h : Integrable (fun w => ‖w‖^2) P) (hp : 1 ≤ p) (he : 0 ≤ ε)
    (hb : ∀ z, ‖φ z‖ ≤ B) (x : E × E) :
    |probe P R ε φ x|^p ≤ (ε*B)^p * powerCost P p x.1 := by
  have hB := (norm_nonneg _).trans (hb 0)
  have hu : |probe P R ε φ x| ≤ ε*B*‖psi P R x.1‖ := by
    unfold probe
    rw [abs_mul,abs_of_nonneg he,← Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))) he
  refine (Real.rpow_le_rpow (abs_nonneg _) hu (by linarith : 0 ≤ p)).trans ?_
  rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (psi_power hp h _) (by positivity)

theorem power_information (M : Measure (E × E)) [IsProbabilityMeasure M] (hf : M.fst = P)
    (hp : 1 ≤ p) (hp' : p ≤ 3) (hr : 0 ≤ R) (he : 0 ≤ ε) (hs : 2*ε*R*B ≤ 1)
    (hφ : Measurable φ) (hb : ∀ z, ‖φ z‖ ≤ B)
    (h : Integrable (fun w => ‖w‖^2) P) (hm : Integrable (fun w => ‖w‖^p) P)
    (hc : Moments P C) :
    ENNReal.ofReal ((∫ x, probe P R ε φ x ∂M) -
      ε^2/2 * (∫ z, energy C φ z ∂M.snd) -
      exp 1/6 * ((ε*B)^p * (2:ℝ)^p * moment P p)) ≤ pairInfo M := by
  rw [pairInfo,hf]
  have hi := ((power_integrable hm).comp_fst M.snd).const_mul ((ε*B)^p)
  have hB := (norm_nonneg _).trans (hb 0)
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (power_test hp' (probe_meas P hφ) (fun x => (probe_bound P hr he hb x).trans hs)
      (probe_centered P M.snd hr he hφ hb) hi (probe_power h hp he hb))
  rw [integral_const_mul,integral_fun_fst]
  have hq : M.snd.real Set.univ = 1 := by simp
  rw [hq,one_smul]
  have hv := probe_cost P M.snd hr he hφ hb h C hc.project
  have hl := mul_le_mul_of_nonneg_left (power_average hp h hm)
    (by positivity : 0 ≤ exp 1 * (ε*B)^p)
  unfold energy
  linarith only [hv,hl]

end Weak

open Lean in
run_cmd do
  for n in #[``Weak.probe_power, ``Weak.power_information] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
