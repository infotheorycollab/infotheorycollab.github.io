import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RareSignal
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialRatio
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianSmooth
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.NoiseIdentity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Potential ProbabilityTheory

def precision := ContinuousLinearMap.id ℝ ℝ
def normalizer := log (√(2 * π))
def normal := dens (gaussV precision normalizer)

theorem precision_eq (x : ℝ) : quad precision x = x^2 := by simp [quad,precision,sq]
theorem precision_symm (x y : ℝ) : form precision x y = form precision y x := by
  exact real_inner_comm y x

theorem precision_bound (x : ℝ) : 1 * ‖x‖^2 ≤ quad precision x := by
  simp [precision_eq,Real.norm_eq_abs]

theorem normal_pdf (x : ℝ) : normal x = gaussianPDFReal 0 1 x := by
  change exp (-(normalizer + 1/2 * quad precision x)) = _
  rw [neg_add,exp_add,normalizer,exp_neg,exp_log (by positivity),precision_eq]
  simp [gaussianPDFReal]
  <;> ring_nf <;> simp

theorem normal_law : Law (gaussV precision normalizer) gaussian := by
  constructor
  · exact contDiff_const.add (contDiff_const.mul ((form precision).contDiff.clm_apply contDiff_id))
  rw [gaussian,gaussianReal_of_var_ne_zero _ one_ne_zero]
  congr 1
  funext x
  exact congrArg ENNReal.ofReal (normal_pdf x).symm

theorem mixture_regular : Ent.Regular volume mixture := by
  have h : Ent.Regular volume gaussian := by
    obtain ⟨ha,hb,hc⟩ := normal_law.reference
    refine ⟨ha,?_⟩
    refine ((integrable_const normalizer).add (gaussian_second.const_mul (1/2:ℝ))).neg.congr ?_
    filter_upwards [ha.ae_le (neg_llr hb),ha.ae_le hc] with x hx hy
    rw [← hx]
    change -(normalizer + 1/2 * ‖x‖^2) = -llr volume gaussian x
    rw [hy]
    change _ = -(normalizer + 1/2 * quad precision x)
    simp [precision_eq,Real.norm_eq_abs]
  exact (Ent.noise_identity h gaussian_second discrete_second 1).1

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.precision_eq, ``Rare.precision_symm, ``Rare.precision_bound, ``Rare.normal_pdf, ``Rare.normal_law, ``Rare.mixture_regular] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
