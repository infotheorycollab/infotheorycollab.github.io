import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Discrete
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RareLimit
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.OutputMoment
import Mathlib.Probability.Distributions.Gaussian.Real
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Weak ProbabilityTheory

theorem mass_pos (ha : (volume : Measure ℝ) ≪ Q) : 0 < Q.real (Ici 0) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have hz := ha h
  simp at hz

def gaussian := gaussianReal 0 1
def mixture := (signal discrete gaussian 1).snd
instance gaussian_probability : IsProbabilityMeasure gaussian := by unfold gaussian;infer_instance
instance mixture_probability : IsProbabilityMeasure mixture := by unfold mixture;infer_instance

theorem gaussian_second : Integrable (fun x => ‖x‖^2) gaussian := by
  have h : MemLp id 2 gaussian := memLp_id_gaussianReal' _ (by norm_num)
  exact h.integrable_norm_pow (by norm_num)

theorem mixture_second : Integrable (fun x => ‖x‖^2) mixture :=
  (Ent.output_moment gaussian_second discrete_second 1).1

theorem mixture_tail : TailMass mixture := by
  have hg : 0 < gaussian.real (Ici 0) :=
    mass_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  refine ⟨gaussian.real (Ici 0)/4,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with j hj
  refine le_trans (b := gaussian.real (Ici 0) * discrete.real (Ici (radius j))) ?_ ?_
  · refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (discrete_tail hj) hg.le)
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [← rectangle,mixture,measureReal_def,measureReal_def,signal,
    Measure.snd_apply measurableSet_Ici,Measure.map_apply channel_meas
      (measurable_snd measurableSet_Ici)]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  rintro ⟨u,w⟩ ⟨hu,hw⟩
  change 0 ≤ u at hu
  change radius j ≤ w at hw
  change radius j/2 ≤ u + (1:ℝ) • w
  rw [one_smul]
  linarith [show 0 < radius j from exp_pos _]

theorem mixture_diverges {α : ℝ} (ha : 2 < α) (hq : (volume : Measure ℝ) ≪ Q)
    (hf : Integrable (fun x => exp (|x|^α/2)) Q) :
    limsup (scaled mixture Q) (𝓝[>] 0) = ∞ :=
  divergence ha mixture_tail (first_moment mixture_second).norm (mass_pos hq) hf

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.mass_pos, ``Rare.gaussian_second, ``Rare.mixture_second, ``Rare.mixture_tail, ``Rare.mixture_diverges] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
