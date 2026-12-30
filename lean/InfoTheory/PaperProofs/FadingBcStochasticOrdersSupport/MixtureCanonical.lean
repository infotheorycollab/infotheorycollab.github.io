import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MixtureOutput
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MoreCapable

/-! The fixed-gain information equals actual output differential entropy
minus the standard complex noise entropy. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I]

private theorem plane_output_square (p : I → ℝ) (x : I → ℂ) (s : ℝ) (i : Fin 2) :
    Integrable (fun z => (z.2 i)^2) (tablePlaneJoint p x s) := by
  apply (integrable_map_measure (g := fun y : Fin 2 → ℝ => (y i)^2)
    (show Measurable (fun y : Fin 2 → ℝ => (y i)^2) by fun_prop).aestronglyMeasurable measurable_snd.aemeasurable).mp
  rw [show (tablePlaneJoint p x s).map Prod.snd = _ from tablePlaneJoint_snd p x s]
  apply integrable_sum_measure _ (hasSum_fintype _).summable
  intro j
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply (integrable_map_measure (g := fun z : ℝ => z^2) (by fun_prop)
    (measurable_pi_apply i).aemeasurable).mp
  unfold vectorGaussian
  rw [Measure.pi_map_eval]
  simpa using (memLp_id_gaussianReal (μ := (Real.sqrt s • planeParts (x j)) i) (v := 1/2) 2).integrable_sq

private theorem complexGainJoint_plane (ν : Measure ℂ) [IsProbabilityMeasure ν] (s : ℝ) :
    complexGainInformation ν s = jointMutualInformation (conditionalTranslate
      (ν.prod (vectorGaussian (0 : Fin 2 → ℝ) (1/2))) (fun a => Real.sqrt s • planeParts a)) := by
  haveI : IsProbabilityMeasure circularNoise := by
    unfold circularNoise
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  haveI : IsFiniteMeasure (complexGainJoint ν s) := by unfold complexGainJoint; infer_instance
  let E := (MeasurableEquiv.refl ℂ).prodCongr planeParts
  change jointInformation (complexGainJoint ν s) = _
  rw [← jointInformation_map_snd_equiv (complexGainJoint ν s) planeParts]
  change jointInformation ((complexGainJoint ν s).map E) = _
  apply congrArg jointInformation
  have hh := Measure.map_prod_map ν circularNoise measurable_id planeParts.measurable
  rw [Measure.map_id,circularNoise_plane] at hh
  unfold complexGainJoint conditionalTranslate
  rw [Measure.map_map E.measurable (by fun_prop),hh,
    Measure.map_map (by fun_prop) (measurable_id.prodMap planeParts.measurable)]
  congr 1
  funext z
  refine Prod.ext rfl ?_
  funext i
  change planeParts ((Real.sqrt s : ℂ)*z.1+z.2) i = planeParts z.2 i + Real.sqrt s * planeParts z.1 i
  fin_cases i
  · change ((Real.sqrt s : ℂ)*z.1+z.2).re = z.2.re + Real.sqrt s * z.1.re
    simp [Complex.mul_re, add_comm]
  · change ((Real.sqrt s : ℂ)*z.1+z.2).im = z.2.im + Real.sqrt s * z.1.im
    simp [Complex.mul_im, add_comm]

theorem finiteTable_gain_canonical {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp' : ∑ i, p i = 1) (x : I → ℂ) (s : ℝ) :
    complexGainInformationReal (fadingTableLaw p x) s =
      canonicalDensityEntropy volume (tablePlaneJoint p x s).snd - (Real.log Real.pi + 1) := by
  haveI := fadingTableLaw_probability hp hp' x
  let b := fun a => Real.sqrt s • planeParts a
  have hb : Measurable b := planeParts.measurable.const_smul (Real.sqrt s)
  have hv : (1/2 : ℝ≥0) ≠ 0 := by norm_num
  have ht := plane_output_square p x s
  have hk := conditionalTranslate_gaussian_kl_ne_top (fadingTableLaw p x) (1/2) hv b hb ht
  have hh := independent_shift_information_canonical (fadingTableLaw p x)
    (vectorGaussian (0 : Fin 2 → ℝ) (1/2)) b hb (varianceGaussian_coordinate_sq_integrable _)
    ht (vectorGaussian_standard_kl_ne_top _ hv) hk
  dsimp only at hh
  rw [gaussian_plane_entropy _ hv,show 2*Real.pi*((1/2 : ℝ≥0):ℝ) = Real.pi by
    push_cast;ring] at hh
  rw [complexGainInformationReal,complexGainJoint_plane]
  exact hh

open Lean in
run_cmd do
  let decl := ``finiteTable_gain_canonical
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
