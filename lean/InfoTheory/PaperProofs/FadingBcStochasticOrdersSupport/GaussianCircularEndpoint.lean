import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianGainTangent
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianPlaneEntropy
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianPlaneLaw
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.ArbitraryGaussianInput

open MeasureTheory ProbabilityTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped MeasureTheory ENNReal NNReal
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def planeParts : ℂ ≃ᵐ (Fin 2 → ℝ) :=
  Complex.measurableEquivRealProd.trans MeasurableEquiv.finTwoArrow.symm

noncomputable def circularPowerInput (P : ℝ≥0) : Measure ℂ :=
  (vectorGaussian (0 : Fin 2 → ℝ) (P/2)).map planeParts.symm

instance circularPowerInput_prob (P : ℝ≥0) : IsProbabilityMeasure (circularPowerInput P) :=
  (Measure.isProbabilityMeasure_map_iff planeParts.symm.measurable.aemeasurable).mpr inferInstance

theorem circularPowerInput_parts (P : ℝ≥0) :
    (circularPowerInput P).map planeParts = vectorGaussian (0 : Fin 2 → ℝ) (P/2) := by
  rw [circularPowerInput, Measure.map_map planeParts.measurable planeParts.symm.measurable]
  rw [show (planeParts ∘ planeParts.symm) = id from funext (fun x => planeParts.apply_symm_apply x), Measure.map_id]

theorem circularNoise_plane : circularNoise.map planeParts =
    vectorGaussian (0 : Fin 2 → ℝ) (1/2) := by
  change circularNoise.map (MeasurableEquiv.finTwoArrow.symm ∘ Complex.measurableEquivRealProd) = _
  rw [← Measure.map_map MeasurableEquiv.finTwoArrow.symm.measurable
    Complex.measurableEquivRealProd.measurable, circularNoise_map_parts]
  exact (measurePreserving_finTwoArrow halfNormal).symm.map_eq

theorem circularPowerInput_power (P : ℝ≥0) :
    (∫ x, ‖x‖^2 ∂circularPowerInput P) = (P : ℝ) := by
  have he (x : ℂ) : ‖x‖^2 = (planeParts x 0)^2 + (planeParts x 1)^2 := by
    change ‖x‖^2 = x.re^2 + x.im^2
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp_rw [he]
  rw [← integral_map planeParts.measurable.aemeasurable
    (show Measurable (fun z : Fin 2 → ℝ => (z 0)^2+(z 1)^2) by fun_prop).aestronglyMeasurable,
    circularPowerInput_parts, integral_add (varianceGaussian_coordinate_sq_integrable _ 0)
      (varianceGaussian_coordinate_sq_integrable _ 1),
    vectorGaussian_coordinate_sq_integral, vectorGaussian_coordinate_sq_integral]
  push_cast
  ring

theorem circularPowerInput_information (P : ℝ≥0) (s : ℝ) :
    complexGainInformation (circularPowerInput P) s =
      ENNReal.ofReal (Real.log (1 + max s 0 * (P : ℝ))) := by
  let μ := circularPowerInput P
  let b := fun x : ℂ => Real.sqrt s • planeParts x
  have hb : Measurable b := planeParts.measurable.const_smul (Real.sqrt s)
  let u : ℝ≥0 := ⟨(Real.sqrt s)^2,sq_nonneg _⟩ * (P/2)
  have hsig : μ.map b = vectorGaussian (0 : Fin 2 → ℝ) u := by
    change μ.map ((fun z : Fin 2 → ℝ => Real.sqrt s • z) ∘ planeParts) = _
    rw [← Measure.map_map (by fun_prop) planeParts.measurable]
    rw [show μ.map planeParts = _ from circularPowerInput_parts P, gaussian_plane_scale]
  let ν := vectorGaussian (0 : Fin 2 → ℝ) (1/2)
  let T := conditionalTranslate (μ.prod ν) b
  have hout : T.snd = vectorGaussian (0 : Fin 2 → ℝ) (u+1/2) := by
    have hh := Measure.map_prod_map μ ν hb measurable_id
    rw [hsig, Measure.map_id] at hh
    unfold T conditionalTranslate
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop),
      ← gaussian_plane_sum]
    change _ = ((vectorGaussian (0 : Fin 2 → ℝ) u).prod ν).map (fun p => p.1+p.2)
    rw [hh, Measure.map_map (by fun_prop) (hb.prodMap measurable_id)]
    congr 1
    funext z
    exact add_comm _ _
  haveI : IsProbabilityMeasure circularNoise := by
    unfold circularNoise
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  haveI : IsFiniteMeasure (complexGainJoint μ s) := by unfold complexGainJoint; infer_instance
  let E := (MeasurableEquiv.refl ℂ).prodCongr planeParts
  have he : (complexGainJoint μ s).map E = T := by
    have hh := Measure.map_prod_map μ circularNoise measurable_id planeParts.measurable
    rw [Measure.map_id, circularNoise_plane] at hh
    unfold complexGainJoint T conditionalTranslate ν
    rw [Measure.map_map E.measurable (by fun_prop), hh,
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
  change jointInformation (complexGainJoint μ s) = _
  rw [← jointInformation_map_snd_equiv (complexGainJoint μ s) planeParts]
  change jointInformation ((complexGainJoint μ s).map E) = _
  rw [he]
  change jointMutualInformation T = _
  have hmi := gaussian_plane_shift_information μ (1/2) (u+1/2) (by norm_num)
    (by positivity) b hb hout
  calc
    _ = ENNReal.ofReal (Real.log ((u+1/2 : ℝ≥0) : ℝ) - Real.log ((1/2 : ℝ≥0) : ℝ)) := hmi
    _ = _ := by
      congr 1
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      have hu : (u : ℝ) = (Real.sqrt s)^2 * ((P : ℝ) / 2) := by
        unfold u
        push_cast
        <;> rfl
      push_cast
      rw [hu, Real.sq_sqrt']
      ring

/-- The diagonal joint law measures total input information. For the
endpoint rate polygon the actual auxiliary is constant. -/
theorem circularPowerInput_coherent (P : ℝ≥0) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hm : Integrable id (μ.map (fun h : ℂ => ‖h‖^2))) :
    fadingAuxiliaryInformation μ ((circularPowerInput P).map (fun x => (x,x))) =
      ENNReal.ofReal (∫ s, Real.log (1+s*(P : ℝ)) ∂μ.map (fun h : ℂ => ‖h‖^2)) := by
  let ρ := μ.map (fun h : ℂ => ‖h‖^2)
  have hg : Measurable (fun h : ℂ => ‖h‖^2) := by fun_prop
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hs : ∀ᵐ s ∂ρ, 0 ≤ s :=
    (ae_map_iff hg.aemeasurable measurableSet_Ici).mpr (.of_forall fun h => sq_nonneg ‖h‖)
  have hmeas : Measurable (complexGainInformation (circularPowerInput P)) := by
    rw [funext (circularPowerInput_information P)]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_log.comp (by fun_prop))
  have hn : 0 ≤ᵐ[ρ] (fun s => Real.log (1+s*(P : ℝ))) :=
    hs.mono fun _ h => Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg h P.property))
  rw [fadingInputInformation_eq_lintegral μ _ hmeas]
  refine Eq.trans ?_ (ofReal_integral_eq_lintegral_ofReal (gaussian_gain_log_integrable ρ hm hs P.property) hn).symm
  apply lintegral_congr_ae
  filter_upwards [hs] with s h
  rw [circularPowerInput_information, max_eq_left h]
  rfl

open Lean in
run_cmd do
  for decl in [``planeParts, ``circularPowerInput, ``circularPowerInput_prob, ``circularPowerInput_parts,
      ``circularNoise_plane, ``circularPowerInput_power, ``circularPowerInput_information,
      ``circularPowerInput_coherent] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
