import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianDeterminant
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalInformation

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "Plane" => Matrix (Fin 2) (Fin 2) ℝ

/-- Transfer a fixed-gain determinant formula through the coherent receiver
kernel. No density assumption on the fading law or the auxiliary is used. -/
theorem gaussian_coherent_average {U : Type*} [MeasurableSpace U]
    [MeasurableSpace.CountableOrCountablyGenerated ℂ (U × ℂ)]
    (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hm : Integrable id (μ.map (fun h : ℂ => ‖h‖^2)))
    (ρ : Measure (U × ℂ)) [IsProbabilityMeasure ρ]
    (A B : Plane) (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A-B).PosSemidef)
    (hf : ∀ s : ℝ, 0 ≤ s → jointInformation (fixedGainJointKernel ρ (Real.sqrt s : ℂ)) =
      ENNReal.ofReal ((Real.log (1+s • A).det - Real.log (1+s • B).det) / 2)) :
    fadingAuxiliaryInformation μ ρ =
      ENNReal.ofReal (gaussianDetInfo (μ.map (fun h : ℂ => ‖h‖^2)) A B) ∧
      0 ≤ gaussianDetInfo (μ.map (fun h : ℂ => ‖h‖^2)) A B := by
  let ν := μ.map (fun h : ℂ => ‖h‖^2)
  have hg : Measurable (fun h : ℂ => ‖h‖^2) := by fun_prop
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hs : ∀ᵐ s ∂ν, 0 ≤ s :=
    (ae_map_iff hg.aemeasurable measurableSet_Ici).mpr (.of_forall fun h => sq_nonneg ‖h‖)
  obtain ⟨a,b,c,d,hc,hd,hca,hdb,_,_,_,_,he,hi⟩ :=
    plane_ordered_factors A B hA hB hAB
  have ha := hc.trans hca
  have hb := hd.trans hdb
  let f := fun s : ℝ => (Real.log (1+s*a) + Real.log (1+s*b) -
    Real.log (1+s*c) - Real.log (1+s*d)) / 2
  have hfmeas : Measurable f := by unfold f; fun_prop
  have ha' := gaussian_gain_log_integrable ν hm hs ha
  have hb' := gaussian_gain_log_integrable ν hm hs hb
  have hc' := gaussian_gain_log_integrable ν hm hs hc
  have hd' := gaussian_gain_log_integrable ν hm hs hd
  have hsum : Integrable (fun s => Real.log (1+s*a) + Real.log (1+s*b)) ν := ha'.add hb'
  have hdiff : Integrable (fun s => Real.log (1+s*a) + Real.log (1+s*b) -
      Real.log (1+s*c)) ν := hsum.sub hc'
  have hint : Integrable f ν := (hdiff.sub hd').div_const _
  have hp : 0 ≤ᵐ[ν] f := by
    filter_upwards [hs] with s h
    change 0 ≤ (Real.log (1+s*a) + Real.log (1+s*b) -
      Real.log (1+s*c) - Real.log (1+s*d)) / 2
    have h1 := Real.log_le_log (by positivity : 0 < 1+s*c)
      (add_le_add_right (mul_le_mul_of_nonneg_left hca h) 1)
    have h2 := Real.log_le_log (by positivity : 0 < 1+s*d)
      (add_le_add_right (mul_le_mul_of_nonneg_left hdb h) 1)
    linarith
  have hdet : gaussianDetInfo ν A B = ∫ s, f s ∂ν := by
    unfold f
    rw [gaussianDetInfo_factors ν hs A B ha hb hc hd he hi,
      gaussianCloudInfo_eq ν hm hs ha hb hc hd, integral_div, integral_sub hdiff hd',
      integral_sub hsum hc', integral_add ha' hb']
  change fadingAuxiliaryInformation μ ρ = ENNReal.ofReal (gaussianDetInfo ν A B) ∧
    0 ≤ gaussianDetInfo ν A B
  rw [hdet]
  refine ⟨?_, integral_nonneg_of_ae hp⟩
  rw [fadingAuxiliaryInformation_eq_lintegral, ofReal_integral_eq_lintegral_ofReal hint hp]
  unfold ν
  have hmeas : Measurable (fun s => ENNReal.ofReal (f s)) := ENNReal.measurable_ofReal.comp hfmeas
  rw [lintegral_map hmeas hg]
  apply lintegral_congr
  intro z
  have h := hf (‖z‖^2) (sq_nonneg _)
  rw [Real.sqrt_sq (norm_nonneg z), he, hi,
    Real.log_mul (show 1+‖z‖^2*a ≠ 0 by positivity) (by positivity),
    Real.log_mul (show 1+‖z‖^2*c ≠ 0 by positivity) (by positivity)] at h
  rw [fixedGainJointInformation_eq_modulus, h]
  change _ = ENNReal.ofReal (f (‖z‖^2))
  congr 1
  unfold f
  ring

/-- The physical chain rule recovers private information, including when the
private covariance is singular. -/
theorem gaussian_coherent_conditional {U : Type*} [MeasurableSpace U]
    (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hm : Integrable id (μ.map (fun h : ℂ => ‖h‖^2)))
    (ν : Measure U) [IsProbabilityMeasure ν] (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (A B : Plane) (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A-B).PosSemidef)
    (ht : fadingAuxiliaryInformation μ ((κ ∘ₘ ν).map (fun x => (x,x))) =
      ENNReal.ofReal (gaussianDetInfo (μ.map (fun h : ℂ => ‖h‖^2)) A 0))
    (hu : fadingAuxiliaryInformation μ (ν ⊗ₘ κ) =
      ENNReal.ofReal (gaussianDetInfo (μ.map (fun h : ℂ => ‖h‖^2)) A B))
    (hp : 0 ≤ gaussianDetInfo (μ.map (fun h : ℂ => ‖h‖^2)) A B) :
    fadingConditionalInformation μ ν κ =
      ENNReal.ofReal (gaussianDetInfo (μ.map (fun h : ℂ => ‖h‖^2)) B 0) ∧
      0 ≤ gaussianDetInfo (μ.map (fun h : ℂ => ‖h‖^2)) B 0 := by
  let ρ := μ.map (fun h : ℂ => ‖h‖^2)
  have hg : Measurable (fun h : ℂ => ‖h‖^2) := by fun_prop
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hs : ∀ᵐ s ∂ρ, 0 ≤ s :=
    (ae_map_iff hg.aemeasurable measurableSet_Ici).mpr (.of_forall fun h => sq_nonneg ‖h‖)
  obtain ⟨a,b,c,d,hc,hd,hca,hdb,_,_,_,_,hf,hi⟩ :=
    plane_ordered_factors A B hA hB hAB
  have ha := hc.trans hca
  have hb := hd.trans hdb
  have hz (s : ℝ) : (1+s • (0 : Plane)).det = (1+s*(0 : ℝ))*(1+s*(0 : ℝ)) := by simp
  have he : gaussianDetInfo ρ A 0 = gaussianDetInfo ρ A B + gaussianDetInfo ρ B 0 := by
    rw [gaussianDetInfo_factors ρ hs A B ha hb hc hd hf hi,
      gaussianDetInfo_factors ρ hs A 0 ha hb le_rfl le_rfl hf hz,
      gaussianDetInfo_factors ρ hs B 0 hc hd le_rfl le_rfl hi hz,
      gaussianCloudInfo_eq ρ hm hs ha hb le_rfl le_rfl,
      gaussianCloudInfo_eq ρ hm hs ha hb hc hd, gaussianCloudInfo_eq ρ hm hs hc hd le_rfl le_rfl]
    ring
  have hn : 0 ≤ gaussianDetInfo ρ B 0 := by
    unfold gaussianDetInfo
    apply integral_nonneg_of_ae
    filter_upwards [hs] with s h
    rw [hi, smul_zero, add_zero, Matrix.det_one, div_one]
    exact div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (mul_nonneg h hc)) (le_add_of_nonneg_right (mul_nonneg h hd))))
      (by norm_num)
  have hh := fading_information_chain μ ν κ
  rw [ht, hu] at hh
  change ENNReal.ofReal (gaussianDetInfo ρ A 0) =
    ENNReal.ofReal (gaussianDetInfo ρ A B) + fadingConditionalInformation μ ν κ at hh
  rw [he, ENNReal.ofReal_add hp hn] at hh
  exact ⟨(ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hh.symm,hn⟩

open Lean in
run_cmd do
  for decl in [``gaussian_coherent_average, ``gaussian_coherent_conditional] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
