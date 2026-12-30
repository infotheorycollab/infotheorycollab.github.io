import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCircularEndpoint
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.IndependentOutput

/-! The circular Gaussian tail auxiliary can be observed through its
real scalar Gaussian channel. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1

private noncomputable def scaledComplex (P : ℝ≥0) (z : ℝ × ℝ) : ℂ :=
  ⟨Real.sqrt ((P:ℝ)/2)*z.1, Real.sqrt ((P:ℝ)/2)*z.2⟩

private theorem scaledComplex_measurable (P : ℝ≥0) : Measurable (scaledComplex P) := by
  change Measurable (Complex.measurableEquivRealProd.symm ∘
    Prod.map (fun x => Real.sqrt ((P:ℝ)/2)*x) (fun x => Real.sqrt ((P:ℝ)/2)*x))
  exact Complex.measurableEquivRealProd.symm.measurable.comp (by fun_prop)

private theorem scaledStandard_map (P : ℝ≥0) :
    (γ).map (fun x => Real.sqrt ((P:ℝ)/2)*x) = gaussianReal 0 (P/2) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  change Real.sqrt ((P:ℝ)/2)^2 = ((P/2 : ℝ≥0) : ℝ)
  rw [Real.sq_sqrt (show 0 ≤ (P:ℝ)/2 by positivity)]
  rfl

private theorem scaledComplex_law (P : ℝ≥0) :
    ((γ).prod γ).map (scaledComplex P) = circularPowerInput P := by
  apply planeParts.map_measurableEquiv_injective
  rw [circularPowerInput_parts, Measure.map_map planeParts.measurable (scaledComplex_measurable P)]
  let f (x : ℝ) := Real.sqrt ((P:ℝ)/2)*x
  let E := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
  have hf : Measurable f := by dsimp [f]; fun_prop
  change ((γ).prod γ).map (E.symm ∘ Prod.map f f) = _
  rw [← Measure.map_map E.symm.measurable (hf.prodMap hf), ← Measure.map_prod_map _ _ hf hf,
    show (γ).map f = gaussianReal 0 (P/2) from scaledStandard_map P]
  exact (measurePreserving_finTwoArrow (gaussianReal 0 (P/2))).symm.map_eq

private theorem scaledComplex_noise : ((γ).prod γ).map (scaledComplex 1) = circularNoise := by
  rw [scaledComplex_law]
  apply planeParts.map_measurableEquiv_injective
  rw [circularPowerInput_parts,circularNoise_plane]

variable {U : Type*} [MeasurableSpace U]

/-- Attach an independent imaginary Gaussian component to a real input
and its auxiliary, then scale to complex power P. -/
noncomputable def circularAuxInput (P : ℝ≥0) (J : Measure (U × ℝ)) : Measure (U × ℂ) :=
  (J.prod γ).map (fun z => (z.1.1,scaledComplex P (z.1.2,z.2)))

private theorem circularAuxInput_measurable (P : ℝ≥0) :
    Measurable (fun z : (U × ℝ) × ℝ => (z.1.1,scaledComplex P (z.1.2,z.2))) :=
  (measurable_fst.comp measurable_fst).prodMk ((scaledComplex_measurable P).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

instance (P : ℝ≥0) (J : Measure (U × ℝ)) [IsProbabilityMeasure J] :
    IsProbabilityMeasure (circularAuxInput P J) :=
  (Measure.isProbabilityMeasure_map_iff (circularAuxInput_measurable P).aemeasurable).mpr inferInstance

/-- The auxiliary does not alter the marginal circular Gaussian input
when the real coordinate has the standard Gaussian marginal. -/
theorem circularAuxInput_snd (P : ℝ≥0) (J : Measure (U × ℝ))
    [IsProbabilityMeasure J] (hJ : J.snd = γ) :
    (circularAuxInput P J).snd = circularPowerInput P := by
  unfold circularAuxInput Measure.snd
  rw [Measure.map_map measurable_snd (circularAuxInput_measurable P)]
  change (J.prod γ).map (scaledComplex P ∘ Prod.map Prod.snd id) = _
  rw [← Measure.map_map (scaledComplex_measurable P) (measurable_snd.prodMap measurable_id),
    ← Measure.map_prod_map _ _ measurable_snd measurable_id, ← Measure.snd, hJ,
    Measure.map_id, scaledComplex_law]

private theorem exchange_gaussian_middle (J : Measure (U × ℝ)) [IsProbabilityMeasure J] :
    MeasurePreserving (fun z : ((U × ℝ) × ℝ) × (ℝ × ℝ) =>
      ((z.1.1,z.2.1),(z.1.2,z.2.2))) ((J.prod γ).prod ((γ).prod γ)) ((J.prod γ).prod ((γ).prod γ)) := by
  let S : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun z => (z.2.1,z.1,z.2.2)
  have hswap : MeasurePreserving (Prod.map Prod.swap (id : ℝ → ℝ))
      (((γ).prod γ).prod γ) (((γ).prod γ).prod γ) := by
    refine ⟨measurable_swap.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.prod_swap, Measure.map_id]
  have hA := measurePreserving_prodAssoc γ γ γ
  have hS : MeasurePreserving S ((γ).prod ((γ).prod γ)) ((γ).prod ((γ).prod γ)) :=
    hA.comp (hswap.comp hA.symm)
  have hJS : MeasurePreserving (Prod.map (id : U × ℝ → U × ℝ) S)
      (J.prod ((γ).prod ((γ).prod γ))) (J.prod ((γ).prod ((γ).prod γ))) := by
    refine ⟨measurable_id.prodMap hS.measurable, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id hS.measurable, Measure.map_id, hS.map_eq]
  have hA' := measurePreserving_prodAssoc J γ ((γ).prod γ)
  exact hA'.symm.comp (hJS.comp hA')

private noncomputable def normalizedComplexParts : ℂ ≃ᵐ ℝ × ℝ :=
  let e := MeasurableEquiv.mulLeft₀ (Real.sqrt 2)
    (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2))
  Complex.measurableEquivRealProd.trans (e.prodCongr e)

private theorem normalizedComplexParts_channel (P : ℝ≥0) (g : ℝ) (x z : ℝ × ℝ) :
    normalizedComplexParts ((g : ℂ)*scaledComplex P x+scaledComplex 1 z) =
      (g*Real.sqrt (P:ℝ)*x.1+z.1, g*Real.sqrt (P:ℝ)*x.2+z.2) := by
  have h₁ : Real.sqrt 2*Real.sqrt ((P:ℝ)/2) = Real.sqrt (P:ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  have h₂ : Real.sqrt 2*Real.sqrt ((1:ℝ)/2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  apply Prod.ext
  · change Real.sqrt 2 * (((g:ℂ)*scaledComplex P x+scaledComplex 1 z).re) = _
    simp only [scaledComplex, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, NNReal.coe_one]
    linear_combination (g*x.1)*h₁ + z.1*h₂
  · change Real.sqrt 2 * (((g:ℂ)*scaledComplex P x+scaledComplex 1 z).im) = _
    simp only [scaledComplex, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, zero_add, add_zero, NNReal.coe_one]
    linear_combination (g*x.2)*h₁ + z.2*h₂

/-- After phase rotation and standardizing the two real noise variances,
the imaginary observation is independent. The physical complex
information equals the scalar information with signal coefficient
(gsqrt P). -/
theorem circularAuxInput_fixedGain (P : ℝ≥0) (J : Measure (U × ℝ))
    [IsProbabilityMeasure J] (g : ℂ) :
    jointInformation (fixedGainJointKernel (circularAuxInput P J) g) =
      jointInformation ((J.prod γ).map (fun z => (z.1.1, ‖g‖*Real.sqrt (P:ℝ)*z.1.2+z.2))) := by
  rw [fixedGainJointInformation_eq_modulus]
  let a := ‖g‖*Real.sqrt (P:ℝ)
  let F (z : (U × ℝ) × ℝ) := (z.1.1, a*z.1.2+z.2)
  let G (z : ℝ × ℝ) := a*z.1+z.2
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hG : Measurable G := by dsimp [G]; fun_prop
  letI : IsProbabilityMeasure ((J.prod γ).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (((γ).prod γ).map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  let S (z : ((U × ℝ) × ℝ) × (ℝ × ℝ)) := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have hS : MeasurePreserving S ((J.prod γ).prod ((γ).prod γ)) ((J.prod γ).prod ((γ).prod γ)) :=
    exchange_gaussian_middle J
  have hprod :
      ((J.prod γ).map F).prod (((γ).prod γ).map G) =
        ((J.prod γ).prod ((γ).prod γ)).map (Prod.map F G ∘ S) := by
    rw [Measure.map_prod_map _ _ hF hG, ← Measure.map_map (hF.prodMap hG) hS.measurable, hS.map_eq]
  rw [← jointInformation_map_snd_equiv _ normalizedComplexParts,
    ← jointInformation_independent_output ((J.prod γ).map F) (((γ).prod γ).map G)]
  apply congrArg jointInformation
  rw [fixedGainJointKernel_apply]
  unfold circularAuxInput
  have hM : Measurable (fun p : (U × ℂ) × ℂ => (p.1.1, (‖g‖:ℂ)*p.1.2+p.2)) := by fun_prop
  have hN := (circularAuxInput_measurable (U := U) P).prodMap (scaledComplex_measurable 1)
  rw [← scaledComplex_noise,
    Measure.map_prod_map _ _ (circularAuxInput_measurable P) (scaledComplex_measurable 1),
    Measure.map_map hM hN,
    Measure.map_map ((MeasurableEquiv.refl U).prodCongr normalizedComplexParts).measurable (hM.comp hN),
    hprod,
    Measure.map_map (MeasurableEquiv.prodAssoc : (U × ℝ) × ℝ ≃ᵐ U × (ℝ × ℝ)).measurable
      ((hF.prodMap hG).comp hS.measurable)]
  congr 1
  funext z
  change (z.1.1.1, normalizedComplexParts
    ((‖g‖ : ℂ)*scaledComplex P (z.1.1.2,z.1.2)+scaledComplex 1 z.2)) =
      (z.1.1.1,(a*z.1.1.2+z.2.1,a*z.1.2+z.2.2))
  rw [normalizedComplexParts_channel]

open Lean in
run_cmd do
  for result in #[``circularAuxInput_snd, ``circularAuxInput_fixedGain] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
