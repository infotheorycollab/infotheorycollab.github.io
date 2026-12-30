import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WrappedProduct
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCircularEndpoint

/-! Normalize the two real coordinates of the circular signal and noise,
and identify representatives of the printed interval with the unit circle. -/

open MeasureTheory ProbabilityTheory Set
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

local notation "γ" => gaussianReal 0 1

noncomputable def wrapStandardize (p : ℝ) (z : ℂ) :=
  (Real.sqrt (2/p)*z.re,Real.sqrt (2/p)*z.im)

theorem wrapStandardize_measurable (p : ℝ) : Measurable (wrapStandardize p) := by
  unfold wrapStandardize
  fun_prop

theorem wrapStandardize_input (P : ℝ≥0) (hp : 0 < (P:ℝ)) :
    (circularPowerInput P).map (wrapStandardize P) = (γ).prod γ := by
  let e := (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
  let c := Real.sqrt (2/(P:ℝ))
  let f := fun x : Fin 2 → ℝ => c • x
  have hf : Measurable f := by unfold f; fun_prop
  have hv : NNReal.mk (c^2) (sq_nonneg _) * (P/2) = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_div,NNReal.coe_two,NNReal.coe_one]
    unfold c
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  change (circularPowerInput P).map (e ∘ (f ∘ planeParts)) = _
  rw [← Measure.map_map e.measurable (hf.comp planeParts.measurable),
    ← Measure.map_map hf planeParts.measurable,circularPowerInput_parts]
  unfold f
  rw [gaussian_plane_scale]
  change (vectorGaussian (0 : Fin 2 → ℝ) (NNReal.mk (c^2) (sq_nonneg _) * (P/2))).map e = _
  rw [hv]
  exact (measurePreserving_finTwoArrow γ).map_eq

theorem wrapStandardize_noise : circularNoise.map (wrapStandardize 1) = (γ).prod γ := by
  have he : circularNoise = circularPowerInput 1 := by
    apply planeParts.map_measurableEquiv_injective
    rw [circularNoise_plane,circularPowerInput_parts]
  rw [he]
  exact wrapStandardize_input 1 (by norm_num)

noncomputable def wrapOutputEquiv : ℂ ≃ᵐ ℝ × ℝ :=
  let e := MeasurableEquiv.mulLeft₀ (Real.sqrt 2) (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2))
  Complex.measurableEquivRealProd.trans (e.prodCongr e)

theorem wrapOutputEquiv_apply {P : ℝ} (hp : 0 < P) (s : ℝ) (x z : ℂ) :
    wrapOutputEquiv ((Real.sqrt s:ℂ)*x+z) =
      (Real.sqrt s*Real.sqrt P*(wrapStandardize P x).1+(wrapStandardize 1 z).1,
       Real.sqrt s*Real.sqrt P*(wrapStandardize P x).2+(wrapStandardize 1 z).2) := by
  have hP : Real.sqrt P * Real.sqrt (2/P) = Real.sqrt 2 := by
    rw [← Real.sqrt_mul hp.le,mul_div_cancel₀ _ hp.ne']
  apply Prod.ext
  · change Real.sqrt 2 * (((Real.sqrt s:ℂ)*x+z).re) = _
    simp only [wrapStandardize,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,div_one]
    linear_combination -(Real.sqrt s*x.re)*hP
  · change Real.sqrt 2 * (((Real.sqrt s:ℂ)*x+z).im) = _
    simp only [wrapStandardize,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,zero_add,mul_zero,add_zero,div_one]
    linear_combination -(Real.sqrt s*x.im)*hP

variable (L : ℝ) [Fact (0 < L)]

/-- The representative in [0,L) of the residue class of x. -/
noncomputable def wrapRepresentative (x : ℝ) : Ico (0:ℝ) (0+L) :=
  AddCircle.measurableEquivIco L 0 (x : AddCircle L)

theorem wrapRepresentative_measurable : Measurable (wrapRepresentative L) :=
  (AddCircle.measurableEquivIco L 0).measurable.comp (AddCircle.continuous_mk' L).measurable

noncomputable def wrapUnitEquiv : Ico (0:ℝ) (0+L) ≃ᵐ UnitAddCircle :=
  (AddCircle.measurableEquivIco L 0).symm.trans
    (AddCircle.homeomorphAddCircle L 1 (Fact.out : 0 < L).ne' one_ne_zero).toMeasurableEquiv

theorem wrapUnitEquiv_apply (x : ℝ) :
    wrapUnitEquiv L (wrapRepresentative L x) = normalizedWrap L x := by
  unfold wrapUnitEquiv wrapRepresentative normalizedWrap
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.symm_apply_apply]
  change AddCircle.homeomorphAddCircle L 1 _ _ (x : AddCircle L) = _
  rw [AddCircle.homeomorphAddCircle_apply_mk,mul_one,div_eq_mul_inv]

open Lean in
run_cmd do
  for decl in [``wrapStandardize,``wrapStandardize_measurable,``wrapStandardize_input,
      ``wrapStandardize_noise,``wrapOutputEquiv,``wrapOutputEquiv_apply,``wrapRepresentative,
      ``wrapRepresentative_measurable,``wrapUnitEquiv,``wrapUnitEquiv_apply] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
