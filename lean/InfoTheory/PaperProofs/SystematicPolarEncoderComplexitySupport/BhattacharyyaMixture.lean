import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BhattacharyyaScalar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Tactic.FunProp

/-! Bhattacharyya bounds for arbitrary, including nonatomic, BSC mixture laws. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A BSC label in the Bhattacharyya parameter, which varies over the entire unit interval. -/
abbrev OverlapLabel := Set.Icc (0 : ℝ) 1

/-- The nonnegative BSC bias, expressed in the overlap parameter. -/
noncomputable def overlapBias (x : OverlapLabel) : ℝ :=
  Real.sqrt (1 - x.val ^ 2)

theorem overlapBias_nonneg (x : OverlapLabel) : 0 ≤ overlapBias x := Real.sqrt_nonneg _

theorem overlapBias_sq (x : OverlapLabel) : overlapBias x ^ 2 = 1 - x.val ^ 2 := by
  apply Real.sq_sqrt
  nlinarith [mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)]

theorem overlapBias_le_one (x : OverlapLabel) : overlapBias x ≤ 1 := by
  apply (sq_le_sq₀ (overlapBias_nonneg x) zero_le_one).mp
  rw [overlapBias_sq]
  nlinarith [sq_nonneg x.val]

/-- The Bhattacharyya parameter of a channel in its BSC mixture representation. -/
noncomputable def mixtureOverlap (μ : ProbabilityMeasure OverlapLabel) : ℝ :=
  ∫ x, x.val ∂μ.toMeasure

theorem mixtureOverlap_nonneg (μ : ProbabilityMeasure OverlapLabel) : 0 ≤ mixtureOverlap μ :=
  integral_nonneg fun x => x.property.1

theorem mixtureOverlap_le_one (μ : ProbabilityMeasure OverlapLabel) : mixtureOverlap μ ≤ 1 := by
  calc
    mixtureOverlap μ ≤ ∫ _ : OverlapLabel, (1 : ℝ) ∂μ.toMeasure :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => x.property.1)
        (integrable_const _) (Filter.Eventually.of_forall fun x => x.property.2)
    _ = 1 := by simp

/-- The new minus label is the overlap of the modulo-two combination of the two BSCs. -/
noncomputable def minusOverlapLabel (x : OverlapLabel × OverlapLabel) : OverlapLabel :=
  ⟨minusBscOverlap x.1 x.2, Real.sqrt_nonneg _, (minusBscOverlap_bounds x.1.2 x.2.2).2.trans
    (by nlinarith [mul_nonneg (sub_nonneg.mpr x.1.2.2) (sub_nonneg.mpr x.2.2.2)])⟩

theorem minusOverlapLabel_measurable : Measurable minusOverlapLabel := by
  apply Measurable.subtype_mk
  unfold minusBscOverlap
  fun_prop

/-- The minus mixture draws independent labels for the two binary symmetric channels. -/
noncomputable def minusOverlapMixture (μ : ProbabilityMeasure OverlapLabel) :
    ProbabilityMeasure OverlapLabel :=
  (μ.prod μ).map minusOverlapLabel

theorem integrable_overlap {σ : Type*} [MeasurableSpace σ] {μ : Measure σ}
    [IsFiniteMeasure μ] (f : σ → OverlapLabel) (hf : Measurable f) :
    Integrable (fun x => (f x).val) μ :=
  Integrable.of_bound (measurable_subtype_coe.comp hf).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (f x).2.1]; exact (f x).2.2)

theorem mixtureOverlap_minus_integral (μ : ProbabilityMeasure OverlapLabel) :
    mixtureOverlap (minusOverlapMixture μ) =
      ∫ x : OverlapLabel × OverlapLabel, minusBscOverlap x.1 x.2
        ∂(μ.toMeasure.prod μ.toMeasure) := by
  unfold mixtureOverlap minusOverlapMixture
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  exact integral_map minusOverlapLabel_measurable.aemeasurable
    measurable_subtype_coe.aestronglyMeasurable

private theorem integrate_overlap_polynomial (μ : ProbabilityMeasure OverlapLabel) (a : ℝ) :
    (∫ x : OverlapLabel × OverlapLabel, (x.1.val + x.2.val - a * (x.1.val * x.2.val))
        ∂(μ.toMeasure.prod μ.toMeasure)) =
      2 * mixtureOverlap μ - a * mixtureOverlap μ ^ 2 := by
  have hleft := integrable_overlap Prod.fst (μ := μ.toMeasure.prod μ.toMeasure) measurable_fst
  have hright := integrable_overlap Prod.snd (μ := μ.toMeasure.prod μ.toMeasure) measurable_snd
  have hval := integrable_overlap id (μ := μ.toMeasure) measurable_id
  have hprod : Integrable (fun x : OverlapLabel × OverlapLabel => x.1.val * x.2.val)
      (μ.toMeasure.prod μ.toMeasure) := hval.mul_prod hval
  have hsub := integral_sub (hleft.add hright) (hprod.const_mul a)
  simp only [Pi.add_apply] at hsub
  rw [hsub, integral_add hleft hright, integral_const_mul, integral_fun_fst, integral_fun_snd,
    integral_prod_mul]
  simp [mixtureOverlap]
  ring

/-- The deterministic BMS sandwich applies to every BSC mixture measure. -/
theorem mixtureOverlap_minus_bounds (μ : ProbabilityMeasure OverlapLabel) :
    Real.sqrt 2 * mixtureOverlap μ * (1 - mixtureOverlap μ) ≤
      mixtureOverlap (minusOverlapMixture μ) ∧
    mixtureOverlap (minusOverlapMixture μ) ≤
      2 * mixtureOverlap μ - mixtureOverlap μ ^ 2 := by
  rw [mixtureOverlap_minus_integral]
  let ν := μ.toMeasure.prod μ.toMeasure
  have hleft := integrable_overlap Prod.fst (μ := ν) measurable_fst
  have hright := integrable_overlap Prod.snd (μ := ν) measurable_snd
  have hval := integrable_overlap id (μ := μ.toMeasure) measurable_id
  have hprod : Integrable (fun x : OverlapLabel × OverlapLabel => x.1.val * x.2.val) ν :=
    hval.mul_prod hval
  have hminus : Integrable (fun x : OverlapLabel × OverlapLabel => minusBscOverlap x.1 x.2) ν :=
    integrable_overlap minusOverlapLabel (μ := ν) minusOverlapLabel_measurable
  have hp (a : ℝ) : Integrable
      (fun x : OverlapLabel × OverlapLabel => x.1.val + x.2.val - a * (x.1.val * x.2.val)) ν :=
    (hleft.add hright).sub (hprod.const_mul a)
  constructor
  · have h := integral_mono ((hp 2).div_const (Real.sqrt 2)) hminus
      (fun x => by simpa only [mul_assoc] using (minusBscOverlap_bounds x.1.2 x.2.2).1)
    rw [integral_div, integrate_overlap_polynomial] at h
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
    have hscale : (Real.sqrt 2 * mixtureOverlap μ * (1 - mixtureOverlap μ)) * Real.sqrt 2 =
        2 * mixtureOverlap μ - 2 * mixtureOverlap μ ^ 2 := by
      calc
        _ = Real.sqrt 2 ^ 2 * (mixtureOverlap μ - mixtureOverlap μ ^ 2) := by ring
        _ = _ := by rw [hsq]; ring
    exact ((le_div_iff₀ hpos).2 hscale.le).trans h
  · have h := integral_mono hminus (hp 1)
      (fun x => by simpa using (minusBscOverlap_bounds x.1.2 x.2.2).2)
    rw [integrate_overlap_polynomial] at h
    simpa using h

theorem mixtureOverlap_le_minus (μ : ProbabilityMeasure OverlapLabel) :
    mixtureOverlap μ ≤ mixtureOverlap (minusOverlapMixture μ) := by
  rw [mixtureOverlap_minus_integral]
  let ν := μ.toMeasure.prod μ.toMeasure
  have hleft := integrable_overlap Prod.fst (μ := ν) measurable_fst
  have hminus : Integrable (fun x : OverlapLabel × OverlapLabel => minusBscOverlap x.1 x.2) ν :=
    integrable_overlap minusOverlapLabel (μ := ν) minusOverlapLabel_measurable
  have h := integral_mono hleft hminus (fun x => le_minusBscOverlap x.1.2)
  simpa [ν, integral_fun_fst, mixtureOverlap, minusOverlapLabel] using h

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
