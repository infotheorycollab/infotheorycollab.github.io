import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ContinuousInformation
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.GenieKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput

/-! Scalar Gaussian information bounds for the direct converse. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open MimoIcConstantDof GaussianDhtAffineBridge CarbonCopyingDirtyPaper

private def gaussianShiftKernel {U : Type*} [MeasurableSpace U] (f : U → ℝ) : Kernel U ℝ :=
  (Kernel.id ×ₖ Kernel.const U (gaussianReal 0 1)).map (fun p ↦ f p.1 + p.2)

private theorem gaussianShiftKernel_apply {U : Type*} [MeasurableSpace U]
    (f : U → ℝ) (hf : Measurable f) (u : U) : gaussianShiftKernel f u = gaussianReal (f u) 1 := by
  have h : Measurable (fun p : U × ℝ ↦ f p.1 + p.2) := (hf.comp measurable_fst).add measurable_snd
  rw [gaussianShiftKernel, Kernel.map_apply _ h, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map h
      (show Measurable (Prod.mk u : ℝ → U × ℝ) from measurable_prodMk_left)]
  change (gaussianReal 0 1).map (fun z ↦ f u + z) = _
  simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := 1) (f u)

private theorem gaussianShiftLaw {U : Type*} [MeasurableSpace U]
    (μ : Measure U) [IsProbabilityMeasure μ] (f : U → ℝ) (hf : Measurable f) :
    (μ.prod (gaussianReal 0 1)).map (fun p ↦ (p.1, f p.1 + p.2)) = μ ⊗ₘ gaussianShiftKernel f := by
  have h : Measurable (fun p : U × ℝ ↦ f p.1 + p.2) := (hf.comp measurable_fst).add measurable_snd
  have : IsMarkovKernel (gaussianShiftKernel f) := Kernel.IsMarkovKernel.map _ h
  ext S hS
  rw [Measure.map_apply (measurable_fst.prodMk h) hS,
    Measure.prod_apply ((measurable_fst.prodMk h) hS), Measure.compProd_apply hS]
  apply lintegral_congr
  intro u
  have hShift : (gaussianReal 0 1).map (fun z ↦ f u + z) = gaussianReal (f u) 1 := by
    simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := 1) (f u)
  have hAdd : Measurable (fun z : ℝ ↦ f u + z) := measurable_const.add measurable_id
  rw [gaussianShiftKernel_apply f hf, ← hShift,
    Measure.map_apply hAdd (measurable_prodMk_left hS)]
  rfl

/-- An additive unit Gaussian has information at most half the logarithm of one plus
the signal's second moment. The input variable can itself be a tuple. -/
theorem mutualInformation_le_gaussian_second_moment {Ω U : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [StandardBorelSpace U] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → U) (z : Ω → ℝ) (f : U → ℝ) (hu : Measurable u) (hz : Measurable z) (hf : Measurable f)
    (hInd : IndepFun u z μ) (hNoise : μ.map z = gaussianReal 0 1)
    (hSecondMoment : Integrable (fun p ↦ f (u p) ^ 2) μ) :
    mutualInformation μ u (fun p ↦ f (u p) + z p) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + ∫ p, f (u p) ^ 2 ∂μ)) := by
  let ν := μ.map u
  let y : Ω → ℝ := fun p ↦ f (u p) + z p
  let J := μ.map (fun p ↦ (u p, y p))
  let v : ℝ := 1 + ∫ x, f x ^ 2 ∂ν
  let Q := gaussianReal 0 v.toNNReal
  have hy : Measurable y := (hf.comp hu).add hz
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff (hu.prodMk hy).aemeasurable).mpr inferInstance
  have hSource : Integrable (fun p ↦ f p ^ 2) ν :=
    (integrable_map_measure (hf.pow_const 2).aestronglyMeasurable hu.aemeasurable).mpr hSecondMoment
  have hV : 0 < v := by
    have h := integral_nonneg (fun p ↦ sq_nonneg (f p)) (μ := ν)
    dsimp only [v]
    linarith
  have hJ : J = ν ⊗ₘ gaussianShiftKernel f := by
    rw [← gaussianShiftLaw ν f hf, ← hNoise]
    have h := hInd.map_prod_eq_prod_map_map hu.aemeasurable hz.aemeasurable
    change μ.map (fun p ↦ (u p, z p)) = ν.prod (μ.map z) at h
    have hOutput : Measurable (fun p : U × ℝ ↦ (p.1, f p.1 + p.2)) :=
      measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
    rw [← h, Measure.map_map hOutput (hu.prodMk hz)]
    rfl
  have hMI : mutualInformation μ u y = jointMutualInformation J := by
    unfold mutualInformation jointMutualInformation
    change klDiv J ((μ.map u).prod (μ.map y)) = klDiv J (J.fst.prod J.snd)
    dsimp only [J]
    rw [Measure.fst_map_prodMk₀ hu.aemeasurable hy.aemeasurable,
      Measure.snd_map_prodMk₀ hu.aemeasurable hy.aemeasurable]
  rw [show (∫ p, f (u p) ^ 2 ∂μ) = ∫ p, f p ^ 2 ∂ν from
    (integral_map hu.aemeasurable (hf.pow_const 2).aestronglyMeasurable).symm, hMI]
  change jointMutualInformation J ≤ ENNReal.ofReal ((1 / 2 : ℝ) * Real.log v)
  refine (jointMutualInformation_le_klDiv_prod J Q).trans_eq ?_
  have hFst : J.fst = ν := Measure.fst_map_prodMk₀ hu.aemeasurable hy.aemeasurable
  have : IsMarkovKernel (gaussianShiftKernel f) :=
    Kernel.IsMarkovKernel.map _ ((hf.comp measurable_fst).add measurable_snd)
  rw [show J.map Prod.fst = J.fst from rfl, hFst, hJ, ← Measure.compProd_const,
    klDiv_common_marginal_eq_lintegral]
  simp_rw [gaussianShiftKernel_apply f hf, Kernel.const_apply]
  have hTerm (p : U) : klDiv (gaussianReal (f p) 1) Q =
      ENNReal.ofReal ((1 / 2 : ℝ) * (Real.log v + 1 / v - 1) + f p ^ 2 / (2 * v)) := by
    have ht := klDiv_gaussianReal_toReal (f p) (show (0 : ℝ) < 1 by norm_num) hV
    have hFinite : klDiv (gaussianReal (f p) 1) Q ≠ ⊤ := by
      unfold Q
      rw [CascadeRateDistortion.cascade_gaussian_scalar_kl (f p) 0
        (show (0 : ℝ≥0) < 1 by norm_num) (Real.toNNReal_pos.mpr hV)]
      exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hFinite]
    simpa only [Real.toNNReal_one, div_one, Q] using congrArg ENNReal.ofReal ht
  simp_rw [hTerm]
  have hInt : Integrable (fun p ↦ (1 / 2 : ℝ) * (Real.log v + 1 / v - 1) + f p ^ 2 / (2 * v)) ν :=
    (integrable_const _).add (hSource.div_const _)
  have hNonneg : ∀ᵐ p ∂ν, 0 ≤ (1 / 2 : ℝ) * (Real.log v + 1 / v - 1) + f p ^ 2 / (2 * v) :=
    ae_of_all _ fun _ ↦ add_nonneg
      (by simpa only [div_one] using gaussKLconst_nonneg (show (0 : ℝ) < 1 by norm_num) hV)
      (div_nonneg (sq_nonneg _) (by positivity))
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
  congr 1
  have hConst : Integrable (fun _ : U ↦ (1 / 2 : ℝ) * (Real.log v + 1 / v - 1)) ν := integrable_const _
  rw [integral_add hConst (hSource.div_const (2 * v)), integral_const, integral_div]
  simp only [probReal_univ, one_smul]
  have hVeq : (∫ p, f p ^ 2 ∂ν) = v - 1 := by dsimp only [v]; ring
  rw [hVeq]
  field_simp
  ring

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
