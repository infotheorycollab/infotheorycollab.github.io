import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ScalarRegressionInformation
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.PairInformationChain

/-! Gaussian individual and sum tests expressed through actual conditional information. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open GaussianRelayFinitePowerCapacity (mutualInformation conditionalMutualInformation)

theorem conditionalInformation_comm {Ω U V W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V] [MeasurableSpace W]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → U} {Y : Ω → V} {B : Ω → W}
    (hX : Measurable X) (hY : Measurable Y) (hB : Measurable B) :
    conditionalMutualInformation μ X Y B = conditionalMutualInformation μ Y X B := by
  unfold conditionalMutualInformation
  have hLaw : condDistrib (fun z => (Y z, X z)) B μ =ᵐ[μ.map B]
      (condDistrib (fun z => (X z, Y z)) B μ).map Prod.swap := by
    change condDistrib ((Prod.swap : U × V → V × U) ∘ fun z => (X z, Y z)) B μ =ᵐ[μ.map B]
      (condDistrib (fun z => (X z, Y z)) B μ).map Prod.swap
    exact condDistrib_comp (μ := μ) (f := (Prod.swap : U × V → V × U))
      hB.aemeasurable (hX.prodMk hY).aemeasurable measurable_swap
  apply lintegral_congr_ae
  filter_upwards [hLaw] with w hw
  have hRef : ((condDistrib X B μ w).prod (condDistrib Y B μ w)).map Prod.swap =
      (condDistrib Y B μ w).prod (condDistrib X B μ w) := Measure.prod_swap
  rw [hw, Kernel.map_apply _ measurable_swap, ← hRef]
  exact (BrascampLiebStabilityExponents.klDiv_map_equiv
    (condDistrib (fun z => (X z, Y z)) B μ w)
    ((condDistrib X B μ w).prod (condDistrib Y B μ w))
    (MeasurableEquiv.prodComm : U × V ≃ᵐ V × U)).symm

/-- Compare two actual conditional informations using a common scalar
response and the same initial predictor. -/
theorem scalar_conditionalInformation_lt_of_variance {Ω U V W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V] [MeasurableSpace W]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → U} {Y : Ω → V}
    {B : Ω → W} {A : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hB : Measurable B) (hA : Measurable A)
    (base : GaussianScalarRegression μ B A)
    (source : GaussianScalarRegression μ (fun z => (B z, X z)) A)
    (output : GaussianScalarRegression μ (fun z => (B z, Y z)) A)
    (hVar : output.variance < source.variance) :
    conditionalMutualInformation μ X A B < conditionalMutualInformation μ Y A B := by
  obtain ⟨hFinX, hInfoX⟩ := scalar_regression_conditionalInformation μ hX hB hA base source
  obtain ⟨hFinY, hInfoY⟩ := scalar_regression_conditionalInformation μ hY hB hA base output
  apply (ENNReal.toReal_lt_toReal hFinX hFinY).mp
  rw [hInfoX, hInfoY]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply Real.log_lt_log (div_pos base.variance_pos source.variance_pos)
  exact div_lt_div_of_pos_left base.variance_pos output.variance_pos hVar

/-- The mutual information in a pair of Gaussian readouts is determined by
the product of the two successive residual variances. -/
theorem gaussian_pair_information {Ω U : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → U} {A B : Ω → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hB : Measurable B)
    {vA : ℝ} (hvA : 0 < vA) (hALaw : μ.map A = gaussianReal 0 vA.toNNReal)
    (first : GaussianScalarRegression μ X A)
    (marginal : GaussianScalarRegression μ A B)
    (second : GaussianScalarRegression μ (fun z => (A z, X z)) B) :
    mutualInformation μ X (fun z => (A z, B z)) ≠ ⊤ ∧
      (mutualInformation μ X (fun z => (A z, B z))).toReal = (1 / 2 : ℝ) *
        Real.log (vA * marginal.variance / (first.variance * second.variance)) := by
  have hFirst := first.reference hX
  have hSecond := second.reference (hA.prodMk hX)
  have hChain := mutualInformation_pair_chain μ hX hA hB (gaussianReal 0 1) (gaussianReal 0 1)
    (hFirst.symm ▸ ENNReal.ofReal_ne_top) (hSecond.symm ▸ ENNReal.ofReal_ne_top)
  obtain ⟨hFinFirst, hInfoFirst⟩ := scalar_regression_mutualInformation μ hX hA hvA hALaw first
  obtain ⟨hFinSecond, hInfoSecond⟩ :=
    scalar_regression_conditionalInformation μ hX hA hB marginal second
  rw [hChain]
  refine ⟨ENNReal.add_ne_top.mpr ⟨hFinFirst, hFinSecond⟩, ?_⟩
  rw [ENNReal.toReal_add hFinFirst hFinSecond, hInfoFirst, hInfoSecond,
    Real.log_div (mul_pos hvA marginal.variance_pos).ne' (mul_pos first.variance_pos second.variance_pos).ne',
    Real.log_mul hvA.ne' marginal.variance_pos.ne',
    Real.log_mul first.variance_pos.ne' second.variance_pos.ne', Real.log_div hvA.ne' first.variance_pos.ne',
    Real.log_div marginal.variance_pos.ne' second.variance_pos.ne']
  ring

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
