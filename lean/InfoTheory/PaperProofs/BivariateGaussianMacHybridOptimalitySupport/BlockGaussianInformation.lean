import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ContinuousInformation
import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.GenieKL
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AuxiliaryOutput

/-! The block information upper bound for an arbitrary signal plus independent Gaussian noise. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open MimoIcConstantDof (jointMutualInformation_le_klDiv_prod vectorGaussian)
open CarbonCopyingDirtyPaper (klDiv_gaussian_regression)
open GaussianRelayFinitePowerCapacity (mutualInformation)

/-- The reference divergence at the received energy per coordinate. -/
theorem block_gaussian_reference_divergence {n : ℕ} (hn : 0 < n)
    {U : Type*} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
    (f : U → Fin n → ℝ) (hf : Measurable f)
    (hMoment : Integrable (fun u => ∑ i, f u i ^ 2) ν) :
    let v := (1 : ℝ) + (∫ u, ∑ i, f u i ^ 2 ∂ν) / (n : ℝ)
    klDiv ((ν.prod (vectorGaussian 0 1)).map (fun p => (p.1, f p.1 + p.2)))
        (ν.prod (vectorGaussian 0 v.toNNReal)) =
      ENNReal.ofReal ((n : ℝ) / 2 * Real.log v) := by
  intro v
  let M := ∫ u, ∑ i, f u i ^ 2 ∂ν
  have hM : 0 ≤ M := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hv : 0 < v := by dsimp only [v]; positivity
  have hKL := klDiv_gaussian_regression ν f hf (s := 1) (by norm_num) hv hMoment
  simp only [Real.toNNReal_one, div_one] at hKL
  rw [hKL]
  change ENNReal.ofReal ((n : ℝ) * (1 / 2 * (Real.log v + 1 / v - 1)) + M / (2 * v)) =
    ENNReal.ofReal ((n : ℝ) / 2 * Real.log v)
  congr 1
  have hBalance : M = (n : ℝ) * (v - 1) := by dsimp only [v]; field_simp [hN.ne']; ring
  rw [hBalance]
  field_simp [hv.ne']
  ring

/-- An independent Gaussian noise block limits information about the encoder
variables by the logarithm of one plus the signal's mean energy per coordinate. -/
theorem block_information_le_gaussian_second_moment {n : ℕ} (hn : 0 < n)
    {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [StandardBorelSpace U]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → U) (Z : Ω → Fin n → ℝ)
    (f : U → Fin n → ℝ) (hX : Measurable X) (hZ : Measurable Z) (hf : Measurable f)
    (hIndep : IndepFun X Z μ) (hNoise : μ.map Z = vectorGaussian 0 1)
    (hMoment : Integrable (fun z => ∑ i, f (X z) i ^ 2) μ) :
    mutualInformation μ X (fun z => f (X z) + Z z) ≤
      ENNReal.ofReal ((n : ℝ) / 2 * Real.log ((1 : ℝ) +
        (∫ z, ∑ i, f (X z) i ^ 2 ∂μ) / (n : ℝ))) := by
  let ν := μ.map X
  let Y : Ω → Fin n → ℝ := fun z => f (X z) + Z z
  let J := μ.map (fun z => (X z, Y z))
  let M := ∫ u, ∑ i, f u i ^ 2 ∂ν
  let v := 1 + M / (n : ℝ)
  have hY : Measurable Y := (hf.comp hX).add hZ
  haveI : IsProbabilityMeasure ν := inferInstance
  haveI : IsProbabilityMeasure J := inferInstance
  have hMeasMoment : Measurable (fun u => ∑ i, f u i ^ 2) :=
    Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hf).pow_const 2
  have hνMoment : Integrable (fun u => ∑ i, f u i ^ 2) ν :=
    (integrable_map_measure hMeasMoment.aestronglyMeasurable hX.aemeasurable).mpr hMoment
  have hJoint : J = (ν.prod (vectorGaussian 0 1)).map (fun p => (p.1, f p.1 + p.2)) := by
    have h := hIndep.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable
    rw [hNoise] at h
    have hMap : Measurable (fun p : U × (Fin n → ℝ) => (p.1, f p.1 + p.2)) :=
      measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
    rw [← h, Measure.map_map hMap (hX.prodMk hZ)]
    rfl
  have hCost : mutualInformation μ X Y ≤ klDiv J (ν.prod (vectorGaussian 0 v.toNNReal)) := by
    have h := jointMutualInformation_le_klDiv_prod J (vectorGaussian 0 v.toNNReal)
    change klDiv J (J.fst.prod J.snd) ≤ klDiv J (J.fst.prod (vectorGaussian 0 v.toNNReal)) at h
    simpa only [J, Measure.fst_map_prodMk₀ hX.aemeasurable hY.aemeasurable,
      Measure.snd_map_prodMk₀ hX.aemeasurable hY.aemeasurable, mutualInformation, ν] using h
  rw [show (∫ z, ∑ i, f (X z) i ^ 2 ∂μ) = M from
    (integral_map hX.aemeasurable hMeasMoment.aestronglyMeasurable).symm]
  refine hCost.trans_eq ?_
  rw [hJoint]
  exact block_gaussian_reference_divergence hn ν f hf hνMoment

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
