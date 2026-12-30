import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.BlockEnergyCoordinates
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ModePredictionLoss

/-! Normalized Gaussian block prediction errors and their rotation. -/

noncomputable section

open MeasureTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {n : ℕ}

def blockPredictionLoss (μ : Measure Ω) (m : MeasurableSpace Ω)
    (X : Ω → MacBlock n) : ℝ :=
  (∑ k, ∫ z, (X z k - μ[fun z => X z k | m] z) ^ 2 ∂μ) / (n : ℝ)

theorem blockPredictionLoss_eq_integral {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) {X : Ω → MacBlock n} (hX : MemLp X 2 μ) :
    blockPredictionLoss (m₀ := m₀) μ m X = (∫ z, ‖X z - μ[X | m] z‖ ^ 2 ∂μ) / (n : ℝ) := by
  have hResidual : MemLp (X - μ[X | m]) 2 μ := hX.sub (hX.condExp one_le_two)
  unfold blockPredictionLoss
  have hNorm := @macBlock_integral_norm_sq_eq_sum Ω m₀ μ n _ hResidual
  simp only [Pi.sub_apply] at hNorm
  rw [hNorm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  let π : MacBlock n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) k
  have hComp := π.comp_condExp_comm (m := m) (hX.integrable one_le_two)
  apply integral_congr_ae
  filter_upwards [hComp] with z hz
  change (X z k - μ[fun z => X z k | m] z) ^ 2 = (X z k - μ[X | m] z k) ^ 2
  change μ[X | m] z k = μ[fun z => X z k | m] z at hz
  rw [hz]

theorem blockPredictionLoss_le_decoder {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) {X G : Ω → MacBlock n}
    (hX : MemLp X 2 μ) (hG : MemLp G 2 μ) (hObs : StronglyMeasurable[m] G) :
    blockPredictionLoss (m₀ := m₀) μ m X ≤ (∫ z, ‖X z - G z‖ ^ 2 ∂μ) / (n : ℝ) := by
  unfold blockPredictionLoss
  have hNorm := @macBlock_integral_norm_sq_eq_sum Ω m₀ μ n _ (hX.sub hG)
  simp only [Pi.sub_apply] at hNorm
  rw [hNorm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply Finset.sum_le_sum
  intro i _
  let π : MacBlock n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
  have hGObs : StronglyMeasurable[m] (fun z => G z i) := π.continuous.comp_stronglyMeasurable hObs
  exact integral_predictionResidual_sq_le (m₀ := m₀) hm (@macBlock_memLp_coordinate Ω m₀ μ n _ hX i)
    (@macBlock_memLp_coordinate Ω m₀ μ n _ hG i) hGObs

theorem blockPredictionLoss_mode_rotation {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) {X Y : Ω → MacBlock n}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    let c := (Real.sqrt (2 : ℝ))⁻¹
    blockPredictionLoss (m₀ := m₀) μ m X + blockPredictionLoss (m₀ := m₀) μ m Y =
      blockPredictionLoss (m₀ := m₀) μ m (c • (X + Y)) + blockPredictionLoss (m₀ := m₀) μ m (c • (X - Y)) := by
  intro c
  unfold blockPredictionLoss
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_mode_prediction_loss (m₀ := m₀) (m := m) (@macBlock_memLp_coordinate Ω m₀ μ n _ hX i)
    (@macBlock_memLp_coordinate Ω m₀ μ n _ hY i)

end
end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
