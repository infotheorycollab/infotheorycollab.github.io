import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalEnergy

/-! The conditional-mean correlation bound in the Gaussian MAC converse. -/

noncomputable section

open MeasureTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

section
variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  [IsProbabilityMeasure μ]

/-- The cross moment of conditionally factorizing inputs is controlled by the
conditional mean of their sum. The conclusion holds for negative cross moments too. -/
theorem four_mul_crossMoment_le_predictionEnergy {X Y : Ω → ℝ} (hm : m ≤ m₀)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hFactor : μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m]) :
    4 * (∫ ω, X ω * Y ω ∂μ) ≤ ∫ ω, μ[X + Y | m] ω ^ 2 ∂μ := by
  let A := μ[X | m]
  let B := μ[Y | m]
  have hA : MemLp A 2 μ := hX.condExp one_le_two
  have hB : MemLp B 2 μ := hY.condExp one_le_two
  have hCross : (∫ ω, X ω * Y ω ∂μ) = ∫ ω, A ω * B ω ∂μ :=
    (integral_condExp (μ := μ) (f := X * Y) hm).symm.trans (integral_congr_ae hFactor)
  have hPred : μ[X + Y | m] =ᵐ[μ] A + B :=
    condExp_add (hX.integrable one_le_two) (hY.integrable one_le_two) m
  have hPredSq : (fun ω => μ[X + Y | m] ω ^ 2) =ᵐ[μ]
      fun ω => (A ω + B ω) ^ 2 := by
    filter_upwards [hPred] with ω hω
    rw [hω, Pi.add_apply]
  rw [hCross, integral_congr_ae hPredSq, ← integral_const_mul]
  apply integral_mono ((memLp_one_iff_integrable.mp (hA.mul hB)).const_mul 4)
    ((hA.add hB).integrable_sq)
  intro ω
  change 4 * (A ω * B ω) ≤ (A ω + B ω) ^ 2
  nlinarith only [sq_nonneg (A ω - B ω)]

/-- Summing over the block and dividing by blocklength gives the cross-power bound. -/
theorem four_mul_crossPower_le_predictionPower {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hm : m ≤ m₀) (hX : ∀ k, MemLp (X k) 2 μ) (hY : ∀ k, MemLp (Y k) 2 μ)
    (hFactor : ∀ k, μ[X k * Y k | m] =ᵐ[μ] μ[X k | m] * μ[Y k | m]) :
    4 * ((∑ k, ∫ ω, X k ω * Y k ω ∂μ) / (n : ℝ)) ≤
      (∑ k, ∫ ω, μ[X k + Y k | m] ω ^ 2 ∂μ) / (n : ℝ) := by
  rw [← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun k _ => four_mul_crossMoment_le_predictionEnergy hm (hX k)
      (hY k) (hFactor k))
    (Nat.cast_nonneg n)

end
end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
