import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.BlockPredictionLoss
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianMMSEInformation
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.IndependentSourceInformation

/-! Joint and individual information inequalities for the two Gaussian modes. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open CascadeRateDistortion (gaussianBlock)
open GaussianRelayFinitePowerCapacity (mutualInformation)

theorem gaussian_modes_log_bounds {n : ℕ} (hn : 0 < n)
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B : Ω → MacBlock n} {Z : Ω → Y} {vA vB H J : ℝ}
    (hA : Measurable A) (hB : Measurable B) (hZ : Measurable Z)
    (hALp : MemLp A 2 μ) (hBLp : MemLp B 2 μ)
    (hvA : 0 < vA) (hvB : 0 < vB) (hAm : μ.map A = gaussianBlock n vA)
    (hBm : μ.map B = gaussianBlock n vB) (hIndep : IndepFun A B μ)
    (hH : 1 ≤ H) (hJ : 1 ≤ J)
    (hTotal : mutualInformation μ Z (fun z i => ![A z, B z] i) ≤
      ENNReal.ofReal ((n : ℝ) / 2 * Real.log H))
    (hDiff : mutualInformation μ Z B ≤ ENNReal.ofReal ((n : ℝ) / 2 * Real.log J)) :
    let dA := blockPredictionLoss μ (MeasurableSpace.comap Z inferInstance) A
    let dB := blockPredictionLoss μ (MeasurableSpace.comap Z inferInstance) B
    0 < dA ∧ 0 < dB ∧
      (n : ℝ) / 2 * Real.log (vA / dA) + (n : ℝ) / 2 * Real.log (vB / dB) ≤
        (n : ℝ) / 2 * Real.log H ∧
      (n : ℝ) / 2 * Real.log (vB / dB) ≤ (n : ℝ) / 2 * Real.log J := by
  dsimp only
  let S : Fin 2 → Ω → MacBlock n := ![A, B]
  have hS (i : Fin 2) : Measurable (S i) := by fin_cases i <;> assumption
  have hJoint := independent_source_information_add_le μ S Z hS hZ hIndep
  have hSApply : (fun z i => S i z) = fun z i => ![A z, B z] i := by
    funext z i
    fin_cases i <;> rfl
  rw [hSApply] at hJoint
  have hSum : mutualInformation μ Z A + mutualInformation μ Z B ≤
      ENNReal.ofReal ((n : ℝ) / 2 * Real.log H) := hJoint.trans hTotal
  have hAFin : mutualInformation μ Z A ≠ ⊤ :=
    ((le_self_add.trans hSum).trans_lt ENNReal.ofReal_lt_top).ne
  have hBFin : mutualInformation μ Z B ≠ ⊤ := (hDiff.trans_lt ENNReal.ofReal_lt_top).ne
  have hLowerA := gaussian_information_ge_mmse hn μ hA hZ hALp hvA hAm hAFin
  have hLowerB := gaussian_information_ge_mmse hn μ hB hZ hBLp hvB hBm hBFin
  dsimp only at hLowerA hLowerB
  rw [← blockPredictionLoss_eq_integral hZ.comap_le hALp] at hLowerA
  rw [← blockPredictionLoss_eq_integral hZ.comap_le hBLp] at hLowerB
  have hUpper := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSum
  rw [ENNReal.toReal_add hAFin hBFin, ENNReal.toReal_ofReal
    (mul_nonneg (by positivity) (Real.log_nonneg hH))] at hUpper
  have hDiffUpper := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDiff
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.log_nonneg hJ))] at hDiffUpper
  exact ⟨hLowerA.1, hLowerB.1, (add_le_add hLowerA.2 hLowerB.2).trans hUpper,
    hLowerB.2.trans hDiffUpper⟩

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
