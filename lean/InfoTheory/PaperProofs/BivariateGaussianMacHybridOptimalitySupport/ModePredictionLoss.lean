import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalEnergy

/-! Orthogonal rotation of quadratic prediction loss. -/

noncomputable section

open MeasureTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- Passing from the two sources to their normalized sum and difference
preserves total mean squared prediction error. -/
theorem integral_mode_prediction_loss {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    let c := (Real.sqrt (2 : ℝ))⁻¹
    let A : Ω → ℝ := c • (X + Y)
    let B : Ω → ℝ := c • (X - Y)
    let loss (Z : Ω → ℝ) := ∫ z, (Z z - μ[Z | m] z) ^ 2 ∂μ
    loss X + loss Y = loss A + loss B := by
  intro c A B loss
  have hc : c ^ 2 = 1 / 2 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hXi := hX.integrable one_le_two
  have hYi := hY.integrable one_le_two
  have hA : μ[A | m] =ᵐ[μ] c • (μ[X | m] + μ[Y | m]) :=
    (condExp_smul (μ := μ) c (X + Y) m).trans ((condExp_add hXi hYi m).const_smul c)
  have hB : μ[B | m] =ᵐ[μ] c • (μ[X | m] - μ[Y | m]) :=
    (condExp_smul (μ := μ) c (X - Y) m).trans ((condExp_sub hXi hYi m).const_smul c)
  have hLeft (Z : Ω → ℝ) (hZ : MemLp Z 2 μ) :
      Integrable (fun z => (Z z - μ[Z | m] z) ^ 2) μ :=
    (hZ.sub (hZ.condExp one_le_two)).integrable_sq
  have hALp : MemLp A 2 μ := (hX.add hY).const_smul c
  have hBLp : MemLp B 2 μ := (hX.sub hY).const_smul c
  dsimp only [loss]
  rw [← integral_add (hLeft X hX) (hLeft Y hY), ← integral_add (hLeft A hALp) (hLeft B hBLp)]
  apply integral_congr_ae
  filter_upwards [hA, hB] with z hAz hBz
  rw [hAz, hBz]
  simp only [A, B, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  calc
    _ = 2 * c ^ 2 * ((X z - μ[X | m] z) ^ 2 + (Y z - μ[Y | m] z) ^ 2) := by rw [hc]; ring
    _ = _ := by ring

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
