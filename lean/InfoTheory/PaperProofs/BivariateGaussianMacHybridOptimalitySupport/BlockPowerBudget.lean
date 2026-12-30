import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.AdditivePredictionEnergy
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalCorrelation
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConverseAlgebra

/-! The channel power budget from conditional moments, summed over the block. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

private theorem integral_signal_sum_sq {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ z, (X z + Y z) ^ 2 ∂μ) =
      (∫ z, X z ^ 2 ∂μ) + (∫ z, Y z ^ 2 ∂μ) + 2 * ∫ z, X z * Y z ∂μ := by
  have hSq : Integrable (fun z => X z ^ 2 + Y z ^ 2) μ :=
    hX.integrable_sq.add hY.integrable_sq
  have hCross : Integrable (fun z => 2 * (X z * Y z)) μ :=
    (memLp_one_iff_integrable.mp (hX.mul hY)).const_mul 2
  calc
    _ = ∫ z, (X z ^ 2 + Y z ^ 2) + 2 * (X z * Y z) ∂μ := by
      congr 1
      funext z
      ring
    _ = _ := by
      rw [integral_add hSq hCross, integral_add hX.integrable_sq hY.integrable_sq,
        integral_const_mul]

/-- The received and conditional residual powers obey the linear budget once
the factorization and contraction hold for the encoder coordinates. -/
theorem block_power_budget_of_conditional_moments {Ω A W : Type*}
    [m₀ : MeasurableSpace Ω] [mA : MeasurableSpace A] [mW : MeasurableSpace W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {ρ p : ℝ} (hρ : 0 < ρ) (Aof : Ω → A) (Wof : Ω → W) (hA : Measurable Aof) (hW : Measurable Wof)
    (X₁ X₂ Z : Fin n → Ω → ℝ)
    (h₁ : ∀ k, MemLp (X₁ k) 2 μ) (h₂ : ∀ k, MemLp (X₂ k) 2 μ)
    (hZ : ∀ k, MemLp (Z k) 2 μ) (hZMeas : ∀ k, Measurable (Z k))
    (hIndep : ∀ k, IndepFun (fun z => (Aof z, X₁ k z + X₂ k z)) (Z k) μ)
    (hZero : ∀ k, (∫ z, Z k z ∂μ) = 0)
    (hUnit : ∀ k, (∫ z, Z k z ^ 2 ∂μ) = 1)
    (hP₁ : (∑ k, ∫ z, X₁ k z ^ 2 ∂μ) / (n : ℝ) ≤ p)
    (hP₂ : (∑ k, ∫ z, X₂ k z ^ 2 ∂μ) / (n : ℝ) ≤ p)
    (hFactor : ∀ k, μ[X₁ k * X₂ k | mW.comap Wof] =ᵐ[μ]
      μ[X₁ k | mW.comap Wof] * μ[X₂ k | mW.comap Wof])
    (hContract : ∀ k, (∫ z, μ[X₁ k + X₂ k | mW.comap Wof] z ^ 2 ∂μ) ≤
      (2 * ρ / a ρ) * ∫ z, μ[X₁ k + X₂ k | mA.comap Aof] z ^ 2 ∂μ) :
    let Y (k : Fin n) := X₁ k + X₂ k + Z k
    let H := (∑ k, ∫ z, Y k z ^ 2 ∂μ) / (n : ℝ)
    let J := (∑ k, ∫ z, (Y k z - μ[Y k | mA.comap Aof] z) ^ 2 ∂μ) / (n : ℝ)
    1 ≤ H ∧ 1 ≤ J ∧ H + ρ * J ≤ C ρ p := by
  intro Y H J
  let L (k : Fin n) := X₁ k + X₂ k
  let P₁ := (∑ k, ∫ z, X₁ k z ^ 2 ∂μ) / (n : ℝ)
  let P₂ := (∑ k, ∫ z, X₂ k z ^ 2 ∂μ) / (n : ℝ)
  let c₁₂ := (∑ k, ∫ z, X₁ k z * X₂ k z ∂μ) / (n : ℝ)
  let M_A := (∑ k, ∫ z, μ[L k | mA.comap Aof] z ^ 2 ∂μ) / (n : ℝ)
  let M_W := (∑ k, ∫ z, μ[L k | mW.comap Wof] z ^ 2 ∂μ) / (n : ℝ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hPower (k : Fin n) := integral_additive_predictionEnergy (μ := μ) hA (hZMeas k)
    ((h₁ k).add (h₂ k)) (hZ k) (hIndep k) (hZero k)
  have hHCoord (k : Fin n) :
      (∫ z, Y k z ^ 2 ∂μ) = (∫ z, L k z ^ 2 ∂μ) + 1 := by
    simpa only [hUnit k] using (hPower k).1
  have hJCoord (k : Fin n) :
      (∫ z, (Y k z - μ[Y k | mA.comap Aof] z) ^ 2 ∂μ) =
        (∫ z, Y k z ^ 2 ∂μ) - ∫ z, μ[L k | mA.comap Aof] z ^ 2 ∂μ := (hPower k).2
  have hLC (k : Fin n) :
      (∫ z, L k z ^ 2 ∂μ) = (∫ z, X₁ k z ^ 2 ∂μ) +
        (∫ z, X₂ k z ^ 2 ∂μ) + 2 * ∫ z, X₁ k z * X₂ k z ∂μ :=
    integral_signal_sum_sq (m₀ := m₀) (μ := μ) (h₁ k) (h₂ k)
  have hH : H = 1 + P₁ + P₂ + 2 * c₁₂ := by
    dsimp only [H, P₁, P₂, c₁₂]
    simp_rw [hHCoord, hLC, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [nsmul_eq_mul, add_div, mul_div_assoc, hnR.ne'] <;> ring
  have hJ : J = H - M_A := by
    dsimp only [J, H, M_A]
    simp_rw [hJCoord]
    rw [Finset.sum_sub_distrib, sub_div]
  have hCross : 4 * c₁₂ ≤ M_W :=
    four_mul_crossPower_le_predictionPower (μ := μ) hW.comap_le h₁ h₂ hFactor
  have hContraction : M_W ≤ (2 * ρ / a ρ) * M_A := by
    dsimp only [M_W, M_A]
    rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => hContract k) hnR.le
  have hOneSum : (∑ _ : Fin n, (1 : ℝ)) / (n : ℝ) = 1 := by
    simp [nsmul_eq_mul, hnR.ne']
  have hHOne : 1 ≤ H := by
    rw [← hOneSum]
    apply div_le_div_of_nonneg_right _ hnR.le
    apply Finset.sum_le_sum
    intro k _
    rw [hHCoord k]
    exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  have hJOne : 1 ≤ J := by
    rw [← hOneSum]
    apply div_le_div_of_nonneg_right _ hnR.le
    apply Finset.sum_le_sum
    intro k _
    rw [hJCoord, hHCoord]
    have hLenergy := integral_predictionEnergy (μ := μ) hA.comap_le ((h₁ k).add (h₂ k))
    have hNonneg : 0 ≤ ∫ z, (L k z - μ[L k | mA.comap Aof] z) ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    change (∫ z, L k z ^ 2 ∂μ) =
      (∫ z, (L k z - μ[L k | mA.comap Aof] z) ^ 2 ∂μ) +
      ∫ z, μ[L k | mA.comap Aof] z ^ 2 ∂μ at hLenergy
    linarith
  exact ⟨hHOne, hJOne, power_budget hρ hP₁ hP₂ hCross hContraction hH hJ⟩

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
