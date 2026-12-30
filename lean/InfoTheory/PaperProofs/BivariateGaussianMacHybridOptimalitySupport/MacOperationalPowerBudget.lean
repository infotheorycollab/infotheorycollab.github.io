import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.BlockEnergyCoordinates
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.BlockPowerBudget
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.EncoderConditionalIndependence
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.MacMaximalCorrelation
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.NoiseSeparation

/-! The received power budget for measurable randomized Gaussian MAC codes. -/

noncomputable section

open MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

theorem macRandomized_operational_power_budget {n : ℕ} (hn : 0 < n) {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (code : RandomizedGaussianMacCode n R)
    (hCited : GaussianTensorizedMaximalCorrelation.{0}) {ρ p : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hp : 0 ≤ p)
    (hBudget : ∀ i, code.power seedLaw ρ i ≤ ENNReal.ofReal p)
    (hCenter : ∀ i, (∫ z, code.input ρ i z ∂macRandomizedLaw n seedLaw) = 0) :
    let μ := macRandomizedLaw n seedLaw
    let m := MeasurableSpace.comap (fun z : MacLatents n × MacSeeds R => macSumMode ρ z.1) inferInstance
    let Y (k : Fin n) := fun z => code.output ρ z k
    let H := (∑ k, ∫ z, Y k z ^ 2 ∂μ) / (n : ℝ)
    let J := (∑ k, ∫ z, (Y k z - μ[Y k | m] z) ^ 2 ∂μ) / (n : ℝ)
    1 ≤ H ∧ 1 ≤ J ∧ H + ρ * J ≤ C ρ p := by
  let μ := macRandomizedLaw n seedLaw
  let A : MacLatents n × MacSeeds R → MacBlock n := fun z => macSumMode ρ z.1
  let W : MacLatents n × MacSeeds R → MacBlock n := fun z => z.1 0
  let X (i : Fin 2) (k : Fin n) := fun z => code.input ρ i z k
  let Z (k : Fin n) := fun z : MacLatents n × MacSeeds R => z.1 3 k
  have hAm : Measurable A := (macSumMode_measurable ρ).comp measurable_fst
  have hWm : Measurable W := (measurable_pi_apply 0).comp measurable_fst
  have hNoise (k : Fin n) := macRandomized_noise_coordinate_preserving seedLaw k
  have hZm (k : Fin n) : Measurable (Z k) := (hNoise k).measurable
  have hZ (k : Fin n) : MemLp (Z k) 2 μ :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_measurePreserving (hNoise k)
  have hZero (k : Fin n) : ∫ z, Z k z ∂μ = 0 := by
    calc
      (∫ z, Z k z ∂μ) = ∫ x : ℝ, id x ∂(gaussianReal 0 1) := by
        rw [← (hNoise k).map_eq]
        exact (integral_map (hNoise k).aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = 0 := integral_id_gaussianReal
  have hUnit (k : Fin n) : ∫ z, Z k z ^ 2 ∂μ = 1 := by
    have hPow : Measurable (fun z : ℝ => z ^ 2) := measurable_id.pow_const 2
    rw [← integral_map (hNoise k).aemeasurable hPow.aestronglyMeasurable, (hNoise k).map_eq]
    exact standard_gaussian_second_moment
  have hVecLp (i : Fin 2) : MemLp (code.input ρ i) 2 μ :=
    code.input_memLp_of_finite_power seedLaw ρ i ((hBudget i).trans_lt ENNReal.ofReal_lt_top)
  have hLp (i : Fin 2) (k : Fin n) : MemLp (X i k) 2 μ :=
    macBlock_memLp_coordinate (hVecLp i) k
  have hInputZero (i : Fin 2) (k : Fin n) : ∫ z, X i k z ∂μ = 0 := by
    rw [macBlock_integral_coordinate ((hVecLp i).integrable one_le_two) k, hCenter i]
    rfl
  have hSignalZero (k : Fin n) : ∫ z, (X 0 k + X 1 k) z ∂μ = 0 := by
    rw [integral_add' ((hLp 0 k).integrable one_le_two) ((hLp 1 k).integrable one_le_two),
      hInputZero, hInputZero, zero_add]
  have hIndep (k : Fin n) : IndepFun (fun z => (A z, X 0 k z + X 1 k z)) (Z k) μ := by
    have hCoord : Measurable (fun x : MacBlock n => x k) :=
      (measurable_pi_apply k).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))
    exact (macRandomized_signal_modes_independent_noise seedLaw code ρ).comp
      (measurable_fst.prodMk (hCoord.comp (measurable_snd.comp measurable_snd))) hCoord
  have hP (i : Fin 2) := macRandomized_real_power_le hn seedLaw code ρ i hp (hBudget i)
  have hFactor (k : Fin n) :=
    macRandomized_input_conditional_product seedLaw code ρ k (hLp 0 k) (hLp 1 k)
  have hContract (k : Fin n) :=
    macRandomized_signal_prediction_contraction seedLaw code hCited hρ.le hρ₁.le k
      ((hLp 0 k).add (hLp 1 k)) (hSignalZero k)
  exact block_power_budget_of_conditional_moments hn hρ A W hAm hWm (X 0) (X 1) Z
    (hLp 0) (hLp 1) hZ hZm hIndep hZero hUnit (hP 0) (hP 1) hFactor hContract

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
