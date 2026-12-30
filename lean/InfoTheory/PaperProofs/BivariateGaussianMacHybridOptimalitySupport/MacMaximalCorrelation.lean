import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.CitedMaximalCorrelation
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.MacPredictionTower

/-! Applying the cited Gaussian contraction to actual randomized encoder signals. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
  (condExp_comp_of_measurePreserving)

private theorem macRandomized_mode_prediction_contraction {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)]
    (hCited : GaussianTensorizedMaximalCorrelation.{0}) {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (f : MacBlock n → ℝ) (hf : Measurable f)
    (hLp : MemLp (fun z => f (macSumMode ρ z.1)) 2 (macRandomizedLaw n seedLaw))
    (hZero : ∫ z, f (macSumMode ρ z.1) ∂macRandomizedLaw n seedLaw = 0) :
    let μ := macRandomizedLaw n seedLaw
    let X : MacLatents n × MacSeeds R → ℝ := fun z => f (macSumMode ρ z.1)
    (∫ z, μ[X | MeasurableSpace.comap (fun z : MacLatents n × MacSeeds R => z.1 0) inferInstance] z ^ 2 ∂μ) ≤ (2 * ρ / a ρ) * ∫ z, X z ^ 2 ∂μ := by
  intro μ X
  dsimp only
  let ν := macLatentLaw n
  let L := f ∘ macSumMode (n := n) ρ
  let W := fun z : MacLatents n => z 0
  let G := ν[L | MeasurableSpace.comap W inferInstance]
  have hP : MeasurePreserving (Prod.fst : MacLatents n × MacSeeds R → MacLatents n) μ ν :=
    macRandomizedLaw_fst_preserving n seedLaw
  have hLm : Measurable L := hf.comp (macSumMode_measurable ρ)
  have hL : MemLp L 2 ν := by
    rw [← hP.map_eq, memLp_map_measure_iff hLm.aestronglyMeasurable hP.aemeasurable]
    exact hLp
  have hPullIntegral (g : MacLatents n → ℝ) (hg : AEStronglyMeasurable g ν) :
      (∫ z, g z.1 ∂μ) = ∫ w, g w ∂ν := by
    have hgm : AEStronglyMeasurable g (μ.map Prod.fst) := hP.map_eq.symm ▸ hg
    rw [← integral_map hP.aemeasurable hgm, hP.map_eq]
  have hLZero : ∫ z, L z ∂ν = 0 := by
    rw [← hPullIntegral L hL.aestronglyMeasurable]
    exact hZero
  have hPred := macSumCommon_prediction_contraction hCited h₀ h₁ f hf hL hLZero
  have hPullback := condExp_comp_of_measurePreserving hP
    (measurable_pi_apply (0 : Fin 4)).comap_le (hL.integrable one_le_two)
  have hAE : (fun z => μ[X | MeasurableSpace.comap (fun z : MacLatents n × MacSeeds R => z.1 0) inferInstance] z ^ 2) =ᵐ[μ] fun z => G z.1 ^ 2 := by
    have hCond : μ[X | MeasurableSpace.comap (fun z : MacLatents n × MacSeeds R => z.1 0) inferInstance] =ᵐ[μ] G ∘ Prod.fst := by
      simpa only [G, W, X, L, MeasurableSpace.comap_comp, Function.comp_def] using hPullback
    filter_upwards [hCond] with z hz
    rw [hz]
    rfl
  have hG : MemLp G 2 ν := hL.condExp one_le_two
  rw [integral_congr_ae hAE,
    hPullIntegral _ hG.integrable_sq.aestronglyMeasurable]
  change (∫ z, G z ^ 2 ∂ν) ≤ (2 * ρ / a ρ) * ∫ z, L z.1 ^ 2 ∂μ
  rw [hPullIntegral _ hL.integrable_sq.aestronglyMeasurable]
  exact hPred

/-- The contraction in the converse, in terms of an actual encoder sum
coordinate and the two observed Gaussian modes. -/
theorem macRandomized_signal_prediction_contraction {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (code : RandomizedGaussianMacCode n R)
    (hCited : GaussianTensorizedMaximalCorrelation.{0}) {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (k : Fin n)
    (hL : MemLp (fun z => (code.input ρ 0 z + code.input ρ 1 z) k) 2 (macRandomizedLaw n seedLaw))
    (hZero : ∫ z, (code.input ρ 0 z + code.input ρ 1 z) k ∂macRandomizedLaw n seedLaw = 0) :
    let μ := macRandomizedLaw n seedLaw
    let A : MacLatents n × MacSeeds R → MacBlock n := fun z => macSumMode ρ z.1
    let W : MacLatents n × MacSeeds R → MacBlock n := fun z => z.1 0
    let L := fun z => (code.input ρ 0 z + code.input ρ 1 z) k
    (∫ z, μ[L | MeasurableSpace.comap W inferInstance] z ^ 2 ∂μ) ≤
      (2 * ρ / a ρ) * ∫ z, μ[L | MeasurableSpace.comap A inferInstance] z ^ 2 ∂μ := by
  have hA : Measurable (fun z : MacLatents n × MacSeeds R => macSumMode ρ z.1) :=
    (macSumMode_measurable ρ).comp measurable_fst
  have hTower := macRandomized_signal_prediction_tower seedLaw code ρ k (hL.integrable one_le_two)
  exact prediction_contraction_of_factors hA hL hZero hTower
    (macRandomized_mode_prediction_contraction seedLaw hCited h₀ h₁)

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
