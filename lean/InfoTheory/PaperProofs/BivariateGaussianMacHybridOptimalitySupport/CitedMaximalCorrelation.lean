import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ModeMarginals
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.MaximalCorrelationProjection

/-! The cited Gaussian and tensorized maximal-correlation results, with the
actual Gaussian source moments supplied separately. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- Squared maximal correlation for independent Gaussian coordinate pairs.
For the Gaussian case and the product step, see Lapidoth–Tinguely (2010),
Appendix B, Lemma B.3 and Theorem B.1, which attribute them to Rozanov and
Witsenhausen. The covariance conditions express the product Gaussian law. -/
def GaussianTensorizedMaximalCorrelation : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (A W : Ω → MacBlock n) (aVar wVar cross : ℝ),
    0 < aVar → 0 < wVar →
    HasGaussianLaw (fun z => (A z, W z)) μ →
    (∀ v, ∫ z, ⟪v, A z⟫_ℝ ∂μ = 0) →
    (∀ v, ∫ z, ⟪v, W z⟫_ℝ ∂μ = 0) →
    (∀ v w, cov[fun z => ⟪v, A z⟫_ℝ, fun z => ⟪w, A z⟫_ℝ; μ] = aVar * ⟪v, w⟫_ℝ) →
    (∀ v w, cov[fun z => ⟪v, W z⟫_ℝ, fun z => ⟪w, W z⟫_ℝ; μ] = wVar * ⟪v, w⟫_ℝ) →
    (∀ v w, cov[fun z => ⟪v, A z⟫_ℝ, fun z => ⟪w, W z⟫_ℝ; μ] = cross * ⟪v, w⟫_ℝ) →
    ∀ f g : MacBlock n → ℝ, Measurable f → Measurable g →
      MemLp (f ∘ A) 2 μ → MemLp (g ∘ W) 2 μ →
      (∫ z, f (A z) ∂μ) = 0 → (∫ z, g (W z) ∂μ) = 0 →
      (∫ z, f (A z) * g (W z) ∂μ) ^ 2 ≤
        (cross ^ 2 / (aVar * wVar)) * (∫ z, f (A z) ^ 2 ∂μ) * (∫ z, g (W z) ^ 2 ∂μ)

/-- The stated (2ρ/a) contraction for the actual sum and common Gaussian
blocks. All mean and covariance identifications are proved from their laws. -/
theorem macSumCommon_prediction_contraction {n : ℕ}
    (hCited : GaussianTensorizedMaximalCorrelation.{0}) {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (f : MacBlock n → ℝ) (hf : Measurable f)
    (hLp : MemLp (f ∘ macSumMode ρ) 2 (macLatentLaw n))
    (hMean : ∫ z, f (macSumMode ρ z) ∂macLatentLaw n = 0) :
    (∫ z, (macLatentLaw n)[f ∘ macSumMode ρ |
      MeasurableSpace.comap (fun z : MacLatents n => z 0) inferInstance] z ^ 2 ∂macLatentLaw n) ≤
      (2 * ρ / a ρ) * ∫ z, f (macSumMode ρ z) ^ 2 ∂macLatentLaw n := by
  let A := macSumMode (n := n) ρ
  let W := fun z : MacLatents n => z 0
  have hA : A = macLinear (macSumWeights ρ) := funext (macSumMode_eq_linear ρ)
  have hW : W = macLinear macCommonWeights := funext macCommon_eq_linear
  have ha : 0 < a ρ := by unfold a; positivity
  have hGaussian : HasGaussianLaw (fun z => (A z, W z)) (macLatentLaw n) := by
    rw [hA, hW]
    exact macLinear_pair_gaussian _ _
  have hMeanA (v : MacBlock n) : ∫ z, ⟪v, A z⟫_ℝ ∂macLatentLaw n = 0 := by
    rw [hA, macLinear_inner_integral]
  have hMeanW (v : MacBlock n) : ∫ z, ⟪v, W z⟫_ℝ ∂macLatentLaw n = 0 := by
    rw [hW, macLinear_inner_integral]
  have hAA (v w : MacBlock n) :
      cov[fun z => ⟪v, A z⟫_ℝ, fun z => ⟪w, A z⟫_ℝ; macLatentLaw n] = a ρ * ⟪v, w⟫_ℝ := by
    rw [hA, macLinear_covariance, ← Finset.sum_mul]
    simpa only [pow_two] using congrArg (· * ⟪v, w⟫_ℝ) (macSumWeights_sq_sum h₀ h₁)
  have hWW (v w : MacBlock n) :
      cov[fun z => ⟪v, W z⟫_ℝ, fun z => ⟪w, W z⟫_ℝ; macLatentLaw n] = 1 * ⟪v, w⟫_ℝ := by
    rw [hW, macLinear_covariance, ← Finset.sum_mul]
    simp [macCommonWeights]
  have hScale : 0 ≤ 2 * ρ / a ρ := by positivity
  apply prediction_energy_le_of_correlation (measurable_pi_apply 0) hLp hMean hScale
  intro g hg hG hGZero
  have h := hCited (macLatentLaw n) A W (a ρ) 1 (Real.sqrt (2 * ρ)) ha (by norm_num)
    hGaussian hMeanA hMeanW hAA hWW (macSumCommon_covariance ρ) f g hf hg hLp hG hMean hGZero
  simpa only [A, W, Function.comp_def, Real.sq_sqrt (show 0 ≤ 2 * ρ by positivity), mul_one] using h

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
