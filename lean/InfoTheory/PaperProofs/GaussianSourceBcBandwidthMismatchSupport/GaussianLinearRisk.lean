import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEstimators

/-! Affine refinement of a source estimate with Gaussian side information. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

set_option maxHeartbeats 600000 in
/-- The affine refinement of a source estimator by independent standard
Gaussian source observations has error `D / (1 + t D)`. -/
theorem integral_sourceEstimator_linearRefinement {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {k : ℕ} (hk : 0 < k)
    {S U V : Ω → Fin k → ℝ} (hS : Measurable S) (hU : Measurable U) (hV : Measurable V)
    (hDist : Integrable (fun ω => vecNormSq (S ω - U ω)) μ)
    (hV2 : Integrable (fun ω => vecNormSq (V ω)) μ)
    (hIndep : IndepFun (fun ω => S ω - U ω) V μ) (hVMean : ∀ i, ∫ ω, V ω i ∂μ = 0)
    (hVEnergy : (∫ ω, vecNormSq (V ω) ∂μ) = (k : ℝ)) {t : ℝ} (ht : 0 ≤ t)
    {D : ℝ} (hDistVal : (∫ ω, vecNormSq (S ω - U ω) ∂μ) / (k : ℝ) = D) :
    (∫ ω, vecNormSq (S ω - ((1 + t * D)⁻¹ • U ω +
      (Real.sqrt t * D / (1 + t * D)) • (Real.sqrt t • S ω + V ω))) ∂μ) / (k : ℝ) =
      D / (1 + t * D) := by
  let E (ω : Ω) := S ω - U ω
  let β := -(Real.sqrt t * D)
  let a := (1 + t * D)⁻¹
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hD : 0 ≤ D := hDistVal ▸ div_nonneg (integral_nonneg fun _ => vecNormSq_nonneg _) hk₀.le
  have hd : 0 < 1 + t * D := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht hD)
  have hErr (ω : Ω) : S ω - ((1 + t * D)⁻¹ • U ω +
      (Real.sqrt t * D / (1 + t * D)) • (Real.sqrt t • S ω + V ω)) = a • (E ω + β • V ω) := by
    funext i
    change S ω i - ((1 + t * D)⁻¹ * U ω i +
      (Real.sqrt t * D / (1 + t * D)) * (Real.sqrt t * S ω i + V ω i)) =
        (1 + t * D)⁻¹ * (S ω i - U ω i + (-(Real.sqrt t * D)) * V ω i)
    field_simp [hd.ne']
    nlinarith only [congrArg (fun a : ℝ => a * D * S ω i) (Real.sq_sqrt ht)]
  have hScaledV : Integrable (fun ω => vecNormSq (β • V ω)) μ := by
    simp_rw [vecNormSq_smul]
    exact hV2.const_mul _
  have hScaledMean (i : Fin k) : (∫ ω, (β • V ω) i ∂μ) = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hVMean, mul_zero]
  have hSum := integral_vecNormSq_add_of_independent (hS.sub hU) (hV.const_smul β)
    (hIndep.comp measurable_id (measurable_const_smul β)) hDist hScaledV hScaledMean
  change (∫ ω, vecNormSq (E ω + β • V ω) ∂μ) =
    (∫ ω, vecNormSq (E ω) ∂μ) + (∫ ω, vecNormSq (β • V ω) ∂μ) at hSum
  have hDIntegral : (∫ ω, vecNormSq (E ω) ∂μ) = D * (k : ℝ) :=
    (div_eq_iff hk₀.ne').mp hDistVal
  have hScaleIntegral : (∫ ω, vecNormSq (β • V ω) ∂μ) = β ^ 2 * (k : ℝ) := by
    simp_rw [vecNormSq_smul]
    rw [integral_const_mul, hVEnergy]
  calc
    _ = (a ^ 2 * (∫ ω, vecNormSq (E ω + β • V ω) ∂μ)) / (k : ℝ) := by
      congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun ω => ?_
      change vecNormSq (S ω - ((1 + t * D)⁻¹ • U ω +
          (Real.sqrt t * D / (1 + t * D)) • (Real.sqrt t • S ω + V ω))) =
        a ^ 2 * vecNormSq (E ω + β • V ω)
      rw [hErr, vecNormSq_smul]
    _ = _ := by
      rw [hSum, hDIntegral, hScaleIntegral]
      dsimp only [a, β]
      rw [neg_pow_two, mul_pow, Real.sq_sqrt ht]
      field_simp [hd.ne', hk₀.ne']
      <;> ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
