import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMmseContinuity

/-! Observation derivatives of normalized Gaussian posterior moments. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd sqn)

/-- Differentiating a normalized Gaussian posterior mean in an observation
direction gives its conditional covariance with the drift in that direction. -/
theorem hasDerivAt_gaussianPosterior_mean_observation {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ)
    {f : A → ℝ} (hf : Measurable f) (hF : MemLp f 2 μ) (y v : Fin n → ℝ) :
    let q := gaussianObservationPosterior μ drift 1 y
    let g (x : A) := ∑ i, drift x i * v i
    HasDerivAt (fun r : ℝ => ∫ x, f x ∂gaussianObservationPosterior μ drift 1 (y + r • v))
      ((∫ x, f x * g x ∂q) - (∫ x, f x ∂q) * ∫ x, g x ∂q) 0 := by
  intro q g
  let c := ∑ i, y i * v i
  let p := gaussianObservationEvidence μ drift 1 y
  let p' (r : ℝ) := gaussianObservationEvidence μ drift 1 (y + r • v)
  let F (r : ℝ) := ∫ x, f x * gd 1 (y + r • v - drift x) ∂μ
  let a := ∫ x, f x ∂q
  let b := ∫ x, g x ∂q
  let d := ∫ x, f x * g x ∂q
  have hp : 0 < p := gaussianObservationEvidence_pos μ hDrift hMoment zero_lt_one y
  have hq : IsProbabilityMeasure q := gaussianObservationPosterior_isProbability μ hDrift hMoment zero_lt_one y
  letI : IsProbabilityMeasure q := hq
  have hDriftCoord (i : Fin n) : MemLp (fun x => drift x i) 2 μ := by
    have h := (measurable_pi_apply i).comp hDrift
    apply (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
    exact hMoment.mono' (h.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (drift x j)) (Finset.mem_univ i))
  have hg : Measurable g := by
    have hCoord (i : Fin n) : Measurable (fun x => drift x i * v i) :=
      ((measurable_pi_apply i).comp hDrift).mul_const _
    unfold g
    fun_prop
  have hG : MemLp g 2 μ := by
    unfold g
    refine memLp_finsetSum Finset.univ fun i _ => ?_
    exact (hDriftCoord i).mul_const (v i)
  have hFq : MemLp f 2 q := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    (gaussianObservationPosterior_integrable μ hDrift hMoment zero_lt_one hF.integrable_sq y)
  have hGq : MemLp g 2 q := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    (gaussianObservationPosterior_integrable μ hDrift hMoment zero_lt_one hG.integrable_sq y)
  have hA : Integrable f q := hFq.integrable (by norm_num)
  have hB : Integrable g q := hGq.integrable (by norm_num)
  have hD : Integrable (fun x => f x * g x) q := hFq.integrable_mul hGq
  have hTilt (h : A → ℝ) : (∫ x, h x * gd 1 (y - drift x) ∂μ) = p * ∫ x, h x ∂q := by
    rw [gaussianObservationPosterior_integral_eq_ratio μ hDrift hMoment zero_lt_one h y]
    change _ = p * (_ / p)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  have hF₀ : F 0 = p * a := by
    simpa only [F, a, zero_smul, add_zero] using hTilt f
  have hp₀ : p' 0 = p := by simp [p', p]
  have hEq (r : ℝ) (x : A) : (y - drift x) + r • v = y + r • v - drift x := by abel
  have hDot (x : A) : -(∑ i, (y - drift x) i * v i) = g x - c := by
    simp only [g, c, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, neg_sub]
  have hLine (h : A → ℝ) (hh : Integrable h μ) :
      HasDerivAt (fun r : ℝ => ∫ x, h x * gd 1 (y + r • v - drift x) ∂μ)
        (p * ∫ x, h x * (g x - c) ∂q) 0 := by
    have hv : Measurable (fun _ : A => v) := measurable_const
    have hWeighted : Integrable (fun x => ‖h x‖ * ∑ i, |v i|) μ := hh.norm.mul_const _
    have hBaseObs : Measurable (fun x : A => y - drift x) := measurable_const.sub hDrift
    have hBase := hasDerivAt_gaussianLikelihood_moment_line hBaseObs hv hh hWeighted 0
    have hDerivative :
        (∫ x, h x * (-(∑ i, ((y - drift x) + (0 : ℝ) • v) i * v i) *
          gd 1 ((y - drift x) + (0 : ℝ) • v)) ∂μ) =
          p * ∫ x, h x * (g x - c) ∂q := by
      simp_rw [zero_smul, add_zero, hDot, ← mul_assoc]
      exact hTilt _
    rw [hDerivative] at hBase
    simpa only [hEq] using hBase
  have hNum : HasDerivAt F (p * (d - c * a)) 0 := by
    have h := hLine f (hF.integrable (by norm_num))
    have hMean : (∫ x, f x * (g x - c) ∂q) = d - c * a := by
      simp_rw [mul_sub, mul_comm (f _) c]
      rw [integral_sub hD (hA.const_mul c), integral_const_mul]
    rwa [hMean] at h
  have hDen : HasDerivAt p' (p * (b - c)) 0 := by
    have h := hLine (fun _ => 1) (integrable_const _)
    simp_rw [one_mul] at h
    rw [integral_sub hB (integrable_const c)] at h
    simpa [p', gaussianObservationEvidence, b] using h
  have hRatio := hNum.div hDen (show p' 0 ≠ 0 by rw [hp₀]; exact hp.ne')
  rw [hF₀, hp₀] at hRatio
  have hSimplify : (p * (d - c * a) * p - (p * a) * (p * (b - c))) / p ^ 2 = d - a * b := by
    field_simp [hp.ne']
    ring
  rw [hSimplify] at hRatio
  have hFun : (fun r : ℝ => ∫ x, f x ∂gaussianObservationPosterior μ drift 1 (y + r • v)) =
      fun r => F r / p' r := by
    funext r
    exact gaussianObservationPosterior_integral_eq_ratio μ hDrift hMoment zero_lt_one f (y + r • v)
  rw [hFun]
  exact hRatio

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
