import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianAveragedEvidenceDerivative

/-! The observation-coordinate flux for the first Gaussian I-MMSE identity. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_pos gd_le pk sqn continuous_gd)

/-- The primitive used when transferring the observation derivative off the
density derivative and onto its logarithm. -/
def diagonalGaussianEntropyFlux {d : ℕ} (μ : Measure (Fin d → ℝ))
    (γ y : Fin d → ℝ) (i : Fin d) : ℝ :=
  let D := diagonalGaussianDrift γ
  let p := gaussianObservationEvidence μ D 1 y
  (∫ u, u i * gd 1 (y - D u) ∂μ) * (1 + log p)

/-- After the integration by parts, the entropy derivative has this
likelihood-weighted posterior mean expression. -/
def diagonalGaussianEntropyRiskExpression {d : ℕ} (μ : Measure (Fin d → ℝ))
    (γ y : Fin d → ℝ) (i : Fin d) : ℝ :=
  let D := diagonalGaussianDrift γ
  let p := gaussianObservationEvidence μ D 1 y
  let q := gaussianObservationPosterior μ D 1 y
  let m := ∫ u, u i ∂q
  p * m * (y i - sqrt (γ i) * m) / (2 * sqrt (γ i))

/-- The coordinate derivative of the flux equals the difference of the
likelihood-score and posterior-mean expressions for the output entropy derivative. -/
theorem hasDerivAt_diagonalGaussianEntropyFlux {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hCoord : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ)
    (γ y : Fin d → ℝ) (i : Fin d) (hγ : 0 < γ i) :
    HasDerivAt (fun r => diagonalGaussianEntropyFlux μ γ (Function.update y i r) i)
      (-(2 * sqrt (γ i)) *
        (diagonalGaussianEntropyRiskExpression μ γ y i +
          diagonalGaussianEvidenceEntropy_score μ γ y i)) (y i) := by
  let D := diagonalGaussianDrift γ
  let P (r : ℝ) := gaussianObservationEvidence μ D 1 (Function.update y i r)
  let N (r : ℝ) := ∫ u, u i * gd 1 (Function.update y i r - D u) ∂μ
  let K (u : Fin d → ℝ) := gd 1 (y - D u)
  let p := gaussianObservationEvidence μ D 1 y
  let q := gaussianObservationPosterior μ D 1 y
  let m := ∫ u, u i ∂q
  let gain := sqrt (γ i)
  let raw := ∫ u, diagonalGaussianScore γ y u i * K u ∂μ
  have hD := diagonalGaussianDrift_measurable γ
  have hMoment : Integrable (fun u => sqn (D u)) μ := by
    unfold sqn
    exact integrable_finsetSum _ fun j _ => ((hCoord j).const_smul (sqrt (γ j))).integrable_sq
  have hGain : 2 * gain ≠ 0 := mul_ne_zero (by norm_num) (sqrt_pos.mpr hγ).ne'
  have hp : 0 < p := gaussianObservationEvidence_pos μ hD hMoment zero_lt_one y
  have hK : Measurable K := (continuous_gd (n := d) 1).measurable.comp (measurable_const.sub hD)
  have hInt (f : (Fin d → ℝ) → ℝ) (hf : Integrable f μ) (hfM : Measurable f) :
      Integrable (fun u => f u * K u) μ := by
    refine (hf.norm.const_mul (exp (pk d 1))).mono'
      (hfM.mul hK).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [norm_mul, Real.norm_of_nonneg (gd_pos zero_lt_one _).le, mul_comm (exp (pk d 1))]
    exact mul_le_mul_of_nonneg_left (gd_le zero_lt_one _) (norm_nonneg _)
  have hU := (hCoord i).integrable (by norm_num)
  have hU₁ := hInt (fun u => u i) hU (measurable_pi_apply i)
  have hU₀ : Integrable K μ := by
    simpa only [one_mul] using hInt (fun _ => 1) (integrable_const _) measurable_const
  have hTilt : (∫ u, u i * K u ∂μ) = p * m := by
    rw [show m = _ from gaussianObservationPosterior_integral_eq_ratio μ hD hMoment
      zero_lt_one (fun u => u i) y]
    change _ = p * (_ / p)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  have hP₀ : P (y i) = p := by simp [P, p]
  have hN₀ : N (y i) = p * m := by simpa only [N, K, Function.update_eq_self] using hTilt
  have hP : HasDerivAt P (gain * (p * m) - y i * p) (y i) := by
    have h := hasDerivAt_gaussianLikelihood_observation_coordinate (μ := μ) hD
      (integrable_const (1 : ℝ)) y i
    have hId : (∫ u, -((y i - D u i) * K u) ∂μ) = gain * (p * m) - y i * p := by
      have hExpand : (fun u => -((y i - D u i) * K u)) =
          (fun u => gain * (u i * K u) - y i * K u) := by
        funext u
        change -((y i - gain * u i) * K u) = _
        ring
      rw [hExpand, integral_sub (hU₁.const_mul gain) (hU₀.const_mul (y i)),
        integral_const_mul, integral_const_mul, hTilt, show (∫ u, K u ∂μ) = p from rfl]
    simp only [one_mul] at h
    change HasDerivAt P (∫ u, -((y i - D u i) * K u) ∂μ) (y i) at h
    rw [hId] at h
    exact h
  have hN : HasDerivAt N (-(2 * gain * raw)) (y i) := by
    have h := hasDerivAt_gaussianLikelihood_observation_coordinate hD hU y i
    let V := ∫ u, -(u i * ((y i - D u i) * K u)) ∂μ
    change HasDerivAt N V (y i) at h
    have hScore := diagonalGaussian_rawScore_eq_neg_fluxDerivative (μ := μ) (f := fun _ => 1) γ y i
    change (∫ u, (1 : ℝ) * (diagonalGaussianScore γ y u i * K u) ∂μ) =
      -(∫ u, -(((1 : ℝ) * u i) * ((y i - D u i) * K u)) ∂μ) / (2 * gain) at hScore
    have hFlux : raw = -V / (2 * gain) := by simpa only [raw, V, one_mul] using hScore
    have hEq : V = -(2 * gain * raw) := by linarith only [(eq_div_iff hGain).mp hFlux]
    rw [hEq] at h
    exact h
  have hLog := (Real.hasDerivAt_log (show P (y i) ≠ 0 by rw [hP₀]; exact hp.ne')).comp (y i) hP
  have h := hN.mul ((hasDerivAt_const (y i) (1 : ℝ)).add hLog)
  change HasDerivAt (fun r => N r * (1 + log (P r))) _ (y i) at h
  simp only [Pi.add_apply, Function.comp_apply, hN₀, hP₀] at h
  change HasDerivAt (fun r => N r * (1 + log (P r))) _ (y i)
  convert h using 1
  change -(2 * gain) * (p * m * (y i - gain * m) / (2 * gain) + raw * (1 + log p)) =
    _ + (p * m) * (0 + ((p)⁻¹ * (gain * (p * m) - y i * p)))
  field_simp [hGain, (sqrt_pos.mpr hγ).ne', show gain ≠ 0 from (sqrt_pos.mpr hγ).ne', hp.ne']
  <;> ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
