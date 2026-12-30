import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorScore
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorRiskDerivative

/-! The posterior mean-square SNR derivative as a covariance square and an observation flux. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd sqn)

/-- The scalar observation flux whose derivative cancels the score terms
in the derivative of the posterior mean square. -/
def diagonalGaussianRiskFlux {d : ℕ} (μ : Measure (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) (γ y : Fin d → ℝ) (i : Fin d) : ℝ :=
  let D := diagonalGaussianDrift γ
  let m := ∫ u, f u ∂gaussianObservationPosterior μ D 1 y
  let K (u : Fin d → ℝ) := gd 1 (y - D u)
  2 * m * (∫ u, (f u * u i) * K u ∂μ) - m ^ 2 * ∫ u, u i * K u ∂μ

/-- The exact fixed-observation risk derivative differs from the
evidence-weighted squared posterior covariance by a coordinate derivative. -/
theorem hasDerivAt_diagonalGaussianRiskFlux {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hf : MemLp f 2 μ)
    (hCoord : ∀ i : Fin d, MemLp (fun u : Fin d → ℝ => u i) 2 μ)
    (γ y : Fin d → ℝ) (i : Fin d) (hγ : 0 < γ i) :
    let D := diagonalGaussianDrift γ
    let p := gaussianObservationEvidence μ D 1 y
    let q := gaussianObservationPosterior μ D 1 y
    let m := ∫ u, f u ∂q
    let a := ∫ u, u i ∂q
    let b := ∫ u, f u * u i ∂q
    let c := b - m * a
    let score (u : Fin d → ℝ) := diagonalGaussianScore γ y u i
    HasDerivAt (fun r => diagonalGaussianRiskFlux μ f γ (Function.update y i r) i)
      (2 * Real.sqrt (γ i) * p *
        (c ^ 2 - (2 * m * (∫ u, f u * score u ∂q) - m ^ 2 * ∫ u, score u ∂q))) (y i) := by
  intro D p q m a b c score
  let v (j : Fin d) : ℝ := if j = i then 1 else 0
  let M (r : ℝ) := ∫ u, f u ∂gaussianObservationPosterior μ D 1 (Function.update y i r)
  let U (r : ℝ) := ∫ u, u i * gd 1 (Function.update y i r - D u) ∂μ
  let V (r : ℝ) := ∫ u, (f u * u i) * gd 1 (Function.update y i r - D u) ∂μ
  let U' := ∫ u, -(u i * ((y i - D u i) * gd 1 (y - D u))) ∂μ
  let V' := ∫ u, -((f u * u i) * ((y i - D u i) * gd 1 (y - D u))) ∂μ
  have hD : Measurable D := diagonalGaussianDrift_measurable γ
  have hMoment : Integrable (fun u => sqn (D u)) μ := by
    unfold sqn
    exact integrable_finsetSum _ fun j _ => by
      change Integrable (fun u => (Real.sqrt (γ j) * u j) ^ 2) μ
      simpa only [mul_pow] using ((hCoord j).integrable_sq.const_mul ((Real.sqrt (γ j)) ^ 2))
  have hp : 0 < p := gaussianObservationEvidence_pos μ hD hMoment zero_lt_one y
  have hTilt (g : (Fin d → ℝ) → ℝ) :
      (∫ u, g u * gd 1 (y - D u) ∂μ) = p * ∫ u, g u ∂q := by
    rw [gaussianObservationPosterior_integral_eq_ratio μ hD hMoment zero_lt_one g y]
    change _ = p * (_ / p)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  have hUpdate (r : ℝ) : y + (r - y i) • v = Function.update y i r := by
    ext j
    by_cases hj : j = i
    · subst j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, ↓reduceIte, mul_one, Function.update_self]
      ring
    · simp [Pi.smul_apply, v, hj]
  have hDot (u : Fin d → ℝ) : (∑ j, D u j * v j) = Real.sqrt (γ i) * u i := by
    classical
    simp only [v, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp [D, diagonalGaussianDrift]
    · intro j _ hj
      simp only [ite_eq_right hj]
    · simp
  have hM : HasDerivAt M (Real.sqrt (γ i) * c) (y i) := by
    have h := hasDerivAt_gaussianPosterior_mean_observation μ hD hMoment hfm hf y v
    dsimp only at h
    simp_rw [hDot, mul_left_comm (f _) (Real.sqrt (γ i)), integral_const_mul] at h
    have hC : (Real.sqrt (γ i) * b - m * (Real.sqrt (γ i) * a)) = Real.sqrt (γ i) * c := by
      dsimp [c]
      ring
    change HasDerivAt _ (Real.sqrt (γ i) * b - m * (Real.sqrt (γ i) * a)) 0 at h
    rw [hC] at h
    have hShift : HasDerivAt (fun r : ℝ => r - y i) 1 (y i) :=
      (hasDerivAt_id (y i)).sub_const (y i)
    have hComp := h.comp_of_eq (y i) hShift (show 0 = y i - y i by simp)
    simp only [mul_one, Function.comp_def, hUpdate] at hComp
    exact hComp
  have hU : HasDerivAt U U' (y i) :=
    hasDerivAt_gaussianLikelihood_observation_coordinate hD ((hCoord i).integrable (by norm_num)) y i
  have hV : HasDerivAt V V' (y i) :=
    hasDerivAt_gaussianLikelihood_observation_coordinate hD (hf.integrable_mul (hCoord i)) y i
  have hU₀ : U (y i) = p * a := by simpa [U, a] using hTilt (fun u => u i)
  have hV₀ : V (y i) = p * b := by simpa [V, b] using hTilt (fun u => f u * u i)
  have hM₀ : M (y i) = m := by simp [M, m, q]
  have hUFlux :
      -(U') / (2 * Real.sqrt (γ i)) = p * ∫ u, score u ∂q := by
    rw [← hTilt score]
    exact (by
      simpa only [one_mul] using
        (diagonalGaussian_rawScore_eq_neg_fluxDerivative (μ := μ) (f := fun _ => 1) γ y i).symm)
  have hVFlux :
      -(V') / (2 * Real.sqrt (γ i)) = p * ∫ u, f u * score u ∂q := by
    rw [← hTilt (fun u => f u * score u)]
    simpa only [V', D, score, ← mul_assoc] using
      (diagonalGaussian_rawScore_eq_neg_fluxDerivative (μ := μ) (f := f) γ y i).symm
  have hGain : 2 * Real.sqrt (γ i) ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hγ).ne'
  have hUDeriv : U' = -(2 * Real.sqrt (γ i) * (p * ∫ u, score u ∂q)) := by
    have h := (div_eq_iff hGain).mp hUFlux
    linarith only [h]
  have hVDeriv : V' = -(2 * Real.sqrt (γ i) * (p * ∫ u, f u * score u ∂q)) := by
    have h := (div_eq_iff hGain).mp hVFlux
    linarith only [h]
  have hFlux := (((hM.const_mul 2).mul hV).sub ((hM.pow 2).mul hU))
  have hMPow : (M ^ (2 : ℕ)) (y i) = m ^ 2 :=
    congrArg (fun r : ℝ => r ^ 2) hM₀
  rw [hMPow, hM₀, hU₀, hV₀, hUDeriv, hVDeriv] at hFlux
  have hFun : (fun r => diagonalGaussianRiskFlux μ f γ (Function.update y i r) i) =
      (fun r => 2 * M r) * V - M ^ 2 * U := by
    funext r
    rfl
  rw [hFun]
  convert hFlux using 1
  dsimp only [c]
  ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
