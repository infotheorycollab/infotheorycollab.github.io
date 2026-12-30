import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorContinuity

/-! Polynomial score formulas in the Gaussian channel amplitude coordinates. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd sqn)

def amplitudeGaussianDrift {d : ℕ} (c u : Fin d → ℝ) : Fin d → ℝ := fun i => c i * u i

theorem amplitudeGaussianDrift_measurable {d : ℕ} (c : Fin d → ℝ) :
    Measurable (amplitudeGaussianDrift c) := by
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun u : Fin d → ℝ => c i * u i)
  exact (measurable_pi_apply (X := fun _ : Fin d => ℝ) i).const_mul (c i)

def amplitudeGaussianScore {d : ℕ} (c y u : Fin d → ℝ) (i : Fin d) : ℝ :=
  (y i - c i * u i) * u i

/-- Changing a single amplitude gives a polynomial score in the input and
observation, without any denominator depending on the amplitude. -/
theorem hasDerivAt_amplitudeGaussian_weightedIntegral {d : ℕ} {μ : Measure (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℝ} (hf : Integrable f μ)
    (c y : Fin d → ℝ) (i : Fin d) (hfi : Integrable (fun u => ‖f u‖ * |u i|) μ) :
    HasDerivAt
      (fun r => ∫ u, f u * gd 1 (y - amplitudeGaussianDrift (Function.update c i r) u) ∂μ)
      (∫ u, f u * (amplitudeGaussianScore c y u i * gd 1 (y - amplitudeGaussianDrift c u)) ∂μ) (c i) := by
  let base (u : Fin d → ℝ) := y - amplitudeGaussianDrift (Function.update c i 0) u
  let speed (u : Fin d → ℝ) (j : Fin d) := if j = i then -u j else 0
  have hBase : Measurable base := measurable_const.sub (amplitudeGaussianDrift_measurable _)
  have hSpeed : Measurable speed := measurable_pi_iff.mpr fun j => by
    by_cases h : j = i
    · simpa only [speed, h, ↓reduceIte, Function.comp_def] using
        (measurable_neg.comp (measurable_pi_apply (X := fun _ : Fin d => ℝ) j))
    · simp only [speed, h, if_false]
      exact measurable_const
  have hAbs (u : Fin d → ℝ) : (∑ j, |speed u j|) = |u i| := by
    simp only [speed, apply_ite abs, abs_neg, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hF : Integrable (fun u => ‖f u‖ * ∑ j, |speed u j|) μ := by simpa only [hAbs] using hfi
  have hObs (r : ℝ) (u : Fin d → ℝ) :
      base u + r • speed u = y - amplitudeGaussianDrift (Function.update c i r) u := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [base, speed, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        amplitudeGaussianDrift, Function.update_self, zero_mul, sub_zero, ↓reduceIte]
      ring
    · simp [base, speed, Pi.smul_apply, amplitudeGaussianDrift, Function.update_of_ne hj, hj]
  have hDot (u : Fin d → ℝ) :
      -(∑ j, (y - amplitudeGaussianDrift c u) j * speed u j) = amplitudeGaussianScore c y u i := by
    simp only [speed, mul_ite, mul_neg, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      neg_neg, Pi.sub_apply, amplitudeGaussianDrift, amplitudeGaussianScore]
  have h := hasDerivAt_gaussianLikelihood_moment_line hBase hSpeed hf hF (c i)
  simpa only [hObs, Function.update_eq_self, hDot] using h

/-- The derivative of a normalized posterior moment is its conditional
covariance with the polynomial amplitude score. -/
theorem hasDerivAt_amplitudeGaussian_posteriorMoment {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {f : (Fin d → ℝ) → ℝ} (hf : Integrable f μ)
    (c y : Fin d → ℝ) (i : Fin d) (hi : Integrable (fun u => |u i|) μ)
    (hfi : Integrable (fun u => ‖f u‖ * |u i|) μ)
    (hCoord : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ) :
    let q := gaussianObservationPosterior μ (amplitudeGaussianDrift c) 1 y
    let g (u : Fin d → ℝ) := amplitudeGaussianScore c y u i
    HasDerivAt
      (fun r => ∫ u, f u ∂gaussianObservationPosterior μ
        (amplitudeGaussianDrift (Function.update c i r)) 1 y)
      ((∫ u, f u * g u ∂q) - (∫ u, f u ∂q) * (∫ u, g u ∂q)) (c i) := by
  intro q g
  let D (r : ℝ) := amplitudeGaussianDrift (Function.update c i r)
  let M (r : ℝ) := ∫ u, f u * gd 1 (y - D r u) ∂μ
  let P (r : ℝ) := gaussianObservationEvidence μ (D r) 1 y
  let p := P (c i)
  have hBase : D (c i) = amplitudeGaussianDrift c := by simp [D]
  have hMoment (r : ℝ) : Integrable (fun u => sqn (D r u)) μ := by
    unfold sqn
    exact integrable_finsetSum _ fun j _ =>
      ((hCoord j).const_smul (Function.update c i r j)).integrable_sq
  have hD₂ : Integrable (fun u => sqn (amplitudeGaussianDrift c u)) μ := by
    simpa only [hBase] using hMoment (c i)
  have hp : 0 < p := by
    simpa only [p, P, hBase] using gaussianObservationEvidence_pos μ
      (amplitudeGaussianDrift_measurable c) hD₂ zero_lt_one y
  have hTilt (F : (Fin d → ℝ) → ℝ) :
      (∫ u, F u * gd 1 (y - amplitudeGaussianDrift c u) ∂μ) = p * ∫ u, F u ∂q := by
    rw [gaussianObservationPosterior_integral_eq_ratio μ (amplitudeGaussianDrift_measurable c)
      hD₂ zero_lt_one F y]
    rw [show gaussianObservationEvidence μ (amplitudeGaussianDrift c) 1 y = p by simp [p, P, hBase],
      ← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  have hNum : HasDerivAt M (p * ∫ u, f u * g u ∂q) (c i) := by
    simpa only [← hTilt (fun u => f u * g u), mul_assoc, g, M, D] using
      hasDerivAt_amplitudeGaussian_weightedIntegral hf c y i hfi
  have hDen : HasDerivAt P (p * ∫ u, g u ∂q) (c i) := by
    simpa only [P, D, gaussianObservationEvidence, one_mul, g, ← hTilt g] using
      hasDerivAt_amplitudeGaussian_weightedIntegral (integrable_const (1 : ℝ)) c y i
        (by simpa using hi)
  have hM₀ : M (c i) = p * ∫ u, f u ∂q := by simpa only [M, hBase] using hTilt f
  have h := hNum.div hDen hp.ne'
  rw [hM₀] at h
  change HasDerivAt (fun r => M r / P r) _ (c i) at h
  have hEq (r : ℝ) : (∫ u, f u ∂gaussianObservationPosterior μ (D r) 1 y) = M r / P r :=
    gaussianObservationPosterior_integral_eq_ratio μ (amplitudeGaussianDrift_measurable _) (hMoment r)
      zero_lt_one f y
  rw [show (fun r => ∫ u, f u ∂gaussianObservationPosterior μ
      (amplitudeGaussianDrift (Function.update c i r)) 1 y) = fun r => M r / P r from funext hEq]
  convert h using 1
  change _ = ((p * (∫ u, f u * g u ∂q)) * p -
    (p * (∫ u, f u ∂q)) * (p * (∫ u, g u ∂q))) / p ^ 2
  field_simp [hp.ne']
  <;> ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
