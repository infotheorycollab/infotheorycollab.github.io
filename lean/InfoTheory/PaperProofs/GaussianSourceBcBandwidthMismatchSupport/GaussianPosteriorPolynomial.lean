import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianAmplitudeDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMonomialMoments
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMmseContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.PosteriorPolynomialDifferentiation
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Likelihood-weighted posterior polynomials are closed under each Gaussian amplitude derivative. -/

noncomputable section

open MeasureTheory ProbabilityTheory MvPolynomial

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd sqn)

inductive GaussianPosteriorVariable (d : ℕ)
  | amplitude (i : Fin d)
  | observation (i : Fin d)
  | moment (m : Fin d → ℕ)

def gaussianAmplitudePolynomialInput {d : ℕ} (μ : Measure (Fin d → ℝ)) (c y : Fin d → ℝ) :
    GaussianPosteriorVariable d → ℝ
  | .amplitude i => c i
  | .observation i => y i
  | .moment m =>
      ∫ u, gaussianInputMonomial m u ∂gaussianObservationPosterior μ (amplitudeGaussianDrift c) 1 y

def gaussianAmplitudeScorePolynomial {d : ℕ} (i : Fin d) : MvPolynomial (GaussianPosteriorVariable d) ℝ :=
  X (.observation i) * X (.moment (Pi.single i 1)) -
    X (.amplitude i) * X (.moment (Pi.single i 2))

def gaussianAmplitudeVariableDerivative {d : ℕ} (i : Fin d) :
    GaussianPosteriorVariable d → MvPolynomial (GaussianPosteriorVariable d) ℝ
  | .amplitude j => if j = i then 1 else 0
  | .observation _ => 0
  | .moment m =>
      X (.observation i) * X (.moment (m + Pi.single i 1)) -
        X (.amplitude i) * X (.moment (m + Pi.single i 2)) -
        X (.moment m) * gaussianAmplitudeScorePolynomial i

/-- The family whose observation integrals include the average squared
posterior mean and all its higher amplitude derivatives. -/
def gaussianAmplitudeWeightedPolynomial {d : ℕ} (μ : Measure (Fin d → ℝ))
    (p : MvPolynomial (GaussianPosteriorVariable d) ℝ) (c y : Fin d → ℝ) : ℝ :=
  gaussianObservationEvidence μ (amplitudeGaussianDrift c) 1 y *
    eval (gaussianAmplitudePolynomialInput μ c y) p

private theorem gaussianAmplitudeMoment_score_eq {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] {a : ℝ}
    (ha : 0 < a) (hExp : Integrable (fun u => Real.exp (a * sqn u)) μ)
    (c y : Fin d → ℝ) (i : Fin d) (m : Fin d → ℕ)
    (hD₂ : Integrable (fun u => sqn (amplitudeGaussianDrift c u)) μ) :
    let Q := gaussianObservationPosterior μ (amplitudeGaussianDrift c) 1 y
    let M (r : Fin d → ℕ) := ∫ u, gaussianInputMonomial r u ∂Q
    (∫ u, gaussianInputMonomial m u * amplitudeGaussianScore c y u i ∂Q) =
      y i * M (m + Pi.single i 1) - c i * M (m + Pi.single i 2) := by
  intro Q M
  have hInt (r : Fin d → ℕ) : Integrable (gaussianInputMonomial r) Q :=
    gaussianObservationPosterior_integrable μ (amplitudeGaussianDrift_measurable c)
      hD₂ zero_lt_one (gaussianInputMonomial_integrable ha hExp r) y
  have hPoint (u : Fin d → ℝ) :
      gaussianInputMonomial m u * amplitudeGaussianScore c y u i =
        y i * gaussianInputMonomial (m + Pi.single i 1) u -
          c i * gaussianInputMonomial (m + Pi.single i 2) u := by
    rw [gaussianInputMonomial_add, gaussianInputMonomial_add, gaussianInputMonomial_single,
      gaussianInputMonomial_single, pow_one]
    unfold amplitudeGaussianScore
    ring
  simp_rw [hPoint]
  rw [integral_sub ((hInt _).const_mul (y i)) ((hInt _).const_mul (c i)), integral_const_mul,
    integral_const_mul]

/-- For every likelihood-weighted posterior polynomial and every amplitude
coordinate, a fixed posterior polynomial represents its derivative. -/
theorem exists_hasDerivAt_gaussianAmplitudeWeightedPolynomial {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hCoord : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ)
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => Real.exp (a * sqn u)) μ)
    (i : Fin d) (p : MvPolynomial (GaussianPosteriorVariable d) ℝ) :
    ∃ q : MvPolynomial (GaussianPosteriorVariable d) ℝ, ∀ c y : Fin d → ℝ,
      HasDerivAt
        (fun r => gaussianAmplitudeWeightedPolynomial μ p (Function.update c i r) y)
        (gaussianAmplitudeWeightedPolynomial μ q c y) (c i) := by
  let A := (Fin d → ℝ) × (Fin d → ℝ)
  let z (a : A) (r : ℝ) := gaussianAmplitudePolynomialInput μ (Function.update a.1 i r) a.2
  let w (a : A) (r : ℝ) := gaussianObservationEvidence μ (amplitudeGaussianDrift (Function.update a.1 i r)) 1 a.2
  let x (a : A) := a.1 i
  have hi : Integrable (fun u : Fin d → ℝ => |u i|) μ := by
    simpa only [Real.norm_eq_abs] using ((hCoord i).integrable (by norm_num)).norm
  have hMoment (c : Fin d → ℝ) : Integrable (fun u => sqn (amplitudeGaussianDrift c u)) μ := by
    unfold sqn
    exact integrable_finsetSum Finset.univ fun j _ => ((hCoord j).const_smul (c j)).integrable_sq
  have hZero (u : Fin d → ℝ) : gaussianInputMonomial (0 : Fin d → ℕ) u = 1 := by
    simp [gaussianInputMonomial]
  have hD (v : GaussianPosteriorVariable d) (t : A) :
      HasDerivAt (fun r => z t r v)
        (eval (z t (x t)) (gaussianAmplitudeVariableDerivative i v)) (x t) := by
    rcases v with j | j | m
    · by_cases hj : j = i
      · subst j
        simp [z, gaussianAmplitudePolynomialInput, gaussianAmplitudeVariableDerivative]
        exact hasDerivAt_id (x t)
      · simpa [z, gaussianAmplitudePolynomialInput, gaussianAmplitudeVariableDerivative, x, hj] using
          hasDerivAt_const (x t) (t.1 j)
    · simpa [z, gaussianAmplitudePolynomialInput, gaussianAmplitudeVariableDerivative] using
        hasDerivAt_const (x t) (t.2 j)
    · have hf := gaussianInputMonomial_integrable ha hExp m
      have hfi : Integrable (fun u => ‖gaussianInputMonomial m u‖ * |u i|) μ := by
        refine (gaussianInputMonomial_integrable ha hExp (m + Pi.single i 1)).abs.congr ?_
        exact ae_of_all _ fun u => by
          change |gaussianInputMonomial (m + Pi.single i 1) u| = ‖gaussianInputMonomial m u‖ * |u i|
          rw [gaussianInputMonomial_add, gaussianInputMonomial_single, pow_one, abs_mul, Real.norm_eq_abs]
      have h := hasDerivAt_amplitudeGaussian_posteriorMoment μ hf t.1 t.2 i hi hfi hCoord
      have hM := gaussianAmplitudeMoment_score_eq μ ha hExp t.1 t.2 i m (hMoment t.1)
      have hM₀ := gaussianAmplitudeMoment_score_eq μ ha hExp t.1 t.2 i 0 (hMoment t.1)
      simp only [hZero, one_mul, zero_add] at hM₀
      simpa only [z, x, Function.update_eq_self, gaussianAmplitudeVariableDerivative, eval_sub,
        eval_mul, eval_X, gaussianAmplitudeScorePolynomial, gaussianAmplitudePolynomialInput,
        hM, hM₀] using h
  have hW (t : A) : HasDerivAt (w t)
      (w t (x t) * eval (z t (x t)) (gaussianAmplitudeScorePolynomial i)) (x t) := by
    let c := t.1
    let y := t.2
    let D := amplitudeGaussianDrift c
    let P := gaussianObservationEvidence μ D 1 y
    let Q := gaussianObservationPosterior μ D 1 y
    let g (u : Fin d → ℝ) := amplitudeGaussianScore c y u i
    have hTilt : (∫ u, g u * gd 1 (y - D u) ∂μ) = P * ∫ u, g u ∂Q := by
      rw [gaussianObservationPosterior_integral_eq_ratio μ (amplitudeGaussianDrift_measurable c)
        (hMoment c) zero_lt_one g y]
      change _ = P * (_ / P)
      rw [← mul_div_assoc, mul_div_cancel_left₀ _
        (gaussianObservationEvidence_pos μ (amplitudeGaussianDrift_measurable c)
          (hMoment c) zero_lt_one y).ne']
    have h := hasDerivAt_amplitudeGaussian_weightedIntegral (integrable_const (1 : ℝ)) c y i
      (by simpa using hi)
    simp only [one_mul] at h
    change HasDerivAt (w t) (∫ u, g u * gd 1 (y - D u) ∂μ) (x t) at h
    rw [hTilt] at h
    have hM₀ := gaussianAmplitudeMoment_score_eq μ ha hExp c y i 0 (hMoment c)
    simp only [hZero, one_mul, zero_add] at hM₀
    simpa only [w, z, x, c, y, D, P, Q, g, Function.update_eq_self, gaussianAmplitudeScorePolynomial,
      eval_sub, eval_mul, eval_X, gaussianAmplitudePolynomialInput, hM₀] using h
  obtain ⟨q, hq⟩ := exists_hasDerivAt_evidence_mul_posteriorPolynomial z w x
    (gaussianAmplitudeVariableDerivative i) (gaussianAmplitudeScorePolynomial i) hD hW p
  refine ⟨q, fun c y => ?_⟩
  simpa only [x, w, z, Function.update_eq_self, gaussianAmplitudeWeightedPolynomial]
    using hq (c, y)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
