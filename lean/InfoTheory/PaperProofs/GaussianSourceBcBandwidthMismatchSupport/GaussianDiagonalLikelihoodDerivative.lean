import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalPosterior
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodDerivative
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Fixed-observation likelihood derivatives in diagonal SNR coordinates. -/

noncomputable section

open MeasureTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd)

private theorem sum_at_coordinate {d : ℕ} (i : Fin d) (f : Fin d → ℝ) :
    (∑ j : Fin d, if j = i then f j else 0) = f i := by
  calc
    _ = (if i = i then f i else 0) :=
      Finset.sum_eq_single i (fun j _ hj => if_neg hj) (fun hi => False.elim (hi (Finset.mem_univ i)))
    _ = _ := if_pos rfl

/-- The derivative of the log unit-noise likelihood in a positive SNR coordinate. -/
def diagonalGaussianScore {d : ℕ} (γ y u : Fin d → ℝ) (i : Fin d) : ℝ :=
  (y i - diagonalGaussianDrift γ u i) * u i / (2 * Real.sqrt (γ i))

/-- The raw posterior moment has the exact likelihood-score derivative at a fixed
observation. Only the varied SNR coordinate must be positive. -/
theorem hasDerivAt_diagonalGaussian_weightedIntegral {d : ℕ} {μ : Measure (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℝ} (hf : Integrable f μ)
    (hfi : ∀ i, Integrable (fun u => ‖f u‖ * |u i|) μ)
    (γ y : Fin d → ℝ) (i : Fin d) (hγ : 0 < γ i) :
    HasDerivAt
      (fun r : ℝ => ∫ u, f u * gd 1 (y - diagonalGaussianDrift (Function.update γ i r) u) ∂μ)
      (∫ u, f u * (diagonalGaussianScore γ y u i * gd 1 (y - diagonalGaussianDrift γ u)) ∂μ)
      (γ i) := by
  let base (u : Fin d → ℝ) := y - diagonalGaussianDrift (Function.update γ i 0) u
  let speed (u : Fin d → ℝ) (j : Fin d) := if j = i then -u j else 0
  have hBase : Measurable base := measurable_const.sub (diagonalGaussianDrift_measurable _)
  have hSpeed : Measurable speed := measurable_pi_iff.mpr fun j => by
    by_cases hj : j = i
    · simpa only [speed, hj, ↓reduceIte, Function.comp_def] using
        (measurable_neg.comp (measurable_pi_apply (X := fun _ : Fin d => ℝ) j))
    · simp only [speed, hj, ↓reduceIte]
      exact measurable_const
  have hAbs (u : Fin d → ℝ) : (∑ j, |speed u j|) = |u i| := by
    simp only [speed, apply_ite abs, abs_neg, abs_zero, sum_at_coordinate]
  have hF : Integrable (fun u => ‖f u‖ * ∑ j, |speed u j|) μ := by
    simpa only [hAbs] using hfi i
  have hObs (r : ℝ) (u : Fin d → ℝ) :
      base u + Real.sqrt r • speed u = y - diagonalGaussianDrift (Function.update γ i r) u := by
    ext j
    by_cases hj : j = i
    · subst j
      simp only [base, speed, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        diagonalGaussianDrift, Function.update_self, Real.sqrt_zero, zero_mul, sub_zero, ↓reduceIte]
      ring
    · simp [base, speed, Pi.smul_apply, diagonalGaussianDrift, Function.update_of_ne hj, hj]
  have hUp : Function.update γ i (γ i) = γ := by simp
  have hDot (u : Fin d → ℝ) :
      -(∑ j, (y - diagonalGaussianDrift γ u) j * speed u j) =
        (y i - diagonalGaussianDrift γ u i) * u i := by
    simp only [speed, mul_ite, mul_neg, mul_zero, sum_at_coordinate, neg_neg, Pi.sub_apply]
  have h := (hasDerivAt_gaussianLikelihood_moment_line hBase hSpeed hf hF (Real.sqrt (γ i))).comp
    (γ i) (Real.hasDerivAt_sqrt hγ.ne')
  change HasDerivAt (fun r => ∫ u, f u * gd 1 (base u + Real.sqrt r • speed u) ∂μ) _ _ at h
  simp_rw [hObs, hUp, hDot] at h
  have hValue :
      (∫ u, f u * ((y i - diagonalGaussianDrift γ u i) * u i *
        gd 1 (y - diagonalGaussianDrift γ u)) ∂μ) * (1 / (2 * Real.sqrt (γ i))) =
      ∫ u, f u * (diagonalGaussianScore γ y u i * gd 1 (y - diagonalGaussianDrift γ u)) ∂μ := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with u
    simp only [diagonalGaussianScore, div_eq_mul_inv, one_mul]
    ring
  rw [hValue] at h
  exact h

/-- The derivative of a likelihood moment along one observation coordinate
is the negative residual-weighted moment. -/
theorem hasDerivAt_gaussianLikelihood_observation_coordinate {A : Type*} [MeasurableSpace A]
    {d : ℕ} {μ : Measure A} {drift : A → Fin d → ℝ} (hDrift : Measurable drift)
    {f : A → ℝ} (hf : Integrable f μ) (y : Fin d → ℝ) (i : Fin d) :
    HasDerivAt
      (fun r => ∫ u, f u * gd 1 (Function.update y i r - drift u) ∂μ)
      (∫ u, -(f u * ((y i - drift u i) * gd 1 (y - drift u))) ∂μ) (y i) := by
  let v (j : Fin d) : ℝ := if j = i then 1 else 0
  let base (u : A) := Function.update y i 0 - drift u
  have hBase : Measurable base := measurable_const.sub hDrift
  have hObs (r : ℝ) (u : A) : base u + r • v = Function.update y i r - drift u := by
    ext j
    by_cases hj : j = i
    · subst j
      simp only [base, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Function.update_self, v, ↓reduceIte, mul_one]
      ring
    · simp [base, v, Pi.smul_apply, Function.update_of_ne hj, hj]
  have hDot (u : A) : (∑ j, (y - drift u) j * v j) = y i - drift u i := by
    simp only [v, mul_ite, mul_one, mul_zero, sum_at_coordinate, Pi.sub_apply]
  have h' := hasDerivAt_gaussianLikelihood_moment_line hBase
    (measurable_const (a := v)) hf (hf.norm.mul_const (∑ j, |v j|)) (y i)
  have hUp : Function.update y i (y i) = y := by simp
  simp_rw [hObs, hUp, hDot, neg_mul, mul_neg] at h'
  exact h'

/-- The SNR derivative of a raw moment is minus the observation derivative of
the corresponding input-weighted moment, divided by twice the gain. -/
theorem diagonalGaussian_rawScore_eq_neg_fluxDerivative {d : ℕ}
    {μ : Measure (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
    (γ y : Fin d → ℝ) (i : Fin d) :
    (∫ u, f u * (diagonalGaussianScore γ y u i * gd 1 (y - diagonalGaussianDrift γ u)) ∂μ) =
      -(∫ u, -((f u * u i) * ((y i - diagonalGaussianDrift γ u i) *
        gd 1 (y - diagonalGaussianDrift γ u))) ∂μ) / (2 * Real.sqrt (γ i)) := by
  rw [← integral_neg, ← integral_div]
  apply integral_congr_ae
  filter_upwards with u
  simp only [diagonalGaussianScore, neg_neg, div_eq_mul_inv]
  ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
