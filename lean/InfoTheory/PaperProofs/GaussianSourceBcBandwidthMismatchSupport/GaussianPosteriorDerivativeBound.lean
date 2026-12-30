import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! Moment bounds for differentiation of posterior mean squares. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

theorem integral_mean_sq_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hF : MemLp f 2 μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  have h := variance_nonneg (X := f) (μ := μ)
  rw [variance_eq_sub hF] at h
  exact sub_nonneg.mp h

/-- The signed score expression obtained by differentiating the
likelihood-weighted posterior mean square is dominated by second and
fourth moments. -/
theorem posteriorMeanSquare_score_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f q : Ω → ℝ}
    (hf : MemLp f 2 μ) (hf₂ : MemLp (fun ω => f ω ^ 2) 2 μ)
    (hq : MemLp q 2 μ) (hfq : MemLp (fun ω => f ω * q ω) 2 μ) :
    |2 * (∫ ω, f ω ∂μ) * (∫ ω, f ω * q ω ∂μ) -
      (∫ ω, f ω ∂μ) ^ 2 * (∫ ω, q ω ∂μ)| ≤
      (∫ ω, f ω ^ 2 ∂μ) + (∫ ω, (f ω * q ω) ^ 2 ∂μ) +
      ((∫ ω, (f ω ^ 2) ^ 2 ∂μ) + ∫ ω, q ω ^ 2 ∂μ) / 2 := by
  let x := ∫ ω, f ω ∂μ
  let y := ∫ ω, f ω * q ω ∂μ
  let z := ∫ ω, q ω ∂μ
  have hx := integral_mean_sq_le_integral_sq hf
  have hy := integral_mean_sq_le_integral_sq hfq
  have hz := integral_mean_sq_le_integral_sq hq
  have h4 := integral_mean_sq_le_integral_sq hf₂
  have hx4 : (x ^ 2) ^ 2 ≤ ∫ ω, (f ω ^ 2) ^ 2 ∂μ :=
    (pow_le_pow_left₀ (sq_nonneg x) hx 2).trans h4
  have hxy : 2 * |x| * |y| ≤ x ^ 2 + y ^ 2 := by
    nlinarith only [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have hxz : x ^ 2 * |z| ≤ ((x ^ 2) ^ 2 + z ^ 2) / 2 := by
    nlinarith only [sq_nonneg (x ^ 2 - |z|), sq_abs z]
  change |2 * x * y - x ^ 2 * z| ≤ _
  calc
    _ ≤ |2 * x * y| + |x ^ 2 * z| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (2 * x * y) 0 (x ^ 2 * z)
    _ = 2 * |x| * |y| + x ^ 2 * |z| := by
      simp only [abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num), abs_of_nonneg (sq_nonneg x)]
    _ ≤ _ := by
      change x ^ 2 ≤ _ at hx
      change y ^ 2 ≤ _ at hy
      change z ^ 2 ≤ _ at hz
      linarith only [hxy, hxz, hx, hy, hz, hx4]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
