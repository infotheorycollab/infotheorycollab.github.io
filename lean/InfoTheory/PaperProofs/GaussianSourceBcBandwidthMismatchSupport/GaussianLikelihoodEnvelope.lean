import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorContinuity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! An integrable envelope for Gaussian likelihoods with varying drift. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_eq pk sqn)

/-- The Gaussian observation likelihood has a Gaussian envelope in the
observation coordinate, at the cost of a quadratic exponential in the drift. -/
theorem gaussianLikelihood_le_exp_envelope {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (y z : Fin n → ℝ) :
    gd 1 (y - z) ≤ Real.exp (pk n 1) * Real.exp (-(ε / 2) * sqn y) *
      Real.exp ((ε / (2 * (1 - ε))) * sqn z) := by
  have hDen : 0 < 1 - ε := sub_pos.mpr hε₁
  have hSquare : ε * sqn y - (ε / (1 - ε)) * sqn z ≤ sqn (y - z) := by
    unfold sqn
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.sub_apply]
    apply (mul_le_mul_iff_left₀ hDen).mp
    have hCancel : (1 - ε) * ((ε / (1 - ε)) * z i ^ 2) = ε * z i ^ 2 := by
      field_simp [hDen.ne']
    rw [sub_mul, mul_comm (ε / (1 - ε) * z i ^ 2), hCancel]
    nlinarith only [sq_nonneg ((1 - ε) * y i - z i)]
  rw [gd_eq (by norm_num : (0 : ℝ) < 1), ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hEq : ε / (2 * (1 - ε)) = (ε / (1 - ε)) / 2 := by
    field_simp [hDen.ne']
  rw [hEq]
  linarith only [hSquare]

/-- A Gaussian envelope with any strictly positive rate is integrable over
the full finite-dimensional observation space. -/
theorem integrable_exp_neg_mul_sqn {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : Fin n → ℝ => Real.exp (-a * sqn y)) volume := by
  have hProd : Integrable (fun y : Fin n → ℝ => ∏ i, Real.exp (-a * y i ^ 2))
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) :=
    Integrable.fin_nat_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun _ x => Real.exp (-a * x ^ 2)) fun _ => integrable_exp_neg_mul_sq ha
  have hEq (y : Fin n → ℝ) : (∏ i, Real.exp (-a * y i ^ 2)) = Real.exp (-a * sqn y) := by
    unfold sqn
    rw [Finset.mul_sum, Real.exp_sum]
  rw [volume_pi]
  exact hProd.congr (ae_of_all _ hEq)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
