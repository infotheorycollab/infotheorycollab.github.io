import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue

/-! Quantitative logarithm and entropy estimates for the complex balance
map near a strictly positive real proportion. -/

noncomputable section

open Complex Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The principal logarithm is inverse-floor Lipschitz on a right
half-plane bounded away from the branch cut. -/
theorem norm_complexLog_sub_le {ε : ℝ} (hε : 0 < ε) {z w : ℂ}
    (hz : ε ≤ z.re) (hw : ε ≤ w.re) : ‖Complex.log z - Complex.log w‖ ≤ ε⁻¹ * ‖z - w‖ := by
  let S : Set ℂ := {u | ε ≤ u.re}
  have hS (u : ℂ) (hu : u ∈ S) : u ∈ Complex.slitPlane := Or.inl (hε.trans_le hu)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (f := Complex.log)
    (fun u hu => (Complex.hasDerivAt_log (hS u hu)).differentiableAt) (fun u hu => ?_)
    (convex_halfSpace_re_ge ε) hw hz
  rw [(Complex.hasDerivAt_log (hS u hu)).deriv, norm_inv]
  have hRe : ε ≤ ‖u‖ := hu.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  exact inv_anti₀ hε hRe

/-- The imaginary displacement from taking the principal logarithm of a
perturbation of a positive real point has the same quantitative bound. -/
theorem abs_im_complexLog_le {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) {z : ℂ} (hz : ε ≤ z.re) :
    |(Complex.log z).im| ≤ ε⁻¹ * ‖z - (t : ℂ)‖ := by
  have ht' : 0 < t := hε.trans_le ht
  have hIm : (Complex.log (t : ℂ)).im = 0 := by
    rw [← Complex.ofReal_log ht'.le, Complex.ofReal_im]
  have hSub := Complex.abs_im_le_norm (Complex.log z - Complex.log (t : ℂ))
  rw [Complex.sub_im, hIm, sub_zero] at hSub
  exact hSub.trans (norm_complexLog_sub_le hε hz (by simpa only [Complex.ofReal_re] using ht))

/-- The entropy summand has a quadratic Taylor error on every disk around
a positive real base point contained in the right half-plane. -/
theorem norm_mul_complexLog_taylor_error_le {ε t : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : ‖z - (t : ℂ)‖ ≤ t - ε) :
    ‖z * Complex.log z - (t : ℂ) * Complex.log (t : ℂ) -
      (Complex.log (t : ℂ) + 1) * (z - (t : ℂ))‖ ≤ ε⁻¹ * ‖z - (t : ℂ)‖ ^ 2 := by
  let r := ‖z - (t : ℂ)‖
  let S : Set ℂ := Metric.closedBall (t : ℂ) r
  let E := fun u : ℂ => u * Complex.log u - (t : ℂ) * Complex.log (t : ℂ) -
    (Complex.log (t : ℂ) + 1) * (u - (t : ℂ))
  have ht : ε ≤ t := by linarith [norm_nonneg (z - (t : ℂ))]
  have hRe (u : ℂ) (hu : u ∈ S) : ε ≤ u.re := by
    have hDist : ‖u - (t : ℂ)‖ ≤ r := by
      simpa only [S, Metric.mem_closedBall, dist_eq_norm] using hu
    have hRe := Complex.abs_re_le_norm (u - (t : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at hRe
    have hAbs := (neg_le_abs (u.re - t)).trans (hRe.trans (hDist.trans hz))
    linarith
  have hDer (u : ℂ) (hu : u ∈ S) : HasDerivAt E (Complex.log u - Complex.log (t : ℂ)) u := by
    have hu' : u ∈ Complex.slitPlane := Or.inl (hε.trans_le (hRe u hu))
    have hLog := Complex.hasDerivAt_log hu'
    have h := (((hasDerivAt_id u).mul hLog).sub_const ((t : ℂ) * Complex.log (t : ℂ))).sub
      (((hasDerivAt_id u).sub_const (t : ℂ)).const_mul (Complex.log (t : ℂ) + 1))
    convert h using 1
    · rfl
    · simp only [id_eq, mul_one, one_mul, mul_inv_cancel₀ (Complex.slitPlane_ne_zero hu')]
      ring
  have hzS : z ∈ S := by simp only [S, Metric.mem_closedBall, dist_eq_norm, r, le_rfl]
  have htS : (t : ℂ) ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
  have hBound (u : ℂ) (hu : u ∈ S) : ‖deriv E u‖ ≤ ε⁻¹ * r := by
    rw [(hDer u hu).deriv]
    refine (norm_complexLog_sub_le hε (hRe u hu) (by simpa only [Complex.ofReal_re] using ht)).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa only [S, Metric.mem_closedBall, dist_eq_norm] using hu)
      (inv_nonneg.mpr hε.le)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hDer u hu).differentiableAt) hBound (convex_closedBall _ _) htS hzS
  change ‖E z‖ ≤ ε⁻¹ * r ^ 2
  simpa only [E, sub_self, mul_zero, zero_sub, sub_zero, r, pow_two, mul_assoc] using h

end InfoTheory.PaperProofs.MarkovLz78Oscillations
