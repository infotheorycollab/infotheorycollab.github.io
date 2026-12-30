import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianWidthDerivative
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthSechSquareExpectation

/-! # Gaussian width derivative in terms of testing derivatives -/

open MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma hasDerivAt_tanh_sech_for_width (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv ?_
  rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq, one_div, inv_pow]

set_option maxHeartbeats 800000 in
private lemma gaussian_tanh_width_score_integral (a t : ℝ) :
    (∫ z : ℝ, gaussPdf z * ((t + z) * Real.tanh (a * (t + z)))) =
      t * (∫ z : ℝ, gaussPdf z * Real.tanh (a * (t + z))) +
        a * (∫ z : ℝ, gaussPdf z * (Real.cosh (a * (t + z)))⁻¹ ^ 2) := by
  let F := fun z : ℝ => Real.tanh (a * (t + z))
  let J := fun z : ℝ => (Real.cosh (a * (t + z)))⁻¹ ^ 2
  have hF (z : ℝ) : |F z| ≤ 1 := (Real.abs_tanh_lt_one _).le
  have hJ (z : ℝ) : |J z| ≤ 1 := by
    unfold J
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos _).le)
      (inv_le_one_of_one_le₀ (Real.one_le_cosh _))
  have hFd (z : ℝ) : HasDerivAt F (a * J z) z := by
    have h := (hasDerivAt_tanh_sech_for_width (a * (t + z))).comp z
      (((hasDerivAt_id z).const_add t).const_mul a)
    exact h.congr_deriv (by unfold J; ring)
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun z => (hFd z).continuousAt
  have hJc : Continuous J := by
    unfold J
    have hc : Continuous (fun z : ℝ => Real.cosh (a * (t + z))) := by fun_prop
    exact (hc.inv₀ (fun _ => (Real.cosh_pos _).ne')).pow 2
  have hOne (z : ℝ) : 1 + |a| ≤ (1 + |a|) * (1 + z ^ 2) :=
    le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg z])
  have hFb (z : ℝ) : |F z| ≤ (1 + |a|) * (1 + z ^ 2) :=
    ((hF z).trans (le_add_of_nonneg_right (abs_nonneg a))).trans (hOne z)
  have hJb (z : ℝ) : |a * J z| ≤ (1 + |a|) * (1 + z ^ 2) := by
    rw [abs_mul]
    exact ((mul_le_of_le_one_right (abs_nonneg a) (hJ z)).trans
      (le_add_of_nonneg_left zero_le_one)).trans (hOne z)
  have hI := gaussian_stein_identity (C := 1 + |a|) (by positivity)
    hFd hFc (hJc.const_mul a) hFb hJb
  have hIf : Integrable (fun z : ℝ => gaussPdf z * F z) volume := by
    simpa only [sub_zero] using integrable_gaussPdf_mul_quad 0 1 zero_le_one hFc.measurable
      (fun z => (hF z).trans (by nlinarith [sq_nonneg z]))
  have hIj : Integrable (fun z : ℝ => gaussPdf z * J z) volume := by
    simpa only [sub_zero] using integrable_gaussPdf_mul_quad 0 1 zero_le_one hJc.measurable
      (fun z => (hJ z).trans (by nlinarith [sq_nonneg z]))
  have hIz : Integrable (fun z : ℝ => gaussPdf z * (z * F z)) volume := by
    have h := integrable_gaussPdf_mul_quad (f := fun z : ℝ => z * F z) 0 1 zero_le_one
      (measurable_id.mul hFc.measurable) (fun z => by
        rw [abs_mul, one_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hF z)).trans
          (by nlinarith [sq_nonneg (|z| - 1 / 2), sq_abs z]))
    simpa only [sub_zero] using h
  have hI' : ∫ z : ℝ, gaussPdf z * ((t + z) * F z) =
      t * (∫ z : ℝ, gaussPdf z * F z) + a * (∫ z : ℝ, gaussPdf z * J z) := by
    have hE (z : ℝ) : gaussPdf z * ((t + z) * F z) =
        t * (gaussPdf z * F z) + gaussPdf z * (z * F z) := by ring
    have hL (z : ℝ) : z * F z * gaussPdf z = gaussPdf z * (z * F z) := by ring
    have hR (z : ℝ) : a * J z * gaussPdf z = a * (gaussPdf z * J z) := by ring
    simp_rw [hE]
    rw [integral_add (hIf.const_mul t) hIz, integral_const_mul]
    simp_rw [hL, hR] at hI
    rw [integral_const_mul] at hI
    rw [hI]
  exact hI'

/-- Gaussian integration by parts expresses the width derivative using the
first two testing derivatives. -/
theorem symBinaryGaussDiv_scaled_width_deriv_eq (a t : ℝ) :
    a * deriv (fun u => symBinaryGaussDiv u t) a =
      a ^ 2 - t * (t - deriv (symBinaryGaussDiv a) t) -
        (1 - deriv (deriv (symBinaryGaussDiv a)) t) := by
  let F := fun z : ℝ => Real.tanh (a * (t + z))
  let J := fun z : ℝ => (Real.cosh (a * (t + z)))⁻¹ ^ 2
  have hI' := gaussian_tanh_width_score_integral a t
  change (∫ z, gaussPdf z * ((t + z) * F z)) =
    t * (∫ z, gaussPdf z * F z) + a * (∫ z, gaussPdf z * J z) at hI'
  rw [(symBinaryGaussDiv_hasDerivAt_width a t).deriv,
    (symBinaryGaussDiv_hasDerivAt_test a t).deriv, symBinaryGaussDiv_second_deriv_eq]
  simp only [gaussSmooth, one_mul]
  change a * (a - ∫ z, gaussPdf z * ((t + z) * F z)) =
    a ^ 2 - t * (t - (t - ∫ z, gaussPdf z * (a * F z))) -
      (1 - (1 - ∫ z, gaussPdf z * (a ^ 2 * J z)))
  simp_rw [show (∀ z : ℝ, gaussPdf z * (a * F z) = a * (gaussPdf z * F z)) from
    fun _ => by ring, show (∀ z : ℝ, gaussPdf z * (a ^ 2 * J z) = a ^ 2 * (gaussPdf z * J z)) from
    fun _ => by ring, integral_const_mul, hI']
  ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_scaled_width_deriv_eq
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
