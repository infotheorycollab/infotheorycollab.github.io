import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.ErasureEquivalence
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Erasure
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Statements
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.LikelihoodBounds
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.QuinticMinorant
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.GaussianCumulants

/-!
# Gaussian erasure and coherent fading dispersion

Second- and third-order coding theorems for the coherent scalar fading channel under a block power
constraint only, and for the Gaussian erasure channel.  The results of the paper are

* `Fading.second_order`, `Fading.third_order`;
* `Fading.erasure_iff_fading`, `Fading.erasure_expansion`, `Fading.erasure_expansion_maximal`,
  `Fading.erasure_gap`, `Fading.erasure_flat`, `Fading.erasure_backoff`,
  `Fading.erasureV_half`, `Fading.erasure_statement_before_2026_12_23_false`;
* `Fading.mean_idens`, `Fading.variance_idens`, `Fading.disp_lower`, `Fading.bbar_pos`,
  `Fading.dispersion_eq`, `Fading.flat_variance`;
* `Fading.code_converse`, `Fading.uniform_converse`, `Fading.oneUse_estimates`,
  `Fading.berryEsseen`;
* `Fading.norm_postChar_pow`, `Fading.pairwise_gauss`, `Fading.shell_prob`,
  `Fading.shell_lintegral_le`, `Fading.shell_code`.

The remaining declarations listed in the guard belong to an earlier version of the paper.
-/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion

/-- Separated-frequency inequality, used only in the earlier version of the paper. -/
theorem separatedFrequencyBound (t u q₁ q₂ d L : ℝ)
    (hd : 0 < d) (hg : d ≤ q₂ - q₁) (hq₁ : 0 ≤ q₁) (hL : q₁ ≤ L) :
    d / (2 * (L + 1 + d)) * (|t| + |u|) ≤
      max |t + q₁ * u| |t + q₂ * u| := by
  let a := t + q₁ * u
  let b := t + q₂ * u
  have hL0 : 0 ≤ L := hq₁.trans hL
  have hu : d * |u| ≤ |a| + |b| := by
    calc
      d * |u| ≤ (q₂ - q₁) * |u| := mul_le_mul_of_nonneg_right hg (abs_nonneg _)
      _ = |b - a| := by
        have he : b - a = (q₂ - q₁) * u := by dsimp [a, b]; ring
        rw [he, abs_mul, abs_of_nonneg (hd.le.trans hg)]
      _ ≤ |a| + |b| := (abs_sub_le b 0 a).trans_eq (by rw [sub_zero, zero_sub, abs_neg, add_comm])
  have ht : |t| ≤ |a| + L * |u| := by
    have he : a - q₁ * u = t := by dsimp [a]; ring
    calc
      |t| = |a - q₁ * u| := by rw [he]
      _ ≤ |a| + |q₁ * u| := (abs_sub_le a 0 (q₁ * u)).trans_eq
        (by rw [sub_zero, zero_sub, abs_neg])
      _ ≤ |a| + L * |u| := by
        rw [abs_mul, abs_of_nonneg hq₁]
        linarith [mul_le_mul_of_nonneg_right hL (abs_nonneg u)]
  have ht' := mul_le_mul_of_nonneg_left ht hd.le
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ L + 1 by linarith)
  have ha := le_max_left |a| |b|
  have hb := le_max_right |a| |b|
  have hs := mul_le_mul_of_nonneg_left
    (show |a| + |b| ≤ 2 * max |a| |b| by linarith)
    (show 0 ≤ L + 1 + d by linarith)
  change d / (2 * (L + 1 + d)) * (|t| + |u|) ≤ max |a| |b|
  rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 2 * (L + 1 + d) by positivity)]
  nlinarith [mul_nonneg hd.le (abs_nonneg b)]

run_cmd do
  for decl in [``Fading.second_order, ``Fading.third_order, ``Fading.third_lower,
      ``Fading.erasure_iff_fading, ``Fading.erasureMstar_eq, ``Fading.erasure_expansion,
      ``Fading.erasure_expansion_maximal, ``Fading.erasure_of_blind, ``Fading.bbar_pos,
      ``Fading.erasure_gap, ``Fading.erasure_flat, ``Fading.erasure_backoff,
      ``Fading.erasureV_half,
      ``Fading.erasure_statement_before_2026_12_23_false, ``Fading.mean_idens, ``Fading.variance_idens,
      ``Fading.disp_lower, ``Fading.dispersion_eq, ``Fading.flat_variance, ``Fading.code_converse,
      ``Fading.uniform_converse, ``Fading.oneUse_estimates, ``Fading.berryEsseen,
      ``Fading.norm_postChar_pow, ``Fading.pairwise_gauss, ``Fading.shell_prob,
      ``Fading.shell_lintegral_le, ``Fading.shell_moments, ``Fading.shell_code,
      ``Fading.converse_third, ``Fading.converse_second, ``Fading.Mstar_spec,
      ``averageError_eraseObservation, ``erasure_decoder_of_coherent,
      ``achievable_erasure_iff_coherent, ``optimalAverageSize_erasure_eq_coherent, ``finiteCodeLikelihoodConverse,
      ``wideGaussianSquare, ``wideGaussianWeightedLogRatio, ``scaledCauchyFactor,
      ``separatedFrequencyBound, ``cauchyMixtureLogLikelihood, ``wideMixtureLogLikelihood,
      ``quinticProfile_eq_piecewise, ``quinticMinorant_bounds, ``quinticTail,
      ``fadingLogDensity_noise_decomposition, ``gec_actual_thirdCentralMoment,
      ``gec_actual_cumulant_eq_polynomial, ``gecCumulantPolynomial_even,
      ``gecCumulantPolynomial_coeff_six, ``gecCumulantPolynomial_degree,
      ``gec_actual_variance, ``gec_variance_average_and_gap, ``fading_conditional_gaussian_moments] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun a => !#[``propext, ``Classical.choice, ``Quot.sound].contains a
    unless extra.isEmpty do
      throwError "{decl} depends on nonstandard axioms: {extra}"

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion
