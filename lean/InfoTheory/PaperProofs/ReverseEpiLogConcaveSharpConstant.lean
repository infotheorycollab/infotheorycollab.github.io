import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.Polynomial
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.Scalar
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.Sharpness
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.GiniScalar
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.LogConcaveBasic
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.LogConcaveQuantile
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.DensityQuantile
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.GiniProfile
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.GiniGainLoss
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.Rearrangement
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.EntropyAndSurvival
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.MainTheorem
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.CollisionEntropy
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.KSumAsymptotics
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.ThreeExpExact
import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.CompactnessStability

/-! Complete Lean 4 formalization of *The Sharp Reverse Entropy Power Inequality
for Log-Concave Random Variables on the Line* (Theorems 1–3, Corollary 1,
Propositions 1–3, and Lemmas 1–11). -/

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

run_cmd do
  for result in #[
      -- Pre-existing scalar, polynomial, Gini-scalar, and sharpness declarations
      ``scalarPolynomial_bounds, ``scalarPolynomial_zero, ``scalarPolynomial_pos,
      ``normalized_deficit_lower_bound, ``normalized_ratio_le_two, ``max_entropy_of_reverse_power,
      ``logConcaveLineDensity_standardExponential, ``logConcaveLineDensity_reflectedExponential,
      ``opposite_exponential_convolution_pdf, ``diffEntropy_opposite_exponential_sum,
      ``reverse_epi_sharpness_pair, ``gini_gap_of_gain_loss,
      -- Lemma 1 (basic properties of 1D log-concave densities)
      ``logConcave_basic_integrability, ``logConcave_conv, ``logConcave_tailFunc, ``logConcave_cdf,
      ``densityQuantile_concave, ``diffEntropy_eq_quantile, ``collisionFunc_eq_quantile,
      ``giniMean_eq_quantile, ``logConcave_entropy_sup_bounds, ``logConcave_scale_collision_ge,
      -- Lemmas 2–5 and Theorem 2 (rearrangement, profile, gain/loss, Gini–entropy inequality)
      ``rearrangementDensity_logConcave, ``rearrangementDensity_preserves,
      ``rearrangementDensity_gini_ge, ``profile_properties, ``profile_bookkeeping,
      ``profile_gain_le, ``profile_loss_ge, ``gini_entropy_inequality,
      -- Lemmas 6–9 (entropy bounds and survival/hazard identities)
      ``entropy_le_two_add_log_gini, ``entropy_le_laplace_tangent,
      ``sum_survival_identities, ``single_crossing_survival,
      ``survivalOverlap_ge_harmonic, ``hazard_bounds,
      -- Theorem 1, Corollary 1, Proposition 1 (sharp reverse EPI, max-entropy, near-equality)
      ``reverse_epi_log_concave, ``max_entropy_log_concave, ``quantitative_near_equality,
      -- Proposition 2 (collision-entropy subadditivity and equality cases)
      ``entropyScale_mul_collisionFunc_le_one, ``collision_entropy_subadditivity,
      -- Proposition 3 (k-summand asymptotics and exact three-exponential lower bound)
      ``variance1D_le_entropyScale_sq, ``entropyPower_convTuple_le,
      ``ksumConstant_le_two_pi_div_e, ``ksumConstant_mono, ``ksumConstant_tendsto,
      ``pdf1_threeExp_alt, ``diffEntropy_threeExp_alt, ``threeExp_alt_ratio,
      ``threeExp_alt_ratio_bounds, ``ksum_reverse_epi,
      -- Lemma 11 and Theorem 3 (compactness and qualitative L¹ stability)
      ``logConcave_compactness, ``reverse_epi_stability
    ] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
