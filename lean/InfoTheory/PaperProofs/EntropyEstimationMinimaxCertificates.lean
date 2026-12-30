import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
import InfoTheory.PaperProofs.EntropyRationalCandidateLower
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineTaylorConvergence
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalBandIntegrand
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalWeightedQuadrature
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SignedDensityBudgets
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalWeightedIntegrability
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalTailCertificate
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalPolynomialEncoding
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalPolynomialArithmetic
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalDerivativeMajorant
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.QuadratureSampleError
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformBesselRemainder
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.WeightedDensityTransfer
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.StrictCertificateExistence
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.TruncatedMajorantCertificate
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformEntropyTargetCertificate
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalSpanRepresentation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableFrequencyQuadrature
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableInversePointCertificate
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutablePointEnclosure
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PointEnclosurePrecision
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformSpatialGrid
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableGridError
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableTailConvergence
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableBudgetPrecision
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.NamedBudgetAcceptance
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.StrictCandidateLowerPrecision
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ObjectiveUniformTransfer
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BandedWitnessObjective
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.WeightedIntegralComponents
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.LowerOutputCompleteness
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UpperOutputCompleteness
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.NamedUpperOutputCompleteness
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformResidualPrecision
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BudgetRationalCodeCoverage
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RunningRationalBrackets
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.DyadicRationalCode
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeNegation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeAddition
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeMultiplication
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeInverse
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedBudgetBrackets
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedRunningBrackets
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeStrictOrder
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeFiniteSum
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeFiniteChecks
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodePower
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodePolynomialEvaluation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedSpectrumEvaluation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedFrequencyQuadrature
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedFiniteCosineError
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedPiBounds
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeAbs
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.GridUpperOutputCompleteness
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedBracketSoundness
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.MonotoneEffectiveBracketSearch
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.EffectiveComputability

/-! Guarded aggregation of checked finite-certificate components and the full
effective computability theorem (Proposition 1) for the entropy paper. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

run_cmd do
  for declaration in #[``rational_witness_objective_le_constant,
      ``rational_cos_taylor_certificate, ``rational_cos_taylor_error_tendsto_zero,
      ``rational_polynomial_cosine_sample, ``computableSpectrum_weighted_left_sum_error,
      ``signedDensity_variation_real, ``signedDensity_secondMoment,
      ``computableSpectrumInverse_weighted_integrable, ``computableSpectrumInverse_rational_tail,
      ``rationalPolynomialOfList_coeff, ``exists_rationalPolynomialOfList,
      ``executableSpectrumPolynomial_eq, ``derivative_eval_le_majorant,
      ``rationalPolynomial_computable_lipschitz, ``quadrature_of_sample_certificates,
      ``uniform_bessel_rational_remainder, ``weighted_density_budget_transfer,
      ``strict_budget_acceptance, ``strict_certificate_exists, ``affine_majorant_of_truncated_cover,
      ``entropyTarget_rational_certificate_uniform, ``rational_bessel_span_finsupp,
      ``rationalPolynomial_computable_cosine_lipschitz, ``computable_frequency_quadrature,
      ``reciprocal_pi_interval, ``normalized_integral_sample_error,
      ``computable_inverse_point_certificate, ``executable_inverse_point_certificate,
      ``piLowerRational_ge_one, ``finiteCosineSampleError_bound, ``executable_point_enclosure,
      ``finiteCosineSampleError_tendsto_zero, ``pi_rational_width_tendsto_zero,
      ``point_enclosure_error_arbitrarily_small, ``candidate_budget_grid,
      ``executable_tail_bound, ``executable_budget_certificate, ``spatial_grid_point_errors_small,
      ``executable_grid_error_tendsto_zero, ``executable_tail_tendsto_zero,
      ``executable_budget_accuracy, ``executable_budgets_arbitrarily_precise,
      ``rationalBudgetLower_le, ``rationalBudgetLower_tendsto, ``named_budget_strict_acceptance,
      ``objective_rational_enclosure, ``objective_rational_error_tendsto_zero,
      ``executable_rational_lower_certificate, ``strict_candidate_lower_precise,
      ``objective_uniform_transfer, ``banded_witness_tail_eq_interval,
      ``weighted_reference_integrable, ``weighted_integrable_components,
      ``witness_budget_transfer, ``objective_band_intervalIntegrable,
      ``rational_spectrum_approximates_strict_witness, ``accepted_rational_lower_near_constant,
      ``decodeBudgetRational_surjective, ``finite_residual_uniform_rational_precision,
      ``rational_upper_checks_exist, ``accepted_rational_upper_near_constant,
      ``rationalBudgetUpper_ge, ``rationalBudgetUpper_tendsto,
      ``named_rational_upper_near_constant, ``rationalRunningLower_mono,
      ``rationalRunningUpper_antitone, ``rational_running_brackets_sound,
      ``dyadicRationalCode_primrec, ``decode_dyadicRationalCode,
      ``negateRationalCode_primrec, ``decode_negateRationalCode,
      ``addRationalCode_primrec, ``decode_addRationalCode,
      ``mulRationalCode_primrec, ``decode_mulRationalCode,
      ``inverseRationalCode_primrec, ``decode_inverseRationalCode,
      ``codedBudgetUpper_computable, ``codedBudgetLower_computable,
      ``decode_codedBudgetUpper, ``decode_codedBudgetLower,
      ``rationalCodeLE_primrec, ``rationalCodeLE_correct,
      ``rationalCodeLT_primrec, ``rationalCodeLT_correct,
      ``natRationalCode_primrec, ``decode_natRationalCode,
      ``sumRationalCodes_primrec, ``decode_sumRationalCodes,
      ``powRationalCode_primrec, ``decode_powRationalCode,
      ``hornerRationalCode_primrec, ``decode_hornerRationalCode,
      ``rationalPolynomialOfList_cons, ``eval_rationalPolynomialOfList,
      ``decode_hornerRationalPolynomial,
      ``codedSpectrumEval_primrec, ``decode_codedSpectrumEval,
      ``nat_factorial_primrec, ``codedCosTaylor_primrec, ``decode_codedCosTaylor,
      ``codedFrequencyNode_primrec, ``decode_codedFrequencyNode,
      ``codedFrequencySample_primrec, ``decode_codedFrequencySample,
      ``codedFrequencyQuadrature_primrec, ``decode_codedFrequencyQuadrature,
      ``codedCosineError_primrec, ``decode_codedCosineError,
      ``codedFrequencyErrorSample_primrec, ``decode_codedFrequencyErrorSample,
      ``codedFiniteCosineError_primrec, ``decode_codedFiniteCosineError,
      ``codedPiLower_primrec, ``codedPiUpper_primrec, ``decode_codedPiLower,
      ``decode_codedPiUpper, ``absRationalCode_primrec, ``decode_absRationalCode,
      ``allRationalCodeLT_primrec, ``allRationalCodeLT_correct,
      ``allRationalCodeLT_computablePred,
      ``maxRationalCode_primrec, ``minRationalCode_primrec,
      ``decode_maxRationalCode, ``decode_minRationalCode,
      ``runningMaxRationalCode_computable, ``runningMinRationalCode_computable,
      ``runningMaxRationalCode_mono, ``runningMinRationalCode_antitone,
      ``coded_running_brackets_sound, ``computable_monotone_brackets_of_certificates,
      ``rational_uniform_grid_cover, ``rational_grid_finite_checks,
      ``uniform_grid_upper_checks_exist, ``grid_rational_upper_near_constant,
      ``computable_lower_sequence, ``upperCandidateAccept_primrec,
      ``upperCandidateAccept_correct, ``coded_upper_acceptance_sound,
      ``coded_upper_near_constant, ``computable_upper_sequence,
      ``entropyApproximationConstant_effectively_computable] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
