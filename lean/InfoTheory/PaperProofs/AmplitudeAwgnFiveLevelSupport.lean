import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.Defs
import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.ZeroCount
import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.OriginCriterion
import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.Structure
import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.FourLevelProfile
import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.TernaryExclusion
import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.PairGrouping
import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.DualBox
import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.QuadError
import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.LocalAnalytic

/-!
# Verified Analytic Theorems of `amplitude-awgn-five-level-support`

Entry module verifying that every main theorem, proposition, lemma, and corollary formalized for
`amplitude-awgn-five-level-support` depends solely on the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Paper-to-Lean map:
- Lemma 1 (`lem:zero-count`):
  - Part 1: `outPdf_deriv_zeros_le`, `outPdf_sub_const_zeros_le` (`ZeroCount`)
  - Part 2: `gaussConv_zeros_le` (`ZeroCount`)
  - Part 3: `shiftedKKT_zeros_le` (`ZeroCount`)
- Theorem 1 (`thm:origin-criterion`):
  - Part 1: `origin_criterion_iff` (`OriginCriterion`)
  - Part 2: `origin_criterion_neg` (`OriginCriterion`)
  - Part 3: `origin_criterion_zero` (`OriginCriterion`)
  - Part 4: `origin_criterion_pos` (`OriginCriterion`)
- Theorem 2 (`thm:structure`):
  - Part 1: `boundary_mass_dominance`, `ternary_stationary_weight_lt_third`,
    `fourLevel_stationary_weight_lt_half` (`Structure`)
  - Part 2: `binary_threshold_transversality` (`Structure`)
  - Part 3: `fourLevelMI_strictConcave`, `hasDerivWithinAt_fourLevelMI_alpha`,
    `fourLevel_maximizer_interior_iff`, `hasDerivAt_fourLevelProfile`,
    `fourLevelProfile_critical_iff_stationary` (`FourLevelProfile`)
- Theorem 3 (`thm:local-analytic`):
  - Part 1: `analytic_switching_isolated`, `analytic_transitions_locally_finite` (`LocalAnalytic`)
  - Part 2: `analytic_branch_rule` (`LocalAnalytic`)
  - Part 3: `capacity_branch_C1`, `capacity_branch_jump_odd_order` (`LocalAnalytic`)
  - Part 4: `mmse_profile_envelope_identity`, `split_chart_mse_deriv` (`LocalAnalytic`)
- Theorem 4 (`thm:ternary-exclusion`):
  - `ternary_origin_curv_pos`, `ternary_exclusion` (`TernaryExclusion`)
- Corollary 1 (`cor:k-le-3`):
  - `k_le_3_monotonicity_conditional` (`TernaryExclusion`)
- Theorem 5(1) (`thm:pair-grouping`):
  - `exp_binaryCap_strictConcave`, `pair_grouping_bound` (`PairGrouping`)
- Proposition 3 (`prop:dual-box`):
  - Part 1: `concave_chord_lower_bound` (`DualBox`)
  - Part 2: `weighted_dual_box_bound` (`DualBox`)
  - Part 3: `dual_box_endpoint_reduction` (`DualBox`)
- Appendix Lemma 3 (`lem:hessian`):
  - `splitKernel_eq_binaryOutPdf`, `norm_splitKernelRatioC_le`, `expPoly_linIndep`,
    `local_hessian_neg_def` (`LocalAnalytic`)
- Appendix Lemma 2 (`lem:quad-error`):
  - `trapezoidal_discretization_error_of_strip`, `trapezoidal_quadrature_error_bounds` (`QuadError`)
-/

namespace InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport

run_cmd do
  for result in #[
      -- Lemma 1 (`lem:zero-count`)
      ``outPdf_deriv_zeros_le,
      ``outPdf_sub_const_zeros_le,
      ``gaussConv_zeros_le,
      ``shiftedKKT_zeros_le,
      -- Theorem 1 (`thm:origin-criterion`)
      ``origin_criterion_iff,
      ``origin_criterion_neg,
      ``origin_criterion_zero,
      ``origin_criterion_pos,
      -- Theorem 2 (`thm:structure`)
      ``boundary_mass_dominance,
      ``ternary_stationary_weight_lt_third,
      ``fourLevel_stationary_weight_lt_half,
      ``binary_threshold_transversality,
      ``fourLevelMI_strictConcave,
      ``hasDerivWithinAt_fourLevelMI_alpha,
      ``fourLevel_maximizer_interior_iff,
      ``hasDerivAt_fourLevelProfile,
      ``fourLevelProfile_critical_iff_stationary,
      -- Theorem 3 (`thm:local-analytic`)
      ``analytic_switching_isolated,
      ``analytic_transitions_locally_finite,
      ``analytic_branch_rule,
      ``capacity_branch_C1,
      ``capacity_branch_jump_odd_order,
      ``mmse_profile_envelope_identity,
      ``split_chart_mse_deriv,
      -- Theorem 4 (`thm:ternary-exclusion`) & Corollary 1 (`cor:k-le-3`)
      ``ternary_origin_curv_pos,
      ``ternary_exclusion,
      ``k_le_3_monotonicity_conditional,
      -- Theorem 5(1) (`thm:pair-grouping`)
      ``exp_binaryCap_strictConcave,
      ``pair_grouping_bound,
      -- Proposition 3 (`prop:dual-box`)
      ``concave_chord_lower_bound,
      ``weighted_dual_box_bound,
      ``dual_box_endpoint_reduction,
      -- Appendix Lemma 3 (`lem:hessian`)
      ``splitKernel_eq_binaryOutPdf,
      ``norm_splitKernelRatioC_le,
      ``expPoly_linIndep,
      ``local_hessian_neg_def,
      -- Appendix Lemma 2 (`lem:quad-error`)
      ``trapezoidal_discretization_error_of_strip,
      ``trapezoidal_quadrature_error_bounds
    ] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport
