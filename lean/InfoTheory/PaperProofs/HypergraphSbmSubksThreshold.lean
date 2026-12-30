import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Overlap
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.GaussianBox
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Likelihood
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Subcritical
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Certified
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.ExplicitDegrees
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.SmallerDegrees
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.SubKsGraphs
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.GraphOverlap
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.IidRecovery
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.ExplicitRatio
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.FormulaInstance

/-! # Weak recovery below the Kesten--Stigum threshold in graph and hypergraph block models

The labels are uniform on the exactly balanced labelings (`Model`), and on graphs also i.i.d.
uniform (`IidRecovery`). Two published theorems are explicit hypotheses: `DivergingDegreeFormula`
(`DivergingDegree`) in Theorem 2 for `5 ≤ q ≤ 10`, and `PoissonHypertreeLimit` (`CitedInputs`) in
the results that involve component sizes. The numerical inequalities are explicit hypotheses of
`weakRecovery_above_ratio` and of the `recovery_*` theorems.

* Lemma 1: `matrix_eq_uniform_of_perm_sum_le`.
* Theorem 1: `divergence_decomposition`, `divergence_pos_iff`, `posterior_recovery_of_divergence`,
  `weakRecovery_of_divergence`, `weakRecovery_of_entropy`.
* Proposition 1: `likelihoodRate_strictAntiOn`, `edgeLikelihood_maximized_at_ks_boundary`,
  `likelihoodRate_tendsto`, `weakRecovery_of_limitRate`, `limitRate_thresholds`,
  `limitRate_small_cases`.
* Proposition 2 (graphs, every label law): `priorDivergence_le`, `iid_edge_rate`,
  `iid_overlap_of_information`, `iidWeakRecovery_of_information`.
* Lemma 2: `gaussianEntropy_ge`, `gaussian_gap`.
* Lemma 3: `sbmInfo_balanced_le_iid`, `noCopyProb_tendsto`.
* Theorem 2 (graphs, every `q ≥ 5`, i.i.d. and exactly balanced labels):
  `weakRecovery_subKS_both`, `weakRecovery_at_ratio`, `weakRecovery_above_ratio`,
  `weakRecovery_first_moment_both`; the cited formula has the proved instance
  `divergingDegreeFormula_zero`.
* Theorem 3: `localEntropy_le_liminf`, `weakRecovery_of_localEntropy`,
  `localEntropy_tendsto_gaussian`, `gaussianEntropy_pos`, `weakRecovery_large_degree`.
* Theorem 4 (graphs, explicit degrees): `recovery_graph_nine_8282`, `recovery_graph_ten_626`.
* Theorem 5 (hypergraphs): `recovery_four_three_finite`, `recovery_four_three_large`,
  `recovery_three_four_55113`, `recovery_three_four_large`.
* Proposition 3: `union_coupling`, `signalEntropy_tendsto`, `overlap_tendsto_of_subcritical`,
  `not_weakRecovery_of_subcritical`.
* Theorem 6: `weakRecovery_of_component`, `weakRecovery_of_excess`, `mutualInfo_large_q`,
  `recoverySet_nonempty`, `recoverySet_upward`, `recoveryThreshold_bounds`,
  `weakRecovery_subKS_large_q`; appendix: `percolationExcess_asymptotic`.
* Lemma 4: `maxSurpriseSum_le_localEntropy`; with Theorem 3: `weakRecovery_of_maxSurpriseSum`.
* Lemma 5: `gaussian_box_lower_bound_two_le`. -/

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

run_cmd do
  for result in #[``matrix_eq_uniform_of_perm_sum_le, ``gaussian_box_lower_bound,
      ``gaussianEntropy_eq_integral_gaussianReal,
      ``finite_kl_decomposition, ``bernoulliKL_le_chiSquare,
      ``edgeLikelihood_strictAnti_background, ``edgeLikelihood_maximized_at_ks_boundary,
      ``union_coupling, ``labelEntropy_ge_signal, ``labelEntropy_le_signal, ``weakRecovery_mono,
      ``poissonHypertreeLimit_degree_zero, ``signalEntropy_tendsto,
      ``overlap_tendsto_of_subcritical, ``not_weakRecovery_of_subcritical,
      ``divergence_decomposition, ``divergence_pos_iff, ``posterior_recovery_of_divergence,
      ``weakRecovery_of_divergence, ``weakRecovery_of_entropy,
      ``IsTotalProgeny.tsum_div_eq_componentFactor, ``extinctionProb_isLeast,
      ``weakRecovery_of_component, ``weakRecovery_of_excess, ``mutualInfo_large_q,
      ``recoverySet_nonempty, ``recoverySet_upward, ``recoveryThreshold_bounds,
      ``weakRecovery_subKS_large_q, ``percolationExcess_asymptotic,
      ``likelihoodRate_strictAntiOn, ``likelihoodRate_eq_edgeLikelihood, ``likelihoodRate_tendsto,
      ``componentFactor_tendsto_zero, ``weakRecovery_of_limitRate, ``limitRate_thresholds,
      ``limitRate_small_cases, ``subKS_component_thresholds,
      ``localEntropy_le_liminf, ``weakRecovery_of_localEntropy, ``weakRecovery_of_unified,
      ``localEntropy_tendsto_gaussian, ``gaussianEntropy_pos, ``weakRecovery_large_degree,
      ``ksRatio_ksBackground, ``weakRecovery_of_poisson_box, ``weakRecovery_of_gaussian_box,
      ``recovery_four_three_finite, ``recovery_four_three_large, ``recovery_three_four_large,
      ``maxSurpriseSum_le_localEntropy, ``weakRecovery_of_maxSurpriseSum,
      ``recovery_graph_nine, ``recovery_graph_ten, ``recovery_three_four_finite,
      ``recovery_graph_nine_8282, ``recovery_graph_ten_626, ``recovery_three_four_55113,
      ``gaussian_box_lower_bound_two_le, ``sbmInfo_balanced, ``sbmInfo_balanced_le_iid,
      ``noCopyProb_tendsto, ``gaussianEntropy_ge, ``gaussian_gap, ``divergingDegreeFormula_zero,
      ``entropy_liminf_ge, ``weakRecovery_of_gap, ``weakRecovery_subKS_graphs,
      ``sum_sq_le_of_perm_sum_le, ``pairStat_two_le, ``priorDivergence_le, ``priorDivergence_eq,
      ``priorOverlap_bounds, ``iidDivergence_eq, ``iid_edge_rate, ``iid_overlap_of_information,
      ``iidWeakRecovery_of_information, ``iid_information_le, ``iidWeakRecovery_of_gap,
      ``iidWeakRecovery_subKS_graphs, ``weakRecovery_at_ratio, ``weakRecovery_above_ratio,
      ``weakRecovery_first_moment_both, ``weakRecovery_subKS_both] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
