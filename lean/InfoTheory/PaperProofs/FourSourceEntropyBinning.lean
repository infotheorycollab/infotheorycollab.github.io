import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Defs
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Minimax
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.InfoTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.MultiLetterTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.CitedInputs
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.StochRealize
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HashBinning
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BasicHelpers
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Computability
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.CompactBracket
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BlockSupportApprox
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ComputabilityRegimes
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DominatingSupport
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ParallelBinning
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BinningClosure
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.RationalSourceSupport
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ConverseTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ThreeSourceAndStructural
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Structural
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DyadicInput
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.EffectiveContinuity
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.UniformPositiveReduction
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart1
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart2a
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.SourceChannelTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart2b
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart2c
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart3a
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart3b
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart1
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2a
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2b
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2c
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.PartialDegradationExact
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2d
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart1
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart1b
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart1c
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart2a
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart2b
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart2c

/-!
# Four-Source Entropy Regions: Stochastic Parallel Binning, Hierarchies, and Exact Characterizations

This entry module imports the support modules and checks that each declaration named in the
axiom guard uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Paper-to-Lean Map
- **Remark 1** (Monotone vs. non-monotone costs): `nestedChain_monotone_equiv`
- **Lemma 1** (Stochastic-encoder realization): `stoch_realize`, `S1_subset_kSourceRegion`
- **Lemma 2** (Blackwell contact-set nesting): `blackwell_contact_set_nesting`
- **Proposition 1** (Source refinement, coupling continuity, 3-source projection gap):
  `source_refinement_exact`, `coupling_continuity_bound`,
  `rationalFourSourceEstimator_of_uniformPositive`, `rationalFourSourceEstimator_restrict`,
  `threeSource_projection_gap_two_bits`
- **Theorem 1** (Binning closure, minimax duality, boundary reductions, grid approximation):
  `binningClamp_mem_kSourceRegion`, `kSourceRegion_lower_v0_envelope`,
  `kSourceSupport_neg_w0_nonpos_out`, `kSourceSupport_neg_w0_minimax`,
  `kSourceSupport_neg_w0_large_a0`, `kSourceSupport_neg_w0_large_a0_id`, `kSourceSupport_neg_w0_singleton`,
  `kSourceSupport_neg_w0_dominating`, `kSourceSupport_neg_w0_markov`, `kSourceSupport_large_pos_w0`,
  `kSourceSupport_large_pos_w0_const`, `kSourceSupport_nonneg_out`, `kSourceSupport_neg_w0_grid_approx`,
  `rationalFourSourceSupportAt_error`
- **Corollary 1** (Three-source exactness on `w₀ ≤ 0`):
  `threeSource_w0_zero_formula`, `threeSource_R1_exact_nonpos_w0`
- **Theorem 2** (Parallel binning achievability, nested-chain embedding, product superadditivity):
  `parallelTuple_mem_kSourceRegion`, `RparStoch_clconv_subset_kSourceRegion`,
  `Rm_subset_RparStoch`, `convexHull_Rm_subset_kSourceRegion`,
  `kSourceRegion_prod_superadd`,
  `RparStoch_prod_superadd`, `RparDet_prod_superadd`
- **Theorem 3** (Strict hierarchy of single-letter inner bounds):
  `hierarchy_part_a`, `hierarchy_part_b_i`, `hierarchy_part_b_i_attainment`,
  `hierarchy_part_b_ii_exact`, `hierarchy_part_b_ii_attainment`,
  `hierarchy_part_c`, `hierarchy_part_c_half`, `hierarchy_part_d`
- **Theorem 4** (Two-erasure exactness and attained upper endpoint):
  `two_erasure_converse_bracket`, `two_erasure_upper_endpoint_Rm3`,
  `two_erasure_upper_endpoint_feasible`, `two_erasure_binary_exact`
- **Corollary 2** (Common-statistic erasure region): `common_stat_erasure_region`
- **Theorem 5** (Degraded and less-noisy 4-source exactness):
  `fully_degraded_support_exact`, `nestedEnv_bounded_chain_attained`,
  `fully_degraded_output_region`, `partially_degraded_classI_envelope`,
  `partially_degraded_classI_prime_envelope`, `partially_degraded_classII_prime_envelope`,
  `partially_degraded_classI_R1`, `nonpositiveOutput_support_envelope`,
  `lessNoisy_separator_exact`
- **Theorem 6** (Uniform computability of nested concave envelopes):
  `concaveEnvelope_modulus_preserved`, `simplex_grid_convex_decomp`,
  `concaveEnvelope_grid_error`, `nestedEnvelope_grid_error`, `rationalFullyDegradedSupport`,
  `rationalPartiallyDegradedSupport`, `rationalLessNoisyClassIPrimeSupport`,
  `rationalLessNoisyClassISliceSupport`, `rationalTwoErasureSupport`
-/

run_cmd do
  for result in [
      -- Remark 1 & core region properties
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.nestedChain_monotone_equiv,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceRegion_eq_of_marginals,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceRegion_convex,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceRegion_compact,
      -- Lemma 1
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.stoch_realize,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.S1_subset_kSourceRegion,
      -- Lemma 2
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.blackwell_contact_set_nesting,
      -- Proposition 1
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.source_refinement_exact,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.coupling_continuity_bound,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.dyadicInputCounts_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.uniformDyadicInput_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalSupportRadius_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.channelInputRefinement_support,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.smoothObservation_pos,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.independentObservation_smooth_tv,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.positiveUniformRefinement_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalUniformPositiveTable_cast,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalUniformReductionAt_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalUniformSupportAt_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalFourSourceEstimator_of_uniformPositive,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalFourSourceEstimator_restrict,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.threeSource_projection_gap_two_bits,
      -- Theorem 1
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.binningClamp_mem_kSourceRegion,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceRegion_lower_v0_envelope,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceSupport_neg_w0_nonpos_out,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceSupport_neg_w0_minimax,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceSupport_neg_w0_large_a0,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceSupport_neg_w0_large_a0_id,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceSupport_neg_w0_singleton,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceSupport_neg_w0_dominating,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceSupport_neg_w0_degraded,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceSupport_neg_w0_markov,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceSupport_large_pos_w0,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceSupport_large_pos_w0_const,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceSupport_nonneg_out,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceSupport_neg_w0_grid_approx,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalMinimaxApprox_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.perturbZeroOutput_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalOutputPlaneApprox_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalNonnegOutputApprox_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalSingletonApprox_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalOutputPlaneAt_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalNonpositiveInputAt_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalFourSourceSupportAt_error,
      -- Corollary 1
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.threeSource_w0_zero_formula,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.threeSource_R1_exact_nonpos_w0,
      -- Theorem 2
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.parallelTuple_mem_kSourceRegion,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.RparStoch_clconv_subset_kSourceRegion,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.Rm_subset_RparStoch,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.convexHull_Rm_subset_kSourceRegion,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.kSourceRegion_prod_superadd,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.RparStoch_prod_superadd,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.RparDet_prod_superadd,
      -- Theorem 3 (Parts (a), (b)(i), (b)(ii), (c), (d)) + CitedInputs non-vacuity
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.S1_subset_convexHull_Rm1,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.Rm_mono_stages,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.branch11Psi_at_one,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.hierarchy_part_a,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.hierarchy_part_a_strict,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.hierarchy_part_b_i,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.hierarchy_part_b_i_attainment,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.hierarchy_part_b_ii,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.hierarchy_part_b_ii_attainment,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.hierarchy_part_b_ii_exact,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.hierarchy_part_c,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.hierarchy_part_c_half,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.hierarchy_part_d,
      -- Theorem 4 & Corollary 2
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.erasureProfile_properties,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.two_erasure_converse_bracket,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.two_erasure_upper_endpoint_Rm3,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.two_erasure_upper_endpoint_feasible,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.two_erasure_binary_exact,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.common_stat_erasure_region,
      -- Theorem 5 (Parts (a), (b), (c))
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.fully_degraded_orthant_pmp,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.fully_degraded_exact,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.fully_degraded_support_exact,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.fully_degraded_envelope_exact,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.fully_degraded_output_region,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.nestedEnv_bounded_chain_attained,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.lessNoisy_classI_output_envelope,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.partially_degraded_classI,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.partially_degraded_classI_envelope,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.partially_degraded_classI_prime,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.partially_degraded_classI_prime_envelope,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.partially_degraded_classII_prime,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.partially_degraded_classII_prime_envelope,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.partially_degraded_support_exact,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.lessNoisy_classI_prime_support_exact,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.partially_degraded_whole_orthant_support,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.partially_degraded_orthant_count,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.partially_degraded_classI_R1,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.nonpositiveOutput_support_envelope,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.lessNoisy_separator_exact,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.lessNoisy_separator_envelope_exact,
      -- Theorem 6
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.concaveEnvelope_modulus_preserved,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.simplex_grid_convex_decomp,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.concaveEnvelope_grid_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.nestedEnvelope_grid_error,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.uniform_nested_envelope_approx,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.compactRelaxation_upper,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.RationalOuterGrid.upper_sound,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.RationalOuterGrid.upper_tendsto,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalBlockLower_le,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalBlockLower_tendsto,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalFullyDegradedSupport,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalPartiallyDegradedSupport,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalLessNoisyClassIPrimeSupport,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalLessNoisyClassISliceSupport,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalTwoErasureSupport,
      ``InfoTheory.PaperProofs.FourSourceEntropyBinning.rationalSupportFromBrackets_error] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
