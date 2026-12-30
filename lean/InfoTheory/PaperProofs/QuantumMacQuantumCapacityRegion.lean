import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.EntryOracles
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.HelperExtension
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.WAsymptotics
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MultiSender
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MixedReferences
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MatrixSwitch
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MatrixSectors
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MatrixRegion
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Concavity
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Defs
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.CitedInputs
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Lemma1And2
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Theorem1OneSided
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Theorem2SectorCov
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Theorem3Switch
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Theorem4Breakdown
import Lean

/-!
# Axiom-Guarded Entry Module: Degradable Quantum Multiple-Access Capacity Regions

Entry module for the paper
*"Degradable Quantum Multiple-Access Channels: Single-Letter Capacity Regions and Obstructions"* (`paper/quantum-mac-quantum-capacity-region/main.tex`).

The following conditional results, concrete calculations and non-vacuity witnesses are
checked below to depend ONLY on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion

run_cmd do
  for result in #[
      -- Non-vacuity witnesses for CitedInputs
      ``trivialQMAC_entropyInputs_nonempty,
      ``trivialQMAC_continuityInputs_nonempty,
      ``axis1_achievable,
      ``axis2_achievable,
      -- Lemma 1 (Degradable QMAC triples)
      ``Parallel.entropy_tensor,
      ``Parallel.matrixTriple_add,
      ``Parallel.entropy_continuity,
      ``Parallel.compact_system_T1,
      ``Parallel.matrix_inputs,
      ``Parallel.system_product_inputs,
      ``Parallel.matrix_region,
      ``Parallel.matrix_strict,
      ``Parallel.matrix_strict_second,
      ``Parallel.individual_nonneg,
      ``Parallel.individual_concave_left,
      ``Parallel.individual_concave_right,
      ``Parallel.sumCut_le_add,
      ``Parallel.sumCut_eq_ci,
      ``Parallel.sumCut_nonneg,
      ``Parallel.sumCut_concave_left,
      ``Parallel.sumCut_concave_right,
      ``Parallel.sumCut_subadditive,
      ``Parallel.matrix_one_sided,
      ``lemma1_degradable_triples,
      -- Lemma 2 (Compactness, convexity, achievability, and computability of Q_TS^(1))
      ``Parallel.Grid.dominates,
      ``Parallel.Grid.partial_error,
      ``Parallel.Grid.approximation,
      ``Parallel.Grid.compute_correct,
      ``Parallel.Grid.compute_accuracy,
      ``isCompact_QTSRegion,
      ``QTS_subset_OneSidedCQ,
      ``lemma2_part1_QTS_compact_convex_achievable,
      ``tendsto_winterModulus_zero,
      ``finite_net_of_compact,
      ``lemma2_part2_QTS_computable,
      -- Theorem 1 (One-sided-product collapse & support-function reduction)
      ``Parallel.fixSender_degrades,
      ``Parallel.powers_degrades,
      ``Parallel.singleUserFacts,
      ``Parallel.induced_nonneg_concave,
      ``Parallel.pureEntropy,
      ``Parallel.ci_eq_cond,
      ``Parallel.fixed_sender_concave,
      ``Parallel.ci_product_eq,
      ``Parallel.entropy_difference_subadditive,
      ``Parallel.ci_subadditive,
      ``Parallel.own_density_product,
      ``Parallel.other_density_product,
      ``Parallel.slot_tensor,
      ``Parallel.slot_parallel,
      ``Parallel.blockCond_le_sum,
      ``Parallel.parallel_cond_le,
      ``Parallel.fixSender_isometry,
      ``Parallel.product_purification,
      ``Parallel.product_cond_le,
      ``Parallel.RealizesCut.le_sum,
      ``theorem1_part1_own_product,
      ``theorem1_part2_other_product,
      ``theorem1_part3_one_sided_collapse,
      ``theorem1_part4_support_function,
      ``theorem1_part4_strict_separation,
      -- Theorem 2 & Corollary 1 (Sector-covariant & Hadamard-complement QMACs)
      ``Parallel.Cov.lift,
      ``Parallel.Cov.invariant,
      ``Parallel.sector_individual,
      ``Parallel.sector_slot,
      ``Parallel.design_region,
      ``Parallel.matrix_sector_region,
      ``Parallel.recovery_isometry,
      ``Parallel.signs_design,
      ``Parallel.matrixTriple_cq,
      ``Parallel.matrix_hadamard_region,
      ``Parallel.coherentBlock_eq_mix,
      ``Parallel.slot_mixBlock,
      ``Parallel.coherentBlock_cond_le,
      ``concave_ensemble_ge,
      ``SectorCovariantData.twirl_dom,
      ``SectorCovariantData.slot_laws_dom,
      ``theorem2_sector_covariant_region,
      ``hadamard_branch_orthogonality,
      ``branch_measurement,
      ``hadamard_degrading,
      ``fourier_phase_twirl_eq_diag,
      ``corollary1_hadamard_region,
      -- Theorem 3 & Proposition 1 (Switch QMAC non-truncation, non-monotonicity, m-sender gap)
      ``b3_rational_bounds,
      ``log2_three_ne_nat_div,
      ``n_q1Star_not_nat,
      ``V_sw_isometry,
      ``V_sw_inter_sector_decoherence,
      ``Parallel.FlatRanks.entropy_average,
      ``Parallel.sw_isometry,
      ``Parallel.sw_triple,
      ``Parallel.sw_region,
      ``Parallel.sw_intercept,
      ``Parallel.ensemble_exists,
      ``Parallel.mixed_domination,
      ``Parallel.mixed_subset,
      ``Parallel.sw_mixed_bound,
      ``switch35_exact_region,
      ``amgm_slot_bound,
      ``sum_sqrt_ge_floor_sqrt,
      ``switch35_slot_upper_bound,
      ``switch35_schedule,
      ``switch35_closed_form_and_non_truncation,
      ``switch35_n1_exact,
      ``switch35_mixed_non_attainment,
      ``switch35_non_monotone,
      ``Parallel.Family.optimal,
      ``Parallel.Multi.m_degrades,
      ``Parallel.Multi.branch_value,
      ``Parallel.Multi.mode_optimal,
      ``Parallel.Multi.mode_attained,
      ``Parallel.Multi.factor,
      ``Parallel.Multi.encode,
      ``Parallel.Multi.superposition,
      ``Parallel.Multi.sqrt_independent,
      ``Parallel.Multi.block_channel,
      ``Parallel.Multi.rawCut_eq,
      ``Parallel.Multi.profiles_eq,
      ``Parallel.Multi.finite_profiles,
      ``Parallel.Multi.time_profiles,
      ``Parallel.Multi.separation,
      ``proposition1_msender_separation,
      -- Theorem 4 (Unbounded breakdown of pointwise subadditivity on M_0 and M_0 ⊗ N_1)
      ``V_M0_isometry,
      ``V_M0_self_complementary,
      ``M2_trace_and_det,
      ``theorem4_step1_single_use_asymp,
      ``M0_exact_vector_cancellation,
      ``sum_count1_sq,
      ``M0_exact_binomial_second_moment,
      ``Parallel.Spectral.summed,
      ``Parallel.Spectral.entropy_expansion,
      ``Parallel.Spectral.Blocks.energy_difference,
      ``Parallel.Spectral.coefficient,
      ``Parallel.Spectral.w_blocks,
      ``Parallel.Spectral.f_eq,
      ``Parallel.Spectral.w_marginal,
      ``Parallel.Spectral.block_growth,
      ``Parallel.Spectral.marginal_growth,
      ``Parallel.Spectral.violation,
      ``theorem4_breakdown_asymptotics,
      ``breakdown_ratio_tendsto_atTop,
      ``Parallel.Multi.qubit_ceiling,
      ``Parallel.Extension.helper_region,
      ``Parallel.Extension.sum_capacity,
      ``Parallel.Extension.normalized,
      ``Parallel.Extension.block_eq,
      ``Parallel.Extension.slots_eq,
      ``Parallel.Extension.violation,
      ``V_N1_isometry,
      ``V_N1_degradable] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion
