import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrder
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrderEquiv
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrderExtended
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ClosedBkm
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.PsiSeries
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.UnassistedThreshold
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.UnassistedOrder
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ZeroManifolds
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ZeroManifoldsDeriv
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrder
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderBlocks
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderEnvBlocks
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderLimit
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderBivariate
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderBivariateSupport.FaithfulAxes
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderBivariateSupport.QuadraticThreshold
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ClassicalInputThreshold
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.AsymPositivity
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.EntropyTools
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.AsymPositivityFull
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.AsymCapacityAssembly
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ObservableShadowing
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ShadowLiftOnlyIf
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ShadowLiftAttainment
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ShadowLiftMixedStates
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ObservableShadowingUpper
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ObservableShadowingLower
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ShadowingExpansion
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.SingleObservableOptimum
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockRecovery
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BlocklengthLimit
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ChoiPerturbation
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.TensorMixture
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.CitedInputs
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockChannels
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FiniteBlockTheorem
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.DepolFiniteBlock
import Lean

/-!
Axiom-guarded entry module for the preprint
"Depolarizing Side-Channel Positivity, Complete Observable Shadowing, and
Finite-Blocklength Zero-Capacity Neighborhoods".

Every main theorem, proposition, lemma, and corollary formalized in the
`DepolarizingSideChannelPositivitySupport` modules is checked below to depend
only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

run_cmd do
  for result in #[
      -- Module 1: Lemma 1 (BKM Fisher metric, relative-entropy integral identity, less-noisy equivalence)
      ``bkmMetric_eq_resolvent_integral,
      ``bkmMetric_unitary_conj,
      ``relEntNat_eq_bkm_integral,
      ``lem_bkm_equiv_2_to_1,
      ``lem_bkm_equiv_1_to_3,
      ``lem_bkm_equiv_3_to_2_faithful,
      ``lem_bkm_equiv_3_to_2,
      ``lem_bkm_equiv,
      ``lem_bkm_equiv_extended,
      -- Module 2a: Lemma 2 (Closed-form qubit BKM metrics & ψ-bounds)
      ``psiFn_zero,
      ``psiFn_eq_log,
      ``psiFn_hasSum,
      ``psiFn_eq_tsum,
      ``psiFn_hasDerivAt,
      ``phiFn_strictMonoOn,
      ``phiFn_le,
      ``psiFn_le_rpow,
      ``phiFn_ge,
      ``logMean_ge_rpow,
      ``bkm_depol_Z,
      ``bkm_depol_X,
      ``bkm_depolComp_Z,
      ``bkm_depolComp_X,
      ``bkm_depolComp_three_quarters,
      -- Module 2b: Theorem 1 (Exact unassisted less-noisy threshold p_ln)
      ``unassistedF_strictAntiOn,
      ``unassistedF_pLnLo_pos,
      ``unassistedF_pLnHi_neg,
      ``existsUnique_p_ln,
      ``pLn_bracket,
      ``bkm_depol_Z_sub_comp_zero,
      ``bkm_depol_Z_gt_comp_of_lt_pLn,
      ``bkm_depol_Z_le_comp,
      ``bkm_depol_X_le_comp,
      ``thm_unassisted_ln_axial,
      ``depol_isBkmDominated,
      ``thm_unassisted_ln_order,
      ``singleLetterPrivateInfo_eq_zero_of_isLessNoisyRaw,
      ``thm_unassisted_ln_zero,
      ``thm_unassisted_ln_one,
      ``thm_unassisted_ln,
      -- Module 3a: Proposition 1 (Universal BKM zero manifolds, first & second variations)
      ``integral_Ioi_prod_inv_eq_divDiff_log,
      ``bkmMetric_commuting,
      ``bkmMetric_kronecker_right,
      ``bkmMetric_taylor_second,
      ``hasDerivAt_bkmMetric,
      ``tendsto_bkmMetric_second_var,
      ``bkmFirstVar_commuting,
      ``bkmFirstVar_kronecker_right,
      -- Module 3b: Theorem 2 & Appendix A (Fourth-order obstruction, p_* enclosure, order failure)
      ``fourth_order_coeff_eq,
      ``Q2_neg_of_gt_pLn,
      ``max_quadratic_pos_of_discriminant_neg,
      ``discriminantG_pStarLo_neg,
      ``discriminantG_pStarHi_pos,
      ``exists_pStar,
      ``depolRApply_comp,
      ``deltaJ_ex_zero,
      ``deltaJ_ez_zero,
      ``sigmaEps_classical_on_physical_domain,
      ``deltaJ_ex_zero_physical,
      ``deltaJ_ez_zero_physical,
      ``deltaJ_bivariate_remainder,
      ``deltaJ_bivariate_isBigO,
      ``thm_fourth_order_quadratic_threshold,
      ``tendsto_JB_closed_sub_four_psiFn,
      ``tendsto_JEorth_closed_sub_8b_psiFn,
      ``bkm_depolR_eq_JB_closed,
      ``bkm_depolCompR_eq_JEorth_add_JEoff,
      ``tendsto_JEoff_int_sub_4s_psiFn,
      ``thm_fourth_order_limit,
      ``thm_fourth_order_pos,
      ``depolR_relEnt_mono,
      ``thm_fourth_order_not_lessNoisy,
      ``thm_fourth_order_not_lessNoisy_pStarLo,
      ``thm_fourth_order_classical_below_pStar,
      ``thm_fourth_order_classical_separation,
      -- Module 3c: Theorem 3 (Constant-dimension symmetric-side-channel positivity via A_sym & E_{1/2,8})
      ``V_sym_isometry,
      ``V_sym_swap_symm,
      ``AsymCompApply_eq_AsymApply,
      ``AsymApply_pure_surjective,
      ``AsymApply_surjective_rank_le_two,
      ``not_isLessNoisy_of_bkm_gt,
      ``smith_yard_erasure_half_ic,
      ``vnEntropyNat_mul_conjTranspose_eq,
      ``holevoNat_eq_vnEntropyNat,
      ``smith_yard_erasure8_exact,
      ``thm_asym_pos_full,
      ``thm_asym_pos_pStarLo,
      ``thm_asym_capacity_exact,
      -- Module 4: Lemma 3, Theorem 4 & Appendix B (Complete observable shadowing lift norm t_*(p))
      ``lem_shadow_lift_of_opNorm,
      ``lem_shadow_lift_only_if,
      ``lem_shadow_lift_iff,
      ``genericShadowLiftInf_eq_realInf,
      ``lem_shadow_lift_inf_le_one_iff,
      ``lem_shadow_lift_one_le_inf,
      ``lem_shadow_lift_mixed_bound_iff,
      ``lem_shadow_lift_mixed_iff,
      ``lem_shadow_lift_norm_ge_one,
      ``V_depol_isometry,
      ``U1_depol_isometry,
      ``U1_depol_orth_V,
      ``V_depol_pauli_overlap,
      ``U1_depol_pauli_overlap,
      ``J_shadow_hermiticity_preserving,
      ``opNormLe_T_shadow,
      ``shadowD_sub_one_add_fourA,
      ``thm_shadowing_part1_feasible,
      ``shadow_ellipse_le_phi,
      ``thm_shadowing_tStar_unique,
      ``thm_shadowing_slope,
      ``thm_shadowing_single_obs_quarter,
      ``thm_shadowing_single_obs_lb,
      ``thm_shadowing_single_obs_min,
      ``thm_shadowing_single_observable_no_threshold,
      ``satisfiesLiftConstraints_T_shadow,
      ``thm_shadowing_upper_ge_quarter,
      ``thm_shadowing_upper_lt_quarter,
      ``thm_shadowing_lower_lt_quarter,
      ``thm_shadowing_exact_ge_quarter,
      ``thm_shadowing_exact_closed_ge_quarter,
      ``thm_shadowing_iff_quarter_le,
      ``thm_shadowing_exact_lt_quarter,
      ``thm_shadowing_exact_slope,
      ``thm_shadowing_exact_quadratic_remainder,
      ``depol_shadowLiftInf_eq,
      -- Module 5: Theorem 5 (Finite-blocklength zero-Q^(1) and zero-P^(1) neighborhoods)
      ``inv_log_fifteen_gt,
      ``paired_eigenstate_recovery_gap,
      ``open_zero_Q1_neighborhood,
      ``clonerApply_marginal_left,
      ``clonerApply_marginal_right,
      ``thm_finite_block_depol_interval,
      ``log_inv_delta_lt_of_gt_deltaZeroN,
      ``thm_finite_block_depol_log_liminf,
      ``choi_perturbation_mixture,
      ``tensorLinear_weighted_sum,
      ``binaryTensorBranchMass,
      ``traceless_shift_norm_ge_half,
      ``doeblin_contraction_gap,
      ``open_less_noisy_neighborhood_prefactor,
      ``traceNorm_sub_smul_ge_half,
      ``jungeUniversalRecoveryHyp_nonvacuous,
      ``perronFixedPointHyp_nonvacuous,
      ``thm_finite_block_paired_gap_channel,
      ``thm_finite_block_zero_Q1_channel,
      ``stinespring_coherentInfo_max_zero,
      ``singleLetterPrivateInfo_eq_zero_of_faithful_less_noisy,
      ``relEntNat_floor_bound,
      ``finite_block_less_noisy_of_faithful_gap,
      ``thm_finite_block_less_noisy_channel,
      ``thm_finite_block_choi_neighborhoods,
      ``thm_finite_block_zero_Q1_chi_perturbation,
      ``thm_finite_block_lessNoisy_and_zero_P1_of_choi_perturbation,
      ``depol_relativeChoiNorm_quarter,
      ``depolTensor_quarter_paired_state,
      ``thm_finite_block_depol_zero_coherentInfo,
      ``thm_finite_block_depol_positive_log_liminf] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
