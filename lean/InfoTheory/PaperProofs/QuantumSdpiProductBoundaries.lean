import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Damping
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Bell
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Boundary
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.PetzForms
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Odds
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.CurvatureF
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.SkewedBkm
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.PetzChiSq
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.TensorPowerCoherence
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.HalfTracialTensorization
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.OutputTracialTensorization
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.UmegakiPercolation
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.RepetitionBound
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.ConcreteInstantiations
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.BinaryReductionCore
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.BinaryReduction
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Lemma2States
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem4Closed
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem2Repetition
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem2PureBinary
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem1QC
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem1Erasure
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem3RankDeficient
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.PropositionsClosed
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.ProductReferences
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.ComposedAsymptotics
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.BlochAxis
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.UniformLocal
import Lean

/-!
Axiom-guarded entry module for the paper
"Strong Data-Processing Inequalities for Products of Quantum Channels".

Every numbered theorem, proposition, lemma, and corollary in the manuscript
(Theorems 1–4, Propositions 1–3, Lemmas 1–4, Corollary 1) is formalized in the
`QuantumSdpiProductBoundariesSupport` modules and checked below to depend only
on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with
external results as explicit premises (Petz monotonicity in the general metric
theorem, Hiai–Ruskai 2016 Thm. 6.1 for unital qubit `η_D(N) = ‖T‖²`).
The depolarizing specialization, including `c(D_p)`, follows by
`depolarizing_of_unital`. The trace-distance comparison in the text is cited separately.
-/

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

run_cmd do
  for result in #[
      -- Proposition 1 (Bell-state product-reference entanglement separation & CMI)
      ``bellPair_entries, ``bellPair_partialTrace,
      ``localHalfDepolarization_bellPair, ``depolarizedBellPair_partialTrace,
      ``bellEntropyGap_strict, ``bell_input_entropy_gap, ``bell_output_entropy_gap,
      ``bellPairDensity_not_isPPT, ``bellPairDensity_not_isSeparable,
      ``proposition1_bell_obstruction,
      -- Theorem 1 (Umegaki percolation, POVM/c-q/q-c channels, two-support reduction, erasure-product law)
      ``etaD_le_one, ``etaD_apply_le, ``commutingEtaD_le_etaD,
      ``qc_quantum_percolation_pointwise, ``qc_quantum_percolation,
      ``percolation_iterate, ``polytope_two_support_reduction,
      ``erasure_product_eq_of_commuting, ``erasure_depol_exact, ``erasure_binary_copy_ratio,
      ``simultaneous_diag_hermitian, ``quantum_output_binary_reduction,
      ``cq_etaD_eq_commuting, ``cq_etaD_eq_sup_binary,
      ``etaD_nonneg_all, ``etaD_le_one_all, ``umegaki_qc_percolation_all,
      ``povmChannel_isQCChannel, ``umegaki_qc_power_percolation,
      ``embeddedClassicalChannel_isQCChannel, ``embeddedClassical_etaD_eq_etaKL,
      ``umegaki_classical_quantum_percolation,
      ``bec_product_upper, ``erasure_product_upper, ``erasure_product_lower, ``bec_product_lower,
      ``theorem1_erasure_eq_of_commuting, ``theorem1_bec_eq_of_commuting,
      ``hiaiRuskaiThm61_depolarizing_nonvacuous, ``theorem1_erasure_depol_exact,
      -- Lemma 2 & Lemma 3 (BKM curvature integral for states, odds transport, curvatureF)
      ``bkm_pair_integral, ``bregman_le_sup_second_deriv,
      ``binaryCurvature_deriv, ``scalarRepetition_binaryCurvature,
      ``curvatureF_zero, ``curvatureF_one, ``curvatureF_explicit,
      ``curvatureF_strictMonoOn, ``curvatureF_asymptotic, ``curvatureF_continuousOn,
      ``lemma2_localBkm_eq_integral, ``lemma2_negEntropy_second_deriv, ``lemma2_sup_div_eq_sup_localBkm,
      -- Theorem 2 & Proposition 2 (Repetition bound, pure binary c-q tightness, heterogeneous odds)
      ``spectral_pair_eq_rKernel, ``rKernel_hasDerivAt, ``sum_mul_one_sub_le,
      ``mixture_hasDerivAt_and_le, ``single_crossing_integral_comparison,
      ``pureBinaryPhi_eq_integral, ``pureBinaryPhi_strictMonoOn,
      ``pureBinary_localBkm_le_half, ``pureBinary_nCopy_max_overlap,
      ``pureBinary_overshoot_asymptotic, ``pureBinaryCq_numeric_separation,
      ``hetero_odds_iff, ``sherman_morrison_hetero_odds,
      ``binaryMixG_bounds_and_kronPower_ge, ``binaryMixLocalBkm_kronPower_ge,
      ``theorem2_universal_repetition_lb, ``binaryMixLocalBkm_kronPower_ge_of_comm,
      ``binaryLocalRatios_le, ``binaryLocalRatios_eq_of_all, ``theorem2_commuting_output_lb,
      ``binaryMixLocalBkm_eq_of_posDef, ``unital_binaryLocal_max, ``unital_commuting_eq,
      ``depolarizing_of_unital, ``embeddedClassical_etaKL_le_commuting, ``classical_commuting_eq,
      ``theorem2_strict_growth, ``theorem2_tendsto_one,
      ``purePair_cq_etaD_eq, ``theorem2_pureBinary_single,
      ``theorem2_pureBinary_nCopy, ``theorem2_pureBinary_overshoot,
      ``qubitDepolarizingChannel_hasBlochAxisGain, ``proposition2_hetero_odds,
      ``theorem2_purePower_asymptotic, ``theorem2_transported_asymptotic,
      ``theorem2_lower_asymptotic, ``theorem2_classical_asymptotic,
      ``blochOperator_unital, ``blochOperator_max, ``unital_hasBlochAxisGain,
      ``proposition2_unital, ``proposition2_unital_etaD, ``hiaiRuskaiThm61_unital_nonvacuous,
      -- Lemma 1 & Lemma 4 (Petz Hermitian split, primal/dual χ²_κ equivalence)
      ``petzForms_hermitian_split, ``petzPrimalNormSq_hermitian_split,
      ``petzDualNormSq_hermitian_split, ``etaChiSq_le_iff_dual,
      ``etaChiSq_eq_etaChiSqDual, ``etaChiSqSupport_eq_dual_all,
      -- Theorem 3 & Corollary 1 (Half-tracial & output-tracial tensorization, rank-deficient outputs, non-flatness)
      ``petzPrimalNormSq_pythagoras, ``petzPrimalNormSq_maxMixed_kron,
      ``halfTracial_tensorization_upper, ``tensor_etaChiSq_lower, ``halfTracial_tensorization,
      ``petzDualNormSq_pythagoras, ``petzDualNormSq_maxMixed_kron,
      ``outputTracial_tensorization_upper, ``outputTracial_tensorization,
      ``swap_etaChiSq, ``nonflat_necessary_for_violation,
      ``halfTracial_tensorization_rankDef, ``outputTracial_tensorization_rankDef,
      ``corollary1_nonflat_on_support, ``corollary1_bkm_local_no_violation,
      ``corestrictChannel_umegaki, ``bkm_ratio_le_etaDAt_umegaki,
      ``etaChiSqSupport_bkm_le_etaDAt, ``bkm_uniform_local_on_support,
      ``corollary1_bkm_uniform_no_violation,
      -- Theorem 4 (Amplitude damping SLD & Wigner-Yanase non-tensorization, unconditional)
      ``dampAdjoint_apply, ``dampAdjoint_squared_of_zero_entry,
      ``dampAdjoint_centered_variance_gap,
      ``etaChiSq_damp_diag, ``etaChiSq_damp_sld_universal,
      ``sldCoherenceRatio_limit, ``sldBoundaryRatio_strict,
      ``sldBoundaryRatio_tendsto_one, ``sldCoherenceRatio_numeric,
      ``wy_twoCopy_boundary_strict, ``wy_twoCopy_exact_cancellation,
      ``wySingleCopy_tendsto, ``wySingleCopy_numeric,
      ``dampPower_coherence_ratio_lb, ``etaChiSq_dampPower_sld_lb,
      ``etaChiSq_dampPower_wy_twoCopy_lb, ``wy_twoCopy_strict_violation_exists,
      ``sld_global_prodRef_strict_violation_exists,
      ``etaChiSq_set_bddAbove_of_monotoneMean, ``etaChiSq_dampPower_sld_lb_uncond,
      ``etaChiSqProdRef_dampPower_sld_lb, ``etaChiSqProdRef_dampPower_sld_gt_single,
      ``etaChiSqProdRef_dampPower_sld_tendsto_one, ``etaChiSq_damp_wy_eq_wySingleCopy,
      ``etaChiSq_dampPower_wy_twoCopy_lb_uncond, ``etaChiSq_dampPower_wy_nCopy_lb_uncond,
      ``damp_posDef, ``etaChiSqSupport_damp_sld_universal, ``globalChiSq_damp_sld,
      ``wy_twoCopy_violation_eventually, ``wy_nCopy_liminf,
      ``wyCoherenceRatio_limit, ``wy_twoCopy_violation_uncond, ``wy_twoCopy_numeric_uncond,
      ``etaChiSqProdRefPower_le_general, ``etaChiSqProdRefGeneral_le_one,
      ``etaChiSqProdRefGeneral_dampPower_sld_lb, ``etaChiSqProdRefGeneral_dampPower_sld_gt_single,
      ``etaChiSqProdRefGeneral_dampPower_sld_tendsto_one,
      -- Proposition 3 (Skewed BKM boundary saturation & asymmetric protection)
      ``skewedBkmForm_damp_e10, ``skewedBkmRatio_tendsto_one,
      ``bkmCoherenceRatio_asymptotic, ``bkmPrefactor_strictAnti,
      ``bkmProtectF_strictAnti, ``bkmProtectF_half_add_lt_max,
      ``bkm_asymmetric_boundary_protection, ``proposition3_asymmetric_boundary_asymptotic,
      -- Concrete unconditional Petz DPI, Umegaki DPI, and BKM-Umegaki differential link
      ``mkPetzMonotoneMeanOfIntegral, ``sldMonotoneMean, ``bkmMonotoneMean,
      ``umegakiPosDef_eq_bkm_integral, ``umegakiPosDef_dpi,
      ``umegakiD_eq_zero_iff, ``umegakiD_diag_eq_kl, ``umegakiD_block_diag_eq,
      ``matLog_loewner_mono, ``umegakiD_dpi, ``umegakiD_partialTraceB_dpi,
      ``umegakiD_joint_convex_pair, ``umegakiRelEntropy,
      ``umegaki_qc_quantum_percolation_pointwise, ``umegaki_qc_quantum_percolation,
      ``umegaki_commutingEtaD_le_etaD, ``umegakiD_eq_bkm_integral,
      ``umegaki_bkm_local_limit, ``bkm_ratio_le_etaD_umegaki,
      ``etaChiSq_bkm_le_etaD_umegaki, ``commuting_bkm_ratio_le_commutingEtaD_umegaki,
      ``halfTracial_tensorization_sld, ``halfTracial_tensorization_bkm,
      ``outputTracial_tensorization_sld, ``outputTracial_tensorization_bkm,
      ``nonflat_necessary_for_violation_sld, ``nonflat_necessary_for_violation_bkm] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
