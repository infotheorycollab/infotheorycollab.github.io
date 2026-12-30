import InfoTheory.PaperProofs.PauliHashingGapSupport.Basic
import InfoTheory.PaperProofs.PauliHashingGapSupport.ChainAndEntropy
import InfoTheory.PaperProofs.PauliHashingGapSupport.UniformBound
import InfoTheory.PaperProofs.PauliHashingGapSupport.Sharpness
import InfoTheory.PaperProofs.PauliHashingGapSupport.GrowingBlocks
import InfoTheory.PaperProofs.PauliHashingGapSupport.RecoveryBound
import InfoTheory.PaperProofs.PauliHashingGapSupport.FlagFloor
import InfoTheory.PaperProofs.PauliHashingGapSupport.ResolventHessian
import InfoTheory.PaperProofs.PauliHashingGapSupport.QuantumBridge
import InfoTheory.PaperProofs.PauliHashingGapSupport.SharpnessBridge
import InfoTheory.PaperProofs.PauliHashingGapSupport.Theorem1LocalActual
import InfoTheory.PaperProofs.PauliHashingGapSupport.Theorem2Actual
import InfoTheory.PaperProofs.PauliHashingGapSupport.AppendixBActual
import InfoTheory.PaperProofs.PauliHashingGapSupport.Lemma1Inductive
import InfoTheory.PaperProofs.PauliHashingGapSupport.SymmetricSideChannel
import InfoTheory.PaperProofs.PauliHashingGapSupport.Theorem3Actual
import InfoTheory.PaperProofs.PauliHashingGapSupport.Proposition1Actual

/-!
# Quantitative Hashing-Gap Bounds for Low-Noise Pauli Channels

Entry module for the Lean 4 formalization of `paper/pauli-hashing-gap/main.tex`.

## Paper-to-Lean Verification Map

* **Cited external theorems & non-vacuity witnesses** (`CitedInputs.lean`, `Proposition1Helpers.lean`):
  - `FrenkelDivIntegral` (Frenkel 2023, Thm. 6): witnessed by `frenkelDivIntegralAt_self`.
  - `PartialTraceDPI` (Lindblad 1975 / Uhlmann 1977 data processing for partial trace):
    witnessed by `partialTraceDPIAt_self`.
  - `JungeRecoveryIneq` (Junge et al. 2018, Thm. 2.1 rotated Petz recovery inequality):
    witnessed by `jungeRecoveryAt_product`.
* **Lemma 1 (Local-to-global telescoping for channels)** (`Lemma1Inductive.lean`,
  `Lemma1Channels.lean`, `HybridTelescoping.lean`, `Lemma1AndCapacity.lean`):
  `relEntropyNat_product_target`, `lemma1_channels_ind`, `lemma1_channels`,
  `pauliPowerChannel_applyMat`, `vnEntropyNat_compPowerChannel_eq`.
* **Lemma 2 (Two-sided spectral enclosure for actual density matrices)** (`Lemma2Matrices.lean`,
  `PosPartTrace.lean`, `ChainAndEntropy.lean`):
  `bkmForm_half_eq_integral_posPartTrace`, `lemma2_matrices` (conditional on `FrenkelDivIntegral`).
* **Theorem 1 (Uniform low-noise hashing-gap upper bound for actual states & channels)**
  (`Theorem1LocalActual.lean`, `Lemma1Inductive.lean`, `LocalSpectralExpand.lean`,
  `LocalBoundActual.lean`, `UniformBound.lean`, `QuantumBridge.lean`):
  `theorem1_local_bb84_actual`, `theorem1_local_genPauli_actual`,
  `theorem1_local_genPauli_uniform_actual`, `theorem1_block_bb84_actual`,
  `theorem1_block_genPauli_actual`, `theorem1_quantumCapacity_bb84_actual`,
  `theorem1_quantumCapacity_genPauli_actual`.
* **Theorem 2 (Sharpness of the local bottleneck)** (`Theorem2Actual.lean`, `Sharpness.lean`,
  `SharpnessBridge.lean`):
  `localGapSup_le_bb84`, `localGapSup_le_genPauli`, `localGapSupSepQubit_le_localGapSup`,
  `theorem2_bb84_actual`, `theorem2_concrete_general`.
* **Remark 2 (Symmetric-side-channel capacity `Q_ss`)** (`SymmetricSideChannel.lean`):
  `symmetricSideCapacity_le_of_local`, `hashingRate_le_symmetricSideCapacity`,
  `remark2_Qss_witness_ge`, `remark2_bb84_bounds`, `remark2_bb84_strict_gt`,
  `remark2_bb84_exponent`.
* **Theorem 3 (Growing-block uniqueness & Pauli-string retention)** (`Theorem3Actual.lean`,
  `PauliStrings.lean`, `PauliSubsetBound.lean`, `GrowingBlocks.lean`, `ResolventHessian.lean`):
  `pauli_parseval`, `pauli_subset_sum_le`, `env_deficit_le_pauli_sum`,
  `theorem3_htri_actual`, `theorem3_uniqueness_actual`, `theorem3_simultaneous_range`.
* **Proposition 1 (Rotated Petz recovery ceiling for BB84)** (`Proposition1Actual.lean`,
  `Proposition1Helpers.lean`, `FidelityCore.lean`, `FidelityProps.lean`, `RecoveryBound.lean`):
  `purifiedDist_triangle`, `purifiedDist_flip_contraction`, `entropy_increase_unitaryMix`,
  `proposition1_local_actual`, `proposition1_block_actual`, `proposition1_capacity_actual`.
* **Table I & Appendix B (Exact flag-channel floor for BB84)** (`AppendixBActual.lean`,
  `FlagFloor.lean`):
  `flagState_posSemidef`, `flagState_trace`, `flagState_purity_eq`,
  `appendixB_minFlagEntropy_tendsto`.
-/

open Lean InfoTheory.PaperProofs.PauliHashingGap in
run_cmd do
  for result in [
      -- Basic.lean
      ``binEntNat_nonneg, ``binEntNat_le_log_two,
      ``vnEntropyNat_eq_sum_eigenvalues, ``vnEntropyNat_diag,
      ``vnEntropyNat_mul_conjTranspose_eq_conjTranspose_mul,
      ``pauliMat_isHermitian, ``pauliMat_mul_self, ``pauliMat_conj_eq, ``pauliMat_trace_mul,
      ``bb84Law_sum, ``genPauliLaw_sum, ``pauliMultiplier_bb84, ``pauliMultiplier_gen,
      ``shannonEntNat_bb84, ``hashingRate_bb84,
      ``pauliB_pauliMat, ``pauliB_maxMixed2, ``pauliE_maxMixed2,
      ``logDivDiff_eq_gFn, ``arithWeight_eq_fFn,
      -- CitedInputs.lean (non-vacuity witnesses)
      ``posPartTrace_eq_sum, ``posPartTrace_nonneg, ``posPartTrace_eq_zero_of_neg_posSemidef,
      ``relEntropyNat_self, ``frenkelDivIntegralAt_self, ``partialTraceDPIAt_self,
      -- ChainAndEntropy.lean & Lemma2Matrices.lean (Lemmas 1 & 2)
      ``lemma1_telescoping,
      ``proj_row_normSq_sum, ``trace_proj_mul_le_sqrt_arithForm,
      ``sqrt_mul_sub_le_div_four, ``convex_endpoint_bound,
      ``integral_lemma2_lower_const, ``integral_lemma2_upper_part1,
      ``integral_lemma2_upper_part2, ``lemma2_spectral_enclosure,
      ``bkmForm_half_eq_integral_posPartTrace, ``lemma2_matrices,
      -- UniformBound.lean & Theorem1LocalActual.lean (Theorem 1 local)
      ``gFn_mono, ``gFn_lipschitz_one, ``fFn_le_gFn,
      ``four_q_log_inv_lt, ``general_shift_excess_lt,
      ``bb84_shift_bounds, ``genPauli_shift_bounds,
      ``three_regime_pointwise, ``exp_neg_mul_pos_sub_le, ``mode_oriented_sum_le,
      ``theorem1_local_bound, ``theorem1_block_bound, ``theorem1_capacity_bound,
      ``reduce_to_diag_pos_marginal,
      ``theorem1_local_bb84_actual, ``theorem1_local_genPauli_actual,
      ``theorem1_local_genPauli_uniform_actual,
      -- Lemma1Channels.lean, Lemma1AndCapacity.lean, Lemma1Inductive.lean (Lemma 1 & Theorem 1 capacity)
      ``relEntropyNat_product_target, ``pauliPowerChannel_applyMat,
      ``vnEntropyNat_compPowerChannel_eq, ``lemma1_channels_ind, ``lemma1_channels,
      ``theorem1_block_bb84_actual, ``theorem1_block_genPauli_actual,
      ``theorem1_quantumCapacity_bb84_actual, ``theorem1_quantumCapacity_genPauli_actual,
      -- Sharpness.lean, SharpnessBridge.lean, Theorem2Actual.lean (Theorem 2)
      ``witnessX_bounds, ``binEntNat_witnessX_ge, ``shannonEntNat_mix_le_tangent,
      ``pauliPhasePerm_conjTranspose_mul_diag, ``witnessEnvFactor_gram_eq_diag,
      ``witnessEnv_entropy_eq, ``witnessGain_ge_obstruction, ``bb84_witness_pos_all_q,
      ``theorem1U_scaled_log_tendsto, ``witness_scaled_log_eventually_ge,
      ``theorem2_sharp_local_limit,
      ``witnessState_isSeparable, ``witnessMat_partialTraceA,
      ``vnEntropyNat_pauliExt_witnessMat, ``witnessState_relEntropyB_eq,
      ``witnessEnvOut_eq_compChannel, ``witnessState_relEntropyE_eq,
      ``witnessState_localGap_ge, ``bb84_concrete_separable_pos,
      ``theorem2_capacity_limsup, ``theorem2_concrete_bb84,
      ``relEntropyNat_nonneg, ``localDivB_nonneg,
      ``localGapSup_le_bb84, ``localGapSup_le_genPauli,
      ``localGapSupSepQubit_le_localGapSup, ``witnessState_localDiv_sub_eq,
      ``theorem2_bb84_actual, ``theorem2_concrete_general,
      -- SymmetricSideChannel.lean (Remark 2)
      ``symmetricSideCapacity_le_of_local, ``hashingRate_le_symmetricSideCapacity,
      ``symWitnessMat_posSemidef, ``symWitnessMat_sym, ``symWitnessMat_traceOutF',
      ``remark2_Qss_witness_ge, ``remark2_bb84_bounds, ``remark2_bb84_strict_gt,
      ``remark2_bb84_exponent,
      -- GrowingBlocks.lean, ResolventHessian.lean, PauliStrings.lean, PauliSubsetBound.lean, Theorem3Actual.lean (Theorem 3)
      ``logDivDiff_le_inv_sqrt, ``klScalar_nonneg, ``klScalar_eq_zero_iff,
      ``clip_quad_bound, ``clip_tail_bound,
      ``sum_subset_retention, ``random_subset_retention,
      ``theorem3_criterion_forces_zero, ``theorem3_simultaneous_range,
      ``posDef_inv_anti, ``relEntropyNat_le_bkmForm_diag, ``relEntropyNat_le_bkmForm,
      ``pauli_reconstruct, ``pauli_parseval, ``pauliCoeff_channelPowerApply,
      ``pauli_subset_sum_le, ``env_deficit_le_pauli_sum,
      ``theorem3_htri_actual, ``theorem3_uniqueness_actual,
      -- RecoveryBound.lean, FidelityCore.lean, FidelityProps.lean, Proposition1Helpers.lean, Proposition1Actual.lean (Proposition 1)
      ``rotatedPetz_multiplier_bb84, ``binEntNat_mono_half, ``neg_two_log_ge_one_sub_sq,
      ``recovery_scalar_max, ``proposition1_local, ``proposition1_block,
      ``proposition1_capacity,
      ``rootFidelity_eq_trace_matSqrt, ``exists_unitary_rootFidelity, ``rootFidelity_bounds,
      ``rootFidelity_unitary_conj, ``rootFidelity_symm,
      ``rootFidelity_le_unitaryMix, ``purifiedDist_triangle, ``purifiedDist_flip_contraction,
      ``jungeRecoveryAt_product, ``entropy_increase_unitaryMix,
      ``proposition1_local_actual, ``proposition1_block_actual, ``proposition1_capacity_actual,
      -- FlagFloor.lean & AppendixBActual.lean (Table I & Appendix B)
      ``one_sub_purity_le_entropy, ``flag_entropy_sandwich,
      ``explicitFlags_tail_upper, ``cauchy_binet_two_minors_le_half_impurity,
      ``flag_sign_obstruction, ``flag_M0i_lower,
      ``flag_upper_asymptotic, ``flag_lower_asymptotic,
      ``flagState_posSemidef, ``flagState_trace, ``flagState_purity_eq,
      ``appendixB_minFlagEntropy_tendsto,
      -- QuantumBridge.lean
      ``pauliQuantumChannel_applyMat, ``pauliQuantumChannel_complementaryMat,
      ``channelPowerApply_pauli_maxMixedN, ``channelPowerCompApply_pauli_maxMixedN,
      ``coherentInfoN_pauli_maxMixedN, ``hashingRate_le_coherentInfoRegN,
      ``eq_gain_core, ``pauliContraction_col_normSq_le_one,
      ``theorem1_quantumCapacity_core
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
