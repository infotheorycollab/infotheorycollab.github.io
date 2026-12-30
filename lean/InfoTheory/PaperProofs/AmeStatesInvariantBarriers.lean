import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.ShorLaflamme
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.RainsShadow
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.TwoCopyCommutant
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.ThreeCopyContraction
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.Ame72Refutation
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.Ame84Barrier
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.Ame84Theorem5

/-!
# Two- and Three-Copy Invariant Tests for Absolutely Maximally Entangled States

Guarded entry module for `paper/ame-states-invariant-barriers/main.tex`:
- **Theorem 1 (`thm:sl-scott`) & Appendix A (`app:sl-odd`):** `shorLaflamme_iff_scott`
- **Theorem 2 (`thm:shadow-collapse`):** `rainsShadow_odd_eq_zero`, `rainsShadow_even_eq`,
  `rainsShadow_lower_bound`, `one_sub_inv_gt_two_div_sqrt_iff`, `threshold_bracket`,
  `rainsShadow_negative_witnesses`
- **Corollary 1 (`cor:2copy-barrier`):** `two_copy_barrier_ge_six`,
  `local_UU_commutant`, `local_UUbar_commutant`, `nparty_UU_psd_cone`, `nparty_UUbar_psd_cone`,
  `trace_rainsProj_rho_rho`, `trace_bellProjK_rho_rhostar`, `trace_bellProj_rho_rhostar`,
  `trace_rainsProj_isAME`, `trace_bellProj_isAME`, `corollary1_operator_two_copy_barrier`
- **Theorem 3 (`thm:3copy-contraction`):** `g36_h18_g72_structure`, `g72_split_iff_strict`,
  `threeCopyTrace_g36_inv`, `threeCopyTrace_contraction`, `split_orbit_bound`,
  `split_unconstrained_at_15`, `exact_orbit_counts`
- **Theorem 4 (`thm:ame72`):** `s3_central_projectors_spec`, `O7_exact_expansion_check`,
  `O7_rational_formula`, `O7_eval_d2_d3`, `O7Expectation_nonneg`, `O7Expectation_ame7_eq`,
  `no_AME_7_2`, `O7_k0_slice_uniqueness`, `ray2_eval_d2`
- **Theorem 5 (`thm:ame84-barrier`) & Appendix B (`app:dicke`):**
  local algebraic/combinatorial backbone (`localP_mul`, `localP_transpose`, `matTrace4_localP`,
  `ptCopy2_trace_duality`, `localQ_mul_eq_wbMulCoeff`, `matTrace4_localQ`,
  `s3_artin_wedderburn_d4`, `wb_artin_wedderburn_d4`, `bose_symmetric_copy_ppt_all`,
  `L8_unit_trace_and_symmetries`, `L8_exact_four_party_marginals`, `ame84_block_structure`,
  `dicke_exponent_even`, `sylvester_diagonal_congruence`) plus the full operator-level
  global block reduction and Appendix B Dicke block-entry formula (`Phi8_injective`,
  `Psi8_injective`, `sigma8_operator_properties`, `LocalAW4.global_artin_wedderburn_psd`,
  `sym_pauli_sum_mem_spinAlg`, `spinAlg_posSemidef_of_dickeBlocks`, `dicke_pauli_sum_eq`,
  `appendixB_block_entry_eq`, `isPSD_of_ldlt`, `trace_mul_nonneg_of_posSemidef`,
  `global_psd_of_dickeBlocksQ`, `theorem5_ame84_full_barrier`), bridging cleanly to the finite
  190-block exact rational `LDL^T` certificate `Ame84RationalBlocksPSD` (`code/verify_all.py`).
-/

open Lean InfoTheory.PaperProofs.AmeStatesInvariantBarriers in
run_cmd do
  for result in [
      -- Theorem 1 & Appendix A
      ``shorLaflamme_iff_scott,
      -- Theorem 2 & Corollary 1
      ``rainsShadow_odd_eq_zero,
      ``rainsShadow_even_eq,
      ``rainsShadow_lower_bound,
      ``one_sub_inv_gt_two_div_sqrt_iff,
      ``threshold_bracket,
      ``rainsShadow_negative_witnesses,
      ``two_copy_barrier_ge_six,
      ``local_UU_commutant,
      ``local_UUbar_commutant,
      ``nparty_UU_psd_cone,
      ``nparty_UUbar_psd_cone,
      ``trace_rainsProj_rho_rho,
      ``trace_bellProjK_rho_rhostar,
      ``trace_bellProj_rho_rhostar,
      ``trace_rainsProj_isAME,
      ``trace_bellProj_isAME,
      ``corollary1_operator_two_copy_barrier,
      -- Theorem 3
      ``g36_h18_g72_structure,
      ``g72_split_iff_strict,
      ``threeCopyTrace_g36_inv,
      ``threeCopyTrace_contraction,
      ``split_orbit_bound,
      ``split_unconstrained_at_15,
      ``exact_orbit_counts,
      -- Theorem 4
      ``s3_central_projectors_spec,
      ``O7_exact_expansion_check,
      ``O7_rational_formula,
      ``O7_eval_d2_d3,
      ``O7Expectation_nonneg,
      ``O7Expectation_ame7_eq,
      ``no_AME_7_2,
      ``O7_k0_slice_uniqueness,
      ``ray2_eval_d2,
      -- Theorem 5 & Appendix B
      ``localP_mul,
      ``localP_transpose,
      ``matTrace4_localP,
      ``ptCopy2_trace_duality,
      ``localQ_mul_eq_wbMulCoeff,
      ``matTrace4_localQ,
      ``s3_artin_wedderburn_d4,
      ``wb_artin_wedderburn_d4,
      ``bose_symmetric_copy_ppt_all,
      ``L8_unit_trace_and_symmetries,
      ``L8_exact_four_party_marginals,
      ``ame84_block_structure,
      ``dicke_exponent_even,
      ``sylvester_diagonal_congruence,
      ``LocalAW4.global_artin_wedderburn_psd,
      ``sym_pauli_sum_mem_spinAlg,
      ``spinAlg_posSemidef_of_dickeBlocks,
      ``dicke_pauli_sum_eq,
      ``appendixB_block_entry_eq,
      ``Phi8_injective,
      ``Psi8_injective,
      ``sigma8_operator_properties,
      ``isPSD_of_ldlt,
      ``trace_mul_nonneg_of_posSemidef,
      ``global_psd_of_dickeBlocksQ,
      ``theorem5_ame84_full_barrier] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
