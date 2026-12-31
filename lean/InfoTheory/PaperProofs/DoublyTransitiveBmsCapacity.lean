import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.Defs
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.OneSidedIsoperimetry
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.MasterBoundAndTribes
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.BchObstruction
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.BiasedTalagrandAndTau
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.UniversalAndTauAssembly
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.CfsgReduction
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.AlmostSimpleCapacity
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.NonRmTestbeds
import Lean

/-!
# Doubly Transitive Binary Linear Codes on BMS Channels: Master Paper Proofs Entry Module

Exports and axiom-guards all 8 numbered theorems and propositions of
`paper/doubly-transitive-bms-capacity/main.tex`:

- **Theorem 1** (`thm:universal`):
  - Part 1: `biased_talagrand_explicit`, `transitive_ode_amplification`
  - Part 2: `master_block_map_bound`
  - Part 3: `universal_block_map_threshold`
  - Part 4: `universal_min_dist_bound`
- **Proposition 1** (`prop:tribes`): `ben_or_linial_tribes_ceiling`
- **Theorem 2** (`thm:isoperimetry`):
  - Part 1: `onesided_isoperimetry`, `onesided_isoperimetry_constant_exact`
  - Part 2: `stretched_exp_bec_decay`
- **Theorem 3** (`thm:tau_upgrade`):
  - Part 1: `thetaBlk_le_ambiguous_anchor`, `tau_distance_upgrade`
  - Part 2: `ext_bch_cyclotomic_coset_bound`
  - Part 3: `doubly_transitive_sqrt_bound`
- **Proposition 2** (`prop:bch_obstruction`):
  - Part 1: `bch_derivative_nesting`
  - Part 2: `bch_ambient_stabilizers`
  - Part 3: `falik_samorodnitsky_identity`, `conditional_sharp_kkl_root`
- **Theorem 4** (`thm:cfsg`):
  - Part 1: `psl2_q_classification`
  - Part 2: `psu3_q_elimination`
  - Part 3: `ree_2g2_elimination`
  - Part 4: `alternating_no_nontrivial_code`, `rank1_char2_defect_zero`
  - Part 5: `cfsg_odd_char_dichotomy`
- **Theorem 5** (`thm:almost_simple`):
  - Part 1: `blockMapError_zeroPad`, `psl_d_2_punctZero_blockMap_le`, `psl_d_2_punct_blockMap_le`
  - Part 2: `quadricRmDim_diff`, `sp2m_quadric_rm_bms_capacity`
  - Part 3: `peeling_score_deriv_neg`, `hyperplane_peeling_union_vanishes`
- **Theorem 6** (`thm:testbeds`):
  - Part 1: `sp2m_plotkin_dim`
  - Part 2: `dw_line_axiom`, `ciso_rate_le_third`, `lagrangianZeroInd_not_mem_quadricRm`,
            `plotkin_4way_polarized_capacities`
  - Part 3: `pg2_ising_partition_sum`, `pg2_ising_anf_degree_witness`

All declarations depend ONLY on the three standard Lean 4 axioms
`propext`, `Classical.choice`, `Quot.sound` (verified by the `run_cmd` guard below).
-/

namespace InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity

open Lean

-- Standard-axiom guard checking every exported paper theorem and proposition against
-- `#[``propext, ``Classical.choice, ``Quot.sound]`.
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Name := #[
    -- Theorem 1
    ``biased_talagrand_explicit,
    ``transitive_ode_amplification,
    ``master_block_map_bound,
    ``universal_block_map_threshold,
    ``universal_min_dist_bound,
    -- Proposition 1
    ``ben_or_linial_tribes_ceiling,
    -- Theorem 2
    ``onesided_isoperimetry,
    ``onesided_isoperimetry_constant_exact,
    ``stretched_exp_bec_decay,
    -- Theorem 3
    ``thetaBlk_le_ambiguous_anchor,
    ``tau_distance_upgrade,
    ``ext_bch_cyclotomic_coset_bound,
    ``doubly_transitive_sqrt_bound,
    -- Proposition 2
    ``bch_derivative_nesting,
    ``bch_ambient_stabilizers,
    ``falik_samorodnitsky_identity,
    ``conditional_sharp_kkl_root,
    -- Theorem 4
    ``psl2_q_classification,
    ``psl2_self_duality_split,
    ``psu3_deligne_lusztig_clifford,
    ``psu3_q_elimination,
    ``ree_2g2_elimination,
    ``odd_affine_elimination,
    ``odd_psl_high_dim_elimination,
    ``alternating_no_nontrivial_code,
    ``rank1_char2_defect_zero,
    ``cfsg_odd_char_dichotomy,
    ``cfsg_master_reduction,
    -- Theorem 5
    ``blockMapError_zeroPad,
    ``psl_d_2_punctZero_blockMap_le,
    ``psl_d_2_punct_blockMap_le,
    ``anf_expansion,
    ``codeDim_rmCode,
    ``psl_d_2_uniserial,
    ``psl_d_2_all_codes_bms_capacity,
    ``psl_d_2_gl2_invariant_bms_capacity,
    ``quadricRmDim_diff,
    ``sp2m_quadric_rm_bms_capacity,
    ``sp2m_quadric_rm_minus_bms_capacity,
    ``quadricRmExt_orthog,
    ``quadricRmDim_dual_sum,
    ``codeDim_add_quadricDual,
    ``quadricRm_exact_duality_and_spin_sandwich,
    ``sp2m_quadric_rm_dual_bms_capacity,
    ``peeling_score_deriv_neg,
    ``hyperplane_peeling_union_vanishes,
    ``projRm_hyperplane_peeling_exact,
    ``projRm_doubling_into_middle_third,
    ``projRm_bit_and_block_map_bms_capacity,
    -- Theorem 6
    ``sp2m_plotkin_dim,
    ``sp2m_universal_plotkin_decomposition,
    ``dw_line_axiom,
    ``ciso_rate_le_third,
    ``lagrangianZeroInd_not_mem_quadricRm,
    ``cIsoCode_not_le_quadricRm,
    ``aIsoCode_le_rmCode,
    ``aIsoK1_dim_le_rm,
    ``aIsoCode_bms_capacity_half,
    ``plotkin_4way_polarized_capacities,
    ``pg2_ising_partition_sum,
    ``isingCodeDim_full_eq,
    ``isingCodeDim_le_full,
    ``pg2_ising_anf_degree_witness
  ]
  for decl in targets do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError s!"Declaration {decl} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity
