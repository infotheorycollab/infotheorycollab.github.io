import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.Model
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.ShearerStep
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.Prelim
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.ShearerConverse
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.LinearScheme
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.SeparatorMachinery
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.KoszulPlucker
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.KoszulScheme
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.Feasibility
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.KoszulMain
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.SeparatorPart2
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.SeparatorPart3
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.CycleConverses
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.CycleConversesPart2
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.CycleFloor
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.RadoConverse
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.RadoAchievability
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.SymmetricCapacity
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.C4Capacity
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.K2mCapacity
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.DiamondCapacity
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.DiamondObstruction
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.C5CyclesCapacity
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.CKCyclesCapacity
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.CKTwoCompCapacity
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.CKSjAndThm9

/-!
# Secure Aggregation With Groupwise Keys: Joint Capacity and Hypergraph Topologies

Guarded entry module for `paper/secure-aggregation-groupwise-keys-capacity/main.tex`
(full closure of all 15 numbered results: Lemmas 1–5, Theorems 1–9, Proposition 1):

- **Lemma 1 (`lem:prelim`):**
  `lem_prelim_round1_privacy`, `lem_prelim_individual_det`,
  `lem_prelim_universal_bounds`, `lem_prelim_coalition_chaining`
- **Theorem 1 (`thm:sym-joint`):**
  `thm_sym_joint`
- **Theorem 2 (`thm:shearer-converse`):**
  `thm_shearer_master_inequality`, `thm_shearer_symmetric_converses`
- **Lemma 2 (`lem:cv-iso`):**
  `lem_cv_iso`
- **Lemma 3 (`lem:r1-rank`):**
  `lem_r1_rank`
- **Lemma 4 (`lem:koszul`):**
  `lem_koszul`
- **Lemma 5 (`lem:euler-pack`):**
  `lem_euler_pack`
- **Theorem 3 (`thm:koszul-scheme`):**
  `thm_koszul_scheme_part1`, `thm_koszul_scheme_part2_achievability`,
  `thm_koszul_scheme_part2_blocklength_lower`,
  `thm_koszul_scheme_part2_prefixed_achievability`,
  `thm_koszul_scheme_part2_prefixed_converse`
- **Theorem 4 (`thm:feasibility-corner`):**
  `thm_feasibility_sufficiency`, `thm_feasibility_iff`,
  `thm_optimal_corner_core_bound`, `thm_optimal_corner_small_edges_impossible`,
  `thm_optimal_corner_degree_lower`, `thm_optimal_corner_graph_necessity`
- **Theorem 5 (`thm:rado-dichotomy`):**
  `thm_rado_achievability`, `thm_rado_achievability_closure`,
  `thm_rado_kk_tight`, `thm_rado_uniform_subset_converse`,
  `thm_rado_uniform_d12_tight`, `thm_rado_n_minus_1_facet`,
  `thm_rado_f2_counterexample`
- **Theorem 6 (`thm:separator-machinery`):**
  `thm_separator_keep_drop_tradeoff`, `thm_separator_graph_degree_tradeoff`,
  `thm_separator_sm_comm`, `thm_separator_smj_key_entropy`,
  `thm_separator_smj_key`, `thm_separator_k2m_converse`,
  `thm_separator_cycle_eq17`, `thm_separator_cycle_eq18`,
  `thm_separator_cycle_eq19`, `thm_separator_cycle_corollaries`
- **Theorem 7 (`thm:c4-exact`):**
  `thm_c4_exact`
- **Theorem 8 (`thm:k2m-asymptotic`):**
  `thm_k2m_asymptotic`
- **Theorem 9 (`thm:c5-k4e`):**
  `thm_c5_51_73`, `thm_ck_all_field`, `thm_c5_k4e_part1`,
  `thm_c5_k4e_part2`, `thm_r2_third_zero_noise`, `thm_diamond_rigidity`,
  `thm_diamond_canonical_char_ne2_leak`, `thm_diamond_f2_a4_rank_obstruction`,
  `thm_c5_k4e_part3`, `thm_c5_k4e`
- **Proposition 1 (`prop:exact-budgeted`):**
  `prop_exact_budgeted`
-/

open Lean InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity in
run_cmd do
  for result in [
      -- Lemma 1 (lem:prelim)
      ``SecAggScheme.lem_prelim_round1_privacy,
      ``SecAggScheme.lem_prelim_individual_det,
      ``SecAggScheme.lem_prelim_universal_bounds,
      ``SecAggScheme.lem_prelim_coalition_chaining,
      -- Theorem 1 (thm:sym-joint)
      ``thm_sym_joint,
      -- Theorem 2 (thm:shearer-converse)
      ``thm_shearer_master_inequality,
      ``thm_shearer_symmetric_converses,
      -- Lemmas 2-5 (lem:cv-iso, lem:r1-rank, lem:koszul, lem:euler-pack)
      ``lem_cv_iso,
      ``lem_r1_rank,
      ``lem_koszul,
      ``lem_euler_pack,
      -- Theorem 3 (thm:koszul-scheme)
      ``thm_koszul_scheme_part1,
      ``thm_koszul_scheme_part2_achievability,
      ``thm_koszul_scheme_part2_blocklength_lower,
      ``thm_koszul_scheme_part2_prefixed_achievability,
      ``thm_koszul_scheme_part2_prefixed_converse,
      -- Theorem 4 (thm:feasibility-corner)
      ``thm_feasibility_sufficiency,
      ``thm_feasibility_iff,
      ``thm_optimal_corner_core_bound,
      ``thm_optimal_corner_small_edges_impossible,
      ``thm_optimal_corner_degree_lower,
      ``thm_optimal_corner_graph_necessity,
      -- Theorem 5 (thm:rado-dichotomy)
      ``thm_rado_achievability,
      ``thm_rado_achievability_closure,
      ``thm_rado_kk_tight,
      ``thm_rado_uniform_subset_converse,
      ``thm_rado_uniform_d12_tight,
      ``thm_rado_n_minus_1_facet,
      ``thm_rado_f2_counterexample,
      -- Theorem 6 (thm:separator-machinery)
      ``thm_separator_keep_drop_tradeoff,
      ``thm_separator_graph_degree_tradeoff,
      ``thm_separator_sm_comm,
      ``thm_separator_smj_key_entropy,
      ``thm_separator_smj_key,
      ``thm_separator_k2m_converse,
      ``thm_separator_cycle_eq17,
      ``thm_separator_cycle_eq18,
      ``thm_separator_cycle_eq19,
      ``thm_separator_cycle_corollaries,
      -- Theorem 7 (thm:c4-exact)
      ``thm_c4_exact,
      -- Theorem 8 (thm:k2m-asymptotic)
      ``thm_k2m_asymptotic,
      -- Theorem 9 (thm:c5-k4e)
      ``thm_c5_51_73,
      ``thm_ck_all_field,
      ``thm_c5_k4e_part1,
      ``thm_c5_k4e_part2,
      ``thm_r2_third_zero_noise,
      ``thm_diamond_rigidity,
      ``thm_diamond_canonical_char_ne2_leak,
      ``thm_diamond_f2_a4_rank_obstruction,
      ``thm_c5_k4e_part3,
      ``thm_c5_k4e,
      -- Proposition 1 (prop:exact-budgeted)
      ``prop_exact_budgeted] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
