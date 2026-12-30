import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CitedInputs
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.TwoUserMpr
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.OptControl
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.AsymptoticsAndNmt
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CeffThreeArc
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.LqfHierarchy
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.MultiUser
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.GammaMeanField
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.BoundaryBumpAndShell

/-!
# Queue-Overflow Exponents and Effective Buffer Capacity of Slotted ALOHA

Guarded entry module for `paper/slotted-aloha-queue-overflow-exponents/main.tex`
(full §1.6 closure of all analytical numbered results: Theorems 1–11, Proposition 1, and Lemma 1,
paired with certified interval/rational arithmetic scripts `code/certify_ranges.py` for the four
numerical load ranges of Theorem 10 and `code/certify_rational.py` for the finite shell LP /
Collatz–Wielandt brackets of Theorem 11(3)):

- **Cited External Inputs & Non-Vacuity (`CitedInputs`):**
  `kobayashiMiyazawa2D_nonvacuous`, `sionMinimaxDuality_nonvacuous`,
  `fosterLyapunovTailBound_proved`, `perronFrobeniusFamily_nonvacuous`
- **Theorem 1 (`thm:2user-mpr`, `TwoUserMpr`):**
  `thm1_y_tau1_le_y_star`, `thm1_regimeD_phi1_le_one`, `thm1_bernoulli_regimeC_iff`,
  `thm1_regimeD_variational`, `thm1_part2_degenerate_mu2_zero`
- **Theorem 2 (`thm:regimeD-exclusion`, `TwoUserMpr`):**
  `thm2_part1_universal_regimeD_exclusion`, `thm2_part1_no_regimeD`,
  `thm2_part2_symmetry_exclusion`, `thm2_part3_regimeB_quadratic`,
  `thm2_part3_regimeD_witness_pos_q12`, `thm2_part3_regimeD_witness_zero_q12`
- **Theorem 3 (`thm:capture-dominance`, `TwoUserMpr`):**
  `thm3_phi12_strictMono_q12`, `thm3_capture_dominance`, `thm3_strict_interior_shrink`
- **Theorem 4 (`thm:global-opt`, `OptControl`):**
  `thm4_case1_strict_dominance`, `thm4_case2_strict_interior`
- **Proposition 1 (`prop:ht-lt`, `AsymptoticsAndNmt`):**
  `prop1_ht_ellipse_and_boundary`, `prop1_collision_ht_value`, `prop1_light_traffic_expansion`
- **Theorem 5 (`thm:nmt-split`, `AsymptoticsAndNmt`):**
  `thm5_automatic_strict_regimeA`, `thm5_small_loads_cond`, `thm5_bernoulli_indep_factorization`
- **Lemma 1 (`lem:arc1-closure`) & Theorem 6 (`thm:ceff-3arc`, `CeffThreeArc`):**
  `thm6_arc2_amgm`, `x1SatClosed_strictAnti`, `joinRootV_props`, `lem1_arc1_closure`,
  `thm6_sum_le_one_reduction`, `thm6_sum_gt_one_direction`, `thm6_strict_nonconvex`,
  `thm6_small_delta_arc2_coeffs`, `thm6_small_delta_sym_slope`
- **Theorem 7 (`thm:lqf-hierarchy`, `LqfHierarchy`):**
  `thm7_lqf_invariant`, `thm7_lqf_invariant_tight`, `thm7_lqf_work_conserving_and_sandwich`,
  `thm7_exact_exponents_and_capacities`, `thm7_high_qos_hierarchy`
- **Theorem 8 (`thm:N-exact`, `MultiUser`):**
  `thm8_part1_geom_capture_mu`, `logconcave_min_at_endpoints`, `thm8_part1_logconcave_collapse`,
  `thm8_part1_lyapunov_contraction`, `thm8_part2_coalition_coupling_step`,
  `thm8_part2_ystar_ge_one`, `thm8_part3_exact_N_cond_iff`
- **Theorem 9 (`thm:gamma-mf`, `GammaMeanField`):**
  `wStarN_quad`, `thm9_part1_C3_pos`, `thm9_part1_pos_rel_one_small`,
  `thm9_part1_pos_rel_one_large`, `thm9_part2_mf_limit_opt`
- **Theorem 10 (`thm:bump1`) & Theorem 11 (`thm:finite-shell-3d`, `BoundaryBumpAndShell`):**
  `collision_outer_unimodality`, `thm10_bump1_c_feasible`,
  `thm11_part1_finite_shell_contraction`, `thm11_part2_unique_pf_root`,
  `thm11_part3_cw_upper_cert`
-/

open Lean InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents in
run_cmd do
  for result in [
      -- CitedInputs non-vacuity & Foster–Lyapunov tail deduction
      ``kobayashiMiyazawa2D_nonvacuous,
      ``sionMinimaxDuality_nonvacuous,
      ``fosterLyapunovTailBound_proved,
      ``perronFrobeniusFamily_nonvacuous,
      -- Theorem 1 (thm:2user-mpr)
      ``thm1_y_tau1_le_y_star,
      ``thm1_regimeD_phi1_le_one,
      ``thm1_bernoulli_regimeC_iff,
      ``thm1_regimeD_variational,
      ``thm1_part2_degenerate_mu2_zero,
      -- Theorem 2 (thm:regimeD-exclusion)
      ``thm2_part1_universal_regimeD_exclusion,
      ``thm2_part1_no_regimeD,
      ``thm2_part2_symmetry_exclusion,
      ``thm2_part3_regimeB_quadratic,
      ``thm2_part3_regimeD_witness_pos_q12,
      ``thm2_part3_regimeD_witness_zero_q12,
      -- Theorem 3 (thm:capture-dominance)
      ``thm3_phi12_strictMono_q12,
      ``thm3_capture_dominance,
      ``thm3_strict_interior_shrink,
      -- Theorem 4 (thm:global-opt)
      ``thm4_case1_strict_dominance,
      ``thm4_case2_strict_interior,
      -- Proposition 1 (prop:ht-lt)
      ``prop1_ht_ellipse_and_boundary,
      ``prop1_collision_ht_value,
      ``prop1_light_traffic_expansion,
      -- Theorem 5 (thm:nmt-split)
      ``thm5_automatic_strict_regimeA,
      ``thm5_small_loads_cond,
      ``thm5_bernoulli_indep_factorization,
      -- Lemma 1 (lem:arc1-closure) & Theorem 6 (thm:ceff-3arc)
      ``thm6_arc2_amgm,
      ``x1SatClosed_strictAnti,
      ``joinRootV_props,
      ``lem1_arc1_closure,
      ``thm6_sum_le_one_reduction,
      ``thm6_sum_gt_one_direction,
      ``thm6_strict_nonconvex,
      ``thm6_small_delta_arc2_coeffs,
      ``thm6_small_delta_sym_slope,
      -- Theorem 7 (thm:lqf-hierarchy)
      ``thm7_lqf_invariant,
      ``thm7_lqf_invariant_tight,
      ``thm7_lqf_work_conserving_and_sandwich,
      ``thm7_exact_exponents_and_capacities,
      ``thm7_high_qos_hierarchy,
      -- Theorem 8 (thm:N-exact)
      ``thm8_part1_geom_capture_mu,
      ``logconcave_min_at_endpoints,
      ``thm8_part1_logconcave_collapse,
      ``thm8_part1_lyapunov_contraction,
      ``thm8_part2_coalition_coupling_step,
      ``thm8_part2_ystar_ge_one,
      ``thm8_part3_exact_N_cond_iff,
      -- Theorem 9 (thm:gamma-mf)
      ``wStarN_quad,
      ``thm9_part1_C3_pos,
      ``thm9_part1_pos_rel_one_small,
      ``thm9_part1_pos_rel_one_large,
      ``thm9_part2_mf_limit_opt,
      -- Theorem 10 (thm:bump1) & Theorem 11 (thm:finite-shell-3d)
      ``collision_outer_unimodality,
      ``thm10_bump1_c_feasible,
      ``thm11_part1_finite_shell_contraction,
      ``thm11_part2_unique_pf_root,
      ``thm11_part3_cw_upper_cert] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
