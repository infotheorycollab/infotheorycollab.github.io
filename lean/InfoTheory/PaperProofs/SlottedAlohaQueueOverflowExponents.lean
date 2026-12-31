import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Accessible
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.NmtAndHt
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.HtLimit
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Join
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.DegenerateRates
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Brackets
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.ArcTests
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Drift
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.FinitePhase
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.DegenerateRight
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Critical
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.FullInterior
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.MeanField
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Longest
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Frame
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Flux
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Threshold
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.PriorityLaw
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.SingleQueue
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.LevelCrossing
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.PriorityFace
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Priority
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Endpoint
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
(partial coverage of the analytical results, see REVIEW.md for the open bridges,
paired with certified interval/rational arithmetic scripts `code/certify_ranges.py` for the four
numerical load ranges of Theorem 10 and `code/certify_rational.py` for the finite shell LP /
Collatz–Wielandt brackets of Theorem 11(3)):

- **Model and external inputs (`CitedInputs`):**
  `StationaryQueues.hasSum_tail1`, `face1_crossing_location`,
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
  `thm9_unique_balance`, `wStarN_quad`, `thm9_part1_C3_pos`, `thm9_part1_pos_rel_one_small`,
  `thm9_part1_pos_rel_one_large`, `thm9_part2_mf_limit_opt`
- **Theorem 10 (`thm:bump1`) & Theorem 11 (`thm:finite-shell-3d`, `BoundaryBumpAndShell`):**
  `collision_outer_unimodality`, `thm10_bump1_c_feasible`,
  `thm11_part1_finite_shell_contraction`, `thm11_part2_unique_pf_root`,
  `thm11_part3_cw_upper_cert`
-/

open Lean InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents in
run_cmd do
  for result in [
      -- Stationary queue model and the endpoint obstruction for Regime B
      ``bernoulliArrival_steep,
      ``Endpoint.max_interior,
      ``Endpoint.max_face1,
      ``Endpoint.max_face2,
      ``Endpoint.no_open_crossing,
      ``Endpoint.regimeB_endpoint,
      ``Edge.priority_interior_projection,
      ``Edge.priority_face_projection,
      ``Edge.priority_no_max,
      ``ArrivalLaw.service_root,
      ``ArrivalLaw.service_root_one,
      ``ArrivalLaw.sandwich_rate,
      ``StationaryQueues.degenerate_left_nontrivial,
      ``ArrivalLaw.Flow.rate,
      ``ArrivalLaw.stationary_rate,
      ``StationaryQueues.left_rate,
      ``StationaryQueues.independence,
      ``StationaryQueues.priority_case,
      ``Edge.priority_unique_crossing,
      ``Edge.priority_parameters,
      ``Edge.no_sat_root,
      ``Edge.y_projection,
      ``Edge.no_largest_y,
      ``Edge.priority_face2,
      ``Edge.priority_tail_one,
      ``Edge.priority_tail_two,
      ``Edge.priority_rate_two,
      ``Edge.equality_parameters,
      ``Edge.excludes_A_all,
      ``Edge.regime_B_all,
      ``Edge.F_poly,
      ``Edge.threshold_ratio,
      ``StationaryQueues.tail1_zero,
      ``StationaryQueues.hasSum_tail1,
      ``face1_crossing_location,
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
      ``prop1_ht_limit,
      -- Theorem 5 (thm:nmt-split)
      ``thm5_automatic_strict_regimeA,
      ``thm5_strict_suboptimal_left_nbhd,
      ``thm5_small_loads_cond,
      ``thm5_bernoulli_indep_factorization,
      ``thm5_bernoulli_indep_threshold,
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
      ``Drift.Operator.total, ``Drift.Operator.integral, ``Drift.Operator.invariant,
      ``Arc.shrink, ``Arc.companion, ``Arc.separate, ``Arc.Rows.no_test,
      ``Arc.Rows.good, ``Arc.Rows.exact_at, ``Arc.Rows.criterion,
      ``Arc.Slot.Inputs.existence, ``Arc.Slot.Inputs.criterion,
      ``Arc.Slot.stationary_three_arc, ``Arc.Slot.three_arc_max,
      ``Arc.strict_load, ``Arc.Slot.full_support, ``Arc.Slot.full_region,
      ``Arc.Slot.nonconvex, ``Arc.Small.low, ``Arc.Small.arc2_small,
      ``Arc.stationary_closure, ``Arc.interval, ``Arc.arc1_opt, ``Arc.arc2_opt,
      ``Arc.decreasing, ``Arc.ends, ``Arc.threshold,
      -- Theorem 7 (thm:lqf-hierarchy)
      ``Arc.Small.high,
      ``thm7_lqf_invariant,
      ``Longest.existence,
      ``Longest.Stationary.rate,
      ``Longest.capacity,
      ``Frame.existence, ``Frame.Law.rate, ``Frame.Law.feasible, ``Frame.Law.capacity,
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
      ``Drift.Coalition.outside,
      ``Drift.Capture.faces,
      ``Drift.Capture.full_coupled,
      ``Drift.Capture.geometric,
      -- Theorem 9 (thm:gamma-mf)
      ``thm9_unique_balance,
      ``Critical.quantitative,
      ``Critical.expansion, ``Balance.rounded_rates,
      ``Arc.coordinate, ``Arc.minimize, ``Arc.reduction, ``Arc.closure,
      ``Arc.three_arc, ``Arc.quantitative, ``Arc.qos_control, ``Arc.hierarchy,
      ``Drift.Stationary.integrable, ``Drift.Stationary.rate,
      ``Drift.symmetric_bound, ``Drift.Stationary.reverse_bound,
      ``Drift.PhaseTest.upper, ``Taper.separate,
      ``StationaryQueues.second_upper, ``StationaryQueues.second_lower,
      ``StationaryQueues.degenerate_rates, ``StationaryQueues.corrected_rates,
      ``StationaryQueues.corrected_rates_swap, ``StationaryQueues.right_rate,
      ``Taper.Stable.split, ``Taper.Stable.cross_unique, ``Taper.radial,
      ``Probe.heavy_traffic_iff, ``Probe.geometry, ``Probe.classification,
      ``Probe.signs, ``Probe.average_reduction,
      ``Critical.remainder,
      ``wStarN_quad,
      ``thm9_part1_C3_pos,
      ``thm9_part1_pos_rel_one_small,
      ``thm9_part1_pos_rel_one_large,
      ``thm9_part2_mf_limit_opt,
      ``MeanField.thm9_part2_limit,
      -- Theorem 10 (thm:bump1) & Theorem 11 (thm:finite-shell-3d)
      ``collision_outer_unimodality,
      ``thm10_bump1_c_feasible,
      ``Drift.Capture.bump,
      ``Drift.Capture.shell,
      ``Box.Killed.unique,
      ``Box.Killed.upper,
      ``Drift.Capture.perron_upper,
      ``thm11_part1_finite_shell_contraction,
      ``thm11_part2_unique_pf_root,
      ``thm11_part3_cw_upper_cert] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
