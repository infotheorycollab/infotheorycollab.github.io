import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Projective
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.UniqueAxis
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.TraceExp
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Exchange
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Tightness
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Equatorial
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Bracket
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.SpinRates
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Chernoff
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Transfer
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Dichotomy
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.BinaryBlock
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.CollectiveGap
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Slope
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Alternating
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Dual
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Sector
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Qubit
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Many
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Domination
import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Binary
import Lean

/-! Finite-dimensional quantum state exclusion.

The exposed modules prove risk bounds for actual finite POVMs and tensor powers.
`rate` uses the real logarithm only on eventually positive errors. Infinite
commuting exponents have a separate bound at every real target rate. The measured
rates are lower sets, so a zero common-support sum needs no convention for
logarithms of zero.

The qubit Schur representation (Keyl and Werner, 2001) and the two fixed-order
Rényi facts (Mosonyi and Hiai, 2023) are explicit hypotheses of their respective
applications. The general bound for faithful collective measurements also has
a direct proof independent of the Schur representation. Numerical applications
take explicit scalar inequalities, separately checked by interval arithmetic. -/

open InfoTheory.PaperProofs.QuantumStateExclusionExponents

run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Lean.Name := #[
    ``midpoint_excess, ``oscillator_bound, ``transfer_truncation, ``coupling_sq, ``coupling_limit,
    ``trine_barrier, ``lower_plateau, ``upper_plateau, ``endpoint_score, ``overlap_formula,
    ``faithful_dichotomy, ``radius_tightness, ``polar_radius, ``equator_exact, ``anchored_optimum,
    ``asymmetric_root, ``equalizing_root, ``equalized_convergence, ``SpinReadout.achievable,
    ``SpinReadout.coefficient, ``trine_reduction, ``spin_parity, ``direct_sum_minimum, ``spin_minimum,
    ``pure_polar_chernoff, ``polar_mixed_chernoff, ``polar_strict, ``faithful_unbounded, ``interior_unique,
    ``interior_separation, ``south_states, ``south_trace_profile, ``south_log, ``characteristic_roots,
    ``trine_exponential, ``phase_positive, ``top_supremum, ``mode_transform, ``odd_half,
    ``measured_inf, ``measured_strict, ``measured_limit, ``separable_converse, ``product_moment,
    ``collective_bound, ``equator_all, ``single_copy, ``two_copy_gain, ``eventual_advantage,
    ``binary_regularization, ``petz_pure, ``pivot_achievable, ``collective_gap, ``regularized_bound,
    ``measurement_gap_all, ``triple_noncommute, ``relative_ceiling, ``triple_sep, ``equator_dicke, ``projective_rate, ``dicke_eq,
    ``modular_achievability, ``modular_exact, ``barycentric_bound, ``modular_reflection, ``reflect_ground,
    ``ground_achieve, ``filter_achieve, ``weak_stein, ``phase_minimum, ``slope_jump, ``polar_phase, ``polar_harmonic, ``planar_duality,
    ``commuting_rate, ``commuting_infinite, ``commuting_basis, ``block_criterion, ``calibration,
    ``fixed_point, ``unbounded_iff, ``F_dual, ``gamma_dual, ``simple_formula, ``equal_divergence,
    ``flip_exact, ``pure_chernoff, ``mixed_chernoff, ``binary_gap, ``domination_converse,
    ``congruence_formula, ``congruence_exact, ``classicalHM_rate, ``saddle, ``laplace_lower,
    ``qubit_unique, ``qubit_classification, ``sector_bound, ``spin_lower, ``dual_supermul, ``dual_exponent, ``dual_one_support,
    ``reflection_lattice, ``lattice_strict, ``second_order, ``reflection_walk,
    ``reflection_formula, ``reflection_geometric, ``reciprocal_choice,
    ``reflection_sandwich, ``reflection_convergence, ``balance_props, ``balance_commute,
    ``congruence_optimal, ``congruence_harmonic, ``contraction_classification, ``commutant_equivalence,
    ``harmonic_pair, ``kubo_ando, ``state_contraction,
    ``quadratic_converse, ``Spectral.tensor_resolvent, ``type_bound, ``spectral,
    ``harmonic_mul, ``harmonic_lower_bound, ``harmonic_exponent, ``optimal_attained,
    ``harmonic_cost, ``resolvent_converse, ``quadratic_bound,
    ``optimal_symmetric_rank_one, ``trace_ket, ``universal_partition, ``weighted_pair, ``trim_risk, ``trim_feasible, ``risk_min
  ]
  for result in targets do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
