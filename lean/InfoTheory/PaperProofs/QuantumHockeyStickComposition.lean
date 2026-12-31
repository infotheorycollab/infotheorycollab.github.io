module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Asymptotic
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.ClassicalLaw
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.QubitStrict
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Atoms
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.SlopeHigh
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.SlopeGain
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Spectrum
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.PptAmplification

/-! Theorems 1 and 2. Qutrit separation, heterogeneous padding and amplification. Propositions 1 and 2. Theorems 3 and 4. Theorem 5 including the uniform slope sandwich, crossover and arbitrary-dimensional extremum. Theorem 6 including the singular shift identity, and explicit published inputs ALT and ProductLimit for the overlap and exponent comparisons. -/
open InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Lean in
run_cmd do
  for n in #[``unrestricted, ``ppt, ``threshold, ``benchmark, ``two_copy_separation,
      ``joint_value, ``secular_optimum, ``parameters, ``positive_root,
      ``canonical_family, ``Family.states, ``Family.rank_R, ``Family.rank_S,
      ``Family.forward_exact, ``Family.reverse_exact, ``Family.above, ``Family.below,
      ``Family.reverse_all, ``Family.factor, ``Family.threshold, ``qutrit_separation,
      ``Family.witness_gap, ``Family.schmidt_two, ``Family.negative_eigenvalue,
      ``benchmark_family, ``benchmark_score, ``Family.five_local, ``Family.five_exact,
      ``Family.five_tail, ``Family.five_padded, ``five_parameter_choice, ``neighborhood,
      ``Family.four_gains, ``direct_interval, ``lifted_interval, ``relative_gain,
      ``rigidity, ``Rigid.prepared, ``Prepared.channel_image, ``block_identity, ``cptp,
      ``Prepared.all_copies, ``strict_interior, ``tilde_mono, ``tilde_priv, ``tilde_response,
      ``reconstruct, ``upper_exists, ``classical_upper, ``dimension_independent,
      ``Family.reverse_series, ``ppt_minimax, ``ppt_inverse, ``Family.ppt_factor,
      ``Family.ppt_shared, ``Family.ppt_qutrit, ``Family.ppt_five, ``Family.ppt_four,
      ``Family.sep_witness, ``Family.sep_optimal, ``six_sqrt, ``Frame.spectrum, ``ppt_benchmark,
      ``Family.witness_boundary, ``Family.explicit_boundary, ``Family.optimal_boundary,
      ``Qubit.qubit_composition, ``Qubit.qubit_strict, ``Helstrom.atom_product, ``Slope.moment_bound,
      ``Slope.root_limit, ``Slope.fixedSeries_score, ``Slope.lower_slope, ``Slope.separation,
      ``Slope.classical_limit, ``Slope.classical_top, ``Slope.cross_limit, ``Slope.high_limit,
      ``Helstrom.supermultiplicative, ``Helstrom.k_upper, ``Slope.uniform_attained,
      ``Slope.uniform_bounded, ``Slope.uniform_classical, ``Slope.canonical_classical,
      ``Slope.endpoint_classical, ``Slope.endpoint_upper, ``Slope.commuting_exact,
      ``Slope.binomial_zero, ``Slope.high_k, ``Slope.four_separation, ``Slope.gap_exists,
      ``Slope.power_above, ``Slope.sqrt_cross, ``Slope.power_below, ``Slope.fixed_remainder,
      ``Slope.rank_limit, ``Slope.rank_attained, ``Slope.rank_bound, ``Slope.root_lub,
      ``Slope.uniform_factor, ``Slope.forward_limit, ``Testing.shift_identity,
      ``Testing.error, ``Testing.ht_floor, ``Testing.ht_ceiling, ``Testing.commuting_overlap,
      ``Testing.sharp_privacy, ``Testing.sharp_petz, ``Testing.renyi, ``Testing.sharp_fidelity,
      ``Testing.fidelity_witness, ``Testing.complement, ``Testing.fixed_pair, ``Testing.zero_rate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
