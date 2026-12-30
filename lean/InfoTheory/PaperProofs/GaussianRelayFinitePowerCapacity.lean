import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.DirectConverse
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.BlockFano
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.CausalOutputPair
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.CharacteristicOde
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ConditionalInformationChain
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ContinuousInformation
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.EnergyCorollary
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ExactCapacityCore
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ExteriorCapacityGap
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.GaussianCutInformation
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.GaussianInputExtremal
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.RelayMixedHistory
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.SampledNoise
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.TimeSharingEntropy
import Lean.Util.CollectAxioms

/-! Formal proofs for the finite-power Gaussian relay manuscript. -/

open Lean Elab Command InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity in
run_cmd do
  for decl in [``direct_nletter_information_bound, ``direct_information_and_finite,
    ``forwarded_noise_inequality, ``vector_forwarded_noise_inequality, ``transport_independent,
    ``emulation_cost_bound, ``transport_fiber_bound, ``conditional_transport_bound,
    ``direct_block_bound, ``operational_weighted_converse_direct, ``exact_df_capacity_direct,
    ``unit_power_capacity_example_of_operational_converse, ``gaussian_surplus_bound, ``gaussian_surplus_nonpos_of_admissible,
    ``egn_le_weighted_cut, ``egn_eq_df_iff, ``relay_capacity_le_egn,
    ``exact_df_capacity_via_egn, ``unit_power_capacity_example_via_egn, ``gaussian_input_objective_nonpos,
    ``forwarded_noise_weighted_of_extremal, ``weighted_bound_of_nletter_and_extremal,
    ``sampled_time_indep_block, ``RelayCode.relay_input_eq_of_auxiliary, ``RelayCode.sampled_power_bounds,
    ``RelayCode.sampled_relay_noise, ``RelayCode.sampled_destination_noise, ``RelayCode.outputs_eq_causal,
    ``RelayCode.outputsLaw_entropy, ``RelayCode.outputsLaw_kl_finite_of_power,
    ``RelayCode.outputsLaw_coordinate_squares_integrable, ``RelayCode.outputs_marginal_integrable,
    ``RelayCode.joint_outputsLaw_kl_finite, ``RelayCode.outputs_marginal_kl_finite,
    ``RelayCode.relay_mixed_history_entropy, ``RelayCode.gaussian_relay_fano,
    ``conditionalMutualInformation_add_referenceKL, ``conditionalMutualInformation_eq_reference_entropy_difference,
    ``conditionalReferenceKL_eq_mean_of_kernel, ``conditional_reference_entropy_time_average,
    ``mixed_block_kl_finite, ``mixed_block_entropy_chain, ``block_coordinate_referenceKL_finite,
    ``mutualInformation_le_gaussian_second_moment, ``gaussian_law_of_characteristic_odes,
    ``mixed_history_entropy_telescope, ``lagrangian_from_entropy_decomposition,
    ``low_power_df_energy_regime, ``low_power_df_optimal_energy, ``low_power_df_energy_approx,
    ``low_power_df_energy_tendsto,
    ``exterior_capacity_gap_transition, ``exterior_capacity_gap_high, ``exterior_capacity_gap_uniform,
    ``exterior_capacity_gap_quadratic, ``large_relay_envelope_asymptotic,
    ``relay_capacity_le_of_block_converse] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{decl} depends on unexpected axioms {extra}"
