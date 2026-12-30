import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Entropy
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Laws
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Hubs
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Envelope
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Testing
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.Transition
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.TreewidthThreshold
import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.TreewidthSqrt
import Lean

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

run_cmd do
  for result in #[``equation_strictConcave, ``equation_endpoint_signs, ``criticalDensity,
      ``criticalEquation_eq_deriv, ``criticalDensity_identities, ``criticalConstants_positive,
      ``criticalEntropyInequalities, ``null_walsh_mean, ``planted_walsh_mean, ``conditional_walsh_mean,
      ``null_walsh_orthogonal, ``block_chi_square_mass,
      ``hub_count_ge_width, ``hubContinuous_minimum, ``hubParameter_lower, ``universalEntropyEnvelope,
      ``chebyshev_midpoint, ``midpoint_tests_of_ratio_tendsto, ``transition_from_fixed_offsets,
      ``block_mass_bounds, ``choose_sq_div_le, ``choose_sq_div_ge, ``planted_mean_avg,
      ``subspaceRatio_le_chiSubspace, ``chiSubspace_le_mass, ``momentRatio_le_subspaceRatio,
      ``basteNoySau_instance, ``card_support_tw_le, ``tw_count, ``twMass_le_count,
      ``tw_lower_finite, ``tw_lower_tendsto, ``tw_lower,
      ``hasTreewidth_of_cover, ``hubBlock_tw, ``hubStat_mem, ``card_hubSlice, ``card_hubBlock,
      ``card_hubBlock_inside, ``hubTemplate_card_ge, ``collision_count, ``hub_m_tri, ``hub_m_le,
      ``hub_null_moments, ``hub_planted_mean, ``hub_planted_variance, ``hub_moment_bounds,
      ``hub_ratio_finite, ``tw_upper, ``tw_sqrt_scale] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
