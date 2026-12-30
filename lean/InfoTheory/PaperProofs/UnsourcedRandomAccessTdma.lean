import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.AnyLength
import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.CitedInputs
import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Explicit
import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Quaternary

/-! # Many-user Gaussian access with finite payloads: critical density and linear penalty

Main declarations: `existsUnique_energy` (single-user energy), `threshold` (exact critical density for
every number of messages), `threshold_binary`, `threshold_simplex`, `linear_penalty` (one-bit payloads:
the penalty above the critical density is linear), `penalty_upper`, `excess_users`, `threshold_small` (exact critical
densities for up to four messages without cited input) and `penalty_explicit`. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma

run_cmd do
  for result in #[``existsUnique_energy, ``PcStar_strictMono, ``exists_optimal, ``optimal_injective, ``Pc_isometry,
      ``success_eq_Pc_sub, ``dual_bound, ``common_label, ``finite_shifts, ``condVar_stat_le, ``soft_user,
      ``relation_bound, ``few_good_users, ``achievable_mixture, ``threshold, ``one_le_R1, ``R1_le,
      ``threshold_per_bit, ``PcStar_two, ``Pc_two, ``simplexUniqueness_two, ``R1_eq, ``R1_two, ``threshold_binary,
      ``threshold_simplex, ``separation, ``weight_bound, ``condVar_le_regret, ``EigenData.pow_bound,
      ``variance_lower, ``excess_users, ``penalty_lower, ``penalty_upper, ``linear_penalty,
      ``lift_gt, ``full_energy, ``two_le_R1, ``R1_three, ``planar_le, ``Pc_sq4, ``lifted_lower, ``lift_beats, ``R1_four,
      ``threshold_small, ``threshold_half, ``excess_users_explicit, ``excessC_ge, ``penalty_lower_explicit,
      ``penalty_explicit, ``success_le_PcStar_any] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
