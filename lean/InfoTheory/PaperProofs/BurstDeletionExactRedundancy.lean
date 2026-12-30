import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.Defs
import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.BallSize
import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.TernaryColoring
import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.FourRowExact
import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.TwoLengthSeparation
import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.LinialMarkers
import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.MarkerRecovery
import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.UniformSyndrome

/-!
# Exact Redundancy, Exact-vs.-Variable Separation, and Uniform Bounds for Growing-Length Burst-Deletion Codes

Entry module re-exporting and axiom-guarding all 13 numbered results:
- Lemma 1: `card_burstDelBall`
- Proposition 1: `exactBurst_prefix_bound`, `exactBurst_redundancy_prefix_lower`,
  `exactBurst_short_regime`, `exactBurst_short_regime_redundancy`,
  `exactBurst_fractional_cover`, `exactBurst_redundancy_lower`,
  `exactBurst_redundancy_lower_ge_4b`
- Lemma 2: `suffix_transposition_action`
- Theorem 1: `ternary_interval_transposition_separating`
- Theorem 2: `fourRow_code_correct`, `fourRow_size_bound_m1`, `fourRow_size_bound`,
  `fourRow_redundancy_bracket`
- Lemma 3: `runCount_le_sum_burstBalls_b`, `runCount_le_sum_burstBalls_bm1`
- Theorem 3: `twoLength_fractional_cover`, `twoLength_binary_bound`,
  `twoLength_binary_redundancy`
- Corollary 1: `exact_vs_variable_separation_below`,
  `exact_vs_variable_separation_above_strict`, `exact_vs_variable_separation_above`
- Lemma 4: `linial_color_reduction`
- Lemma 5: `marker_spacing`, `marker_deletion_invariance_left`,
  `marker_deletion_invariance_right`, `marker_coverage`, `marker_mismatch_proximity`
- Lemma 6: `marker_recovery`
- Theorem 4: `uniform_syndrome_size`, `uniform_syndrome_deletion_correct`,
  `uniform_syndrome_insertion_correct`
- Corollary 2: `uniform_asymptotics_part1`, `uniform_asymptotics_part2`,
  `uniform_asymptotics_part3`
-/

open Lean InfoTheory.PaperProofs.BurstDeletionExactRedundancy in
run_cmd do
  for result in [
      ``card_burstDelBall,
      ``exactBurst_prefix_bound,
      ``exactBurst_redundancy_prefix_lower,
      ``exactBurst_short_regime,
      ``exactBurst_short_regime_redundancy,
      ``exactBurst_fractional_cover,
      ``exactBurst_redundancy_lower,
      ``exactBurst_redundancy_lower_ge_4b,
      ``suffix_transposition_action,
      ``ternary_interval_transposition_separating,
      ``fourRow_code_correct,
      ``fourRow_size_bound_m1,
      ``fourRow_size_bound,
      ``fourRow_redundancy_bracket,
      ``runCount_le_sum_burstBalls_b,
      ``runCount_le_sum_burstBalls_bm1,
      ``twoLength_fractional_cover,
      ``twoLength_binary_bound,
      ``twoLength_binary_redundancy,
      ``exact_vs_variable_separation_below,
      ``exact_vs_variable_separation_above_strict,
      ``exact_vs_variable_separation_above,
      ``linial_color_reduction,
      ``marker_spacing,
      ``marker_deletion_invariance_left,
      ``marker_deletion_invariance_right,
      ``marker_coverage,
      ``marker_mismatch_proximity,
      ``marker_recovery,
      ``uniform_syndrome_size,
      ``uniform_syndrome_deletion_correct,
      ``uniform_syndrome_insertion_correct,
      ``uniform_asymptotics_part1,
      ``uniform_asymptotics_part2,
      ``uniform_asymptotics_part3] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
