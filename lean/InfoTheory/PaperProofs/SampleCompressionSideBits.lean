import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.CubeCounting
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.RunPairingCodec
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.CitedInputs
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.ChernoffElimination
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.VolumeFrontier
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.KLProjection
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.KLBoosting
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.RepresentativeObstruction

/-! Complete Lean 4 formalization for the sample compression and side information manuscript:
- Lemma 1 (`nonalternating_hall_tables`, `hallLoad_eq`)
- Proposition 1 (`run_pairing_codec`, `run_pairing_codec_of_hallLoad`)
- Theorem 1 (`zero_side_bits_conversion`, `zero_side_bits_conversion_part_a`,
  `zero_side_bits_conversion_explicit`, `zero_side_bits_conversion_frontier`)
- Corollary 1 (`linear_compression_equivalence`, `cai_et_al_zero_side_bits_transfer`)
- Proposition 2 (`hall_table_finite_volume`, `hall_table_entropy_frontier`,
  `cube_pure_side_bits`, `cube_zero_side_bits_count`, `cube_zero_side_bits_lower_bound`)
- Lemma 2 (`exists_unique_kl_minimizer`, `kl_minimizer_pythagorean`, `kl_projection_step`)
- Theorem 2 (`unordered_kl_projection_compression`)
- Proposition 3 (`kl_pool_converse`, `linear_compression_iff_kl_pools`)
- Theorem 3 (`first_representative_termination_obstruction`)
-/

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `InfoTheory.PaperProofs.SampleCompressionSideBits
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      count := count + 1
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on nonstandard axiom {dep}"
  unless count > 0 do
    throwError "The sample compression axiom guard found no public theorems"
