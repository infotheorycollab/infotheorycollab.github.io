import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.BinaryOverlap
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.LinearSketch
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.ShiftJensen
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.RectangleCorruption
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.ProtocolModel
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.CitedInputs
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.CollisionPrediction
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.SilentOutput
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.DirectSum
import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.RankBarrier

/-!
# Formal Results on Three-Player NOF Disjointness Collision Barriers

Entry point re-exporting all machine-checked Lean 4 theorems matching the numbered results of
`paper/nof-disjointness-collision-barriers/main.tex`:
- **Lemma 1** (`rectangle_corruption_sharp`): Sharpened `3√2 √(|D|/n)` rectangle corruption
- **Theorem 1** (`weighted_collision_prediction_finite`, `weighted_collision_prediction_asymptotic`,
  `weighted_collision_prediction_linear_lb`): Weighted collision-vs.-prediction lower bounds
- **Theorem 2** (`silent_output_asymptotic_chisq`, `silent_output_linear_lb`):
  Silent-output-player `χ²`-divergence lower bounds
- **Corollary 1** (`binary_linear_overlap_ratio`, `simBinaryLinear_exact_ratio`,
  `simBinaryLinear_linear_lb`, `simBinaryLinear_disjoint_spaces_lb`,
  `simBinaryLinear_dim_le_one_lb`): Simultaneous binary linear subspace overlap identity and bounds
- **Proposition 1** (`repeated_projection_barrier`, `amplification_barrier_dpi`,
  `amplification_barrier_disjoint_blocks`, `amplification_barrier_linear_direct_sum`,
  `simBinaryLinear_direct_sum`, `amplification_barrier_exp_growth`): Majority-amplification barrier via `χ²` data processing
- **Lemma 2** (`SherstovStorozhenkoRankLB` in `CitedInputs.lean`, with `solvesRankPromise_nonvacuous`):
  Sherstov–Storozhenko (FOCS 2024 / arXiv:2410.20094, Thm. 3.15) passed as an explicit hypothesis
- **Theorem 3** (`char2RankSketch_reduction`, `f2_multicopy_rank_barrier`,
  `f2_two_finite_rank_cases`, `f2_four_copy_explicit_error`, `f2d_single_copy_density_jump`,
  `f2d_single_copy_rank_barrier`): Linear-sketch barriers with independent finite estimator
  coins and binary basis coordinates (conditional on Lemma 2)
- **Lemma 3** (`tight_product_shift`, `tight_product_shift_corner`): Tight `3/4` product-shift
- **Lemma 4** (`two_step_jensen`, `two_step_jensen_fintype`): Two-step Jensen inequality
- **Lemma 5** (`characteristic_two_rank_sketch_distribution`): Characteristic-two rank sketch law
-/

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers
  let required : List Name := [
    ns ++ `rectangle_corruption_sharp,
    ns ++ `weighted_collision_prediction_finite,
    ns ++ `weighted_collision_prediction_asymptotic,
    ns ++ `weighted_collision_prediction_linear_lb,
    ns ++ `silent_output_asymptotic_chisq,
    ns ++ `silent_output_linear_lb,
    ns ++ `binary_linear_overlap_ratio,
    ns ++ `simBinaryLinear_exact_ratio,
    ns ++ `simBinaryLinear_linear_lb,
    ns ++ `simBinaryLinear_disjoint_spaces_lb,
    ns ++ `simBinaryLinear_dim_le_one_lb,
    ns ++ `repeated_projection_barrier,
    ns ++ `amplification_barrier_dpi,
    ns ++ `amplification_barrier_disjoint_blocks,
    ns ++ `amplification_barrier_linear_direct_sum,
    ns ++ `simBinaryLinear_direct_sum,
    ns ++ `amplification_barrier_exp_growth,
    ns ++ `solvesRankPromise_nonvacuous,
    ns ++ `char2RankSketch_reduction,
    ns ++ `f2_multicopy_rank_barrier,
    ns ++ `f2_two_finite_rank_cases,
    ns ++ `f2_four_copy_explicit_error,
    ns ++ `galoisFieldBinaryEncoding_coordinates,
    ns ++ `f2d_single_copy_density_jump,
    ns ++ `f2d_single_copy_rank_barrier,
    ns ++ `tight_product_shift,
    ns ++ `tight_product_shift_corner,
    ns ++ `two_step_jensen,
    ns ++ `characteristic_two_rank_sketch_distribution
  ]
  let env ← getEnv
  for req in required do
    unless env.contains req do
      throwError "Required theorem {req} is missing from the environment"
  let mut count := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      count := count + 1
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on nonstandard axiom {dep}"
  unless count > 0 do
    throwError "The NOF disjointness axiom guard found no public theorems"
