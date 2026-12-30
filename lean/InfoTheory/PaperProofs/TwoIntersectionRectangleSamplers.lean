import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.PublicCoin
import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.SignedEncoding
import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.UpperLayer
import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.LowerLayer
import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.RankCleanup
import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.NisanWigderson
import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.ContinuousThreshold
import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.InnerProductSeparation

/-! Formal results for the two-intersection rectangle sampler manuscript:
- Proposition 1 (`rectangle_sbp_equivalence`, `rectangleCost_pullback`)
- Proposition 2 (`signed_rectangle_total_encoding`)
- Theorem 1 (`coordinateSampler_acceptance`, `upper_layer_explicit`, `redBlueLaw_acceptance`,
  `lower_layer_explicit`, `udisj_rectangleCost_lower`, `lower_layer_lower_bound`,
  `upper_layer_block_embedding`, `upper_layer_lower_bound`, `universal_dominance`,
  `sparse_endpoint_separation`)
- Lemma 1 (`minority_density_rank_cleanup`)
- Lemma 2 (`continuousSampler_acceptance`, `hereditary_rectangles_continuous`)
- Theorem 2 (`continuous_threshold_detCommCost`)
- Corollary 1 (`nonnegative_rank_detCommCost`)
- Theorem 3 (`total_intersection_rank`, `rectangleCost_le_detCommCost_add_one`,
  `total_vs_promise_conditional_separation`, `hls_promise_linear_barrier`,
  `hadamard_mul_transpose`, `ipBool_rank`, `ipBool_entry_counts`,
  `weighted_lindsey_bound`, `padded_ip_total_representation`, `padded_ip_sharp_bounds`)
- Proposition 3 (`rank_split_of_monochromatic`, `nisan_wigderson_hereditary_reduction`)
-/

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      count := count + 1
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on nonstandard axiom {dep}"
  unless count > 0 do
    throwError "The two-intersection axiom guard found no public theorems"
