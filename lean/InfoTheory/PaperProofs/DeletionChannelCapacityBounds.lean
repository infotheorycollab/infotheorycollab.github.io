import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.Basics
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.RunExtrema
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.MarkerBracket
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.RoutingRigidity
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.CoarseZero
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.CoarseZeroDetails
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.MultinomialEntropy
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.FragmentationHelpers
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.Fragmentation
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.DifferentialIMMSE
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.DifferentialCascade
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.FiniteBracketsSubadd
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.FiniteBracketsMarker
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.Curvature
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.SmallSurvivalDetails
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.CurvatureLowerAndHessian
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.CascadeLinearization
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.Cascade

/-!
# Deletion Channel Capacity Bounds — Master PaperProofs Module

Lean 4 formalization of the analytical statements in the manuscript
*Strict Cascade Comparison, Sharpened Fragmentation, Differential Identities, and
Finite-Block Curvature for the Binary Deletion Channel*:

- **Theorem 1** (`thm:multiscale-mask`): `thm_multiscale_mask`
- **Theorem 2** (`thm:strict-cascade`): `thm_strict_cascade`
- **Corollary 1** (`cor:strict-G`): `cor_strict_G`
- **Corollary 2** (`cor:strict-jensen`): `cor_strict_jensen`
- **Theorem 3** (`thm:run-extrema`): `thm_run_extrema_A2`, `thm_run_extrema_A2_asymp`,
  `thm_run_extrema_A3_identity`, `alphaA3_pos`, `expectedA3_altWord`,
  `thm_run_extrema_A3`, `thm_run_extrema_A3_asymp`
- **Theorem 4** (`thm:sharpened-frag`): `thm_sharpened_frag`, `Delta2_Delta3_two_branch`
- **Proposition 1** (`prop:routing-rigidity`): `prop_routing_rigidity`
- **Theorem 5** (`thm:differential`): `thm_differential_immse`, `thm_differential_J_deriv`,
  `thm_differential_cascade_debruijn`, `thm_differential_cascade_integral`
- **Theorem 6** (`thm:finite-brackets`): `thm_finite_brackets_strict_subadd`,
  `finite_block_nonattainment`, `maximizer_lower_bound`, `thm_finite_brackets_marker_sharpened`,
  `thm_finite_brackets_marker_universal`, `thm_finite_brackets_marker_markov`,
  `condEntropy_binom_sum_eq_hypCondEntropy`
- **Theorem 7** (`thm:small-survival`): `thm_small_survival_an`, `small_survival_constants`,
  `thm_small_survival_upper`, `thm_small_survival_lower`, `thm_small_survival_midpoint`,
  `balanceConst_eq_iff_balanced`, `thm_small_survival_an_odd_remainder`,
  `thm_small_survival_midpoint_interior`, `thm_small_survival_regular_hessian`,
  `thm_small_survival_hessian`, `thm_small_survival_concave_near_zero`
- **Proposition 2** (`prop:coarse-zero`): `prop_coarse_zero_jensen`,
  `prop_coarse_zero_minorant`, `prop_coarse_zero_barrier`, `barrierPoint_tendsto_zero`,
  `prop_coarse_zero_bounded_chords`,
  `prop_coarse_zero_greatest_minorant`, `prop_coarse_zero_arbitrary_power_barrier`

Published external literature / textbook theorems cited in the manuscript are packaged as
explicit hypothesis structures in `CitedInputs.lean` (`MitzenmacherDrinea2006`,
`KanoriaMontanari2013`, `DoobMaximalBernoulli`) rather than
custom axioms.
-/

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_multiscale_mask,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_strict_cascade,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.cor_strict_G,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.cor_strict_jensen,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_run_extrema_A2,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_run_extrema_A2_asymp,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_run_extrema_A3,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_run_extrema_A3_identity,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.alphaA3_pos,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.expectedA3_altWord,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_run_extrema_A3_asymp,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_sharpened_frag,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.Delta2_Delta3_two_branch,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.prop_routing_rigidity,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_differential_immse,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_differential_J_deriv,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.existsUnique_maximizer_J,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_differential_cascade_debruijn,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_differential_cascade_integral,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_finite_brackets_strict_subadd,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.finite_block_nonattainment,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.maximizer_lower_bound,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_finite_brackets_marker_sharpened,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_finite_brackets_marker_universal,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_finite_brackets_marker_markov,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.condEntropy_binom_sum_eq_hypCondEntropy,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_small_survival_an,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.balanceConst_eq_iff_balanced,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_small_survival_an_odd_remainder,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.small_survival_constants,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_small_survival_upper,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_small_survival_lower,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_small_survival_midpoint,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_small_survival_midpoint_interior,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_small_survival_regular_hessian,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_small_survival_hessian,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.thm_small_survival_concave_near_zero,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.prop_coarse_zero_jensen,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.prop_coarse_zero_minorant,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.prop_coarse_zero_barrier,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.barrierPoint_tendsto_zero,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.prop_coarse_zero_bounded_chords,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.prop_coarse_zero_greatest_minorant,
    `InfoTheory.PaperProofs.DeletionChannelCapacityBounds.prop_coarse_zero_arbitrary_power_barrier
  ]
  for nm in targets do
    let axioms ← Lean.collectAxioms nm
    for ax in axioms do
      if ax ∉ allowed then
        throwError "Declaration {nm} uses non-standard axiom: {ax}"
