import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.UnlayeredConverses
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.BoundedSkip
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.LayeredConverses
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.MajConstants
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.ClassicalComplements
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.ChainBarrier
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.MajBarrier
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.SharingThreshold
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.SlopeL2
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.SlopeEquivalence
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.MartingaleSdpi
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.PeelEngine
import Lean

/-!
# Formalized Results for `paper/von-neumann-noisy-circuit-threshold/main.tex`

Entry module. Every numbered result of the manuscript is proved for the noisy Boolean circuit model `BoolCircuit`
(gates with independent `Bern(δ)` output flips, arbitrary fan-out, noiseless primary inputs), with no hypothesis
beyond those printed. The `run_cmd` at the end checks that each listed theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.

| Printed result | Module |
|---|---|
| Lemma 1, Theorem 1 | `Sdpi` |
| Lemma 2, Lemma 3 (convex hull), Proposition 3 | `ClassicalComplements` |
| Lemma 3 (garbling step) | `SubpolySharing` |
| Proposition 1 | `Defs` |
| Theorem 2 | `MartingaleSdpi` |
| Theorem 3 | `PeelEngine` |
| Theorem 4, Theorem 5(1), (3) | `UnlayeredConverses`, `UnlayeredComplements`; certificates `CertsK2`, `CertsK3` |
| Theorem 5(2) | `BoundedSkip`, `ProfileTable` |
| Theorem 6 | `LayeredConverses`; certificates `CertsLayered`, `SliceCerts` |
| Theorem 7 | `LayeredConverses`, `MajConstants`; certificates `CertsLayered` |
| Theorem 8 | `SharingThreshold` |
| Theorem 9 | `TreeMixture`, `MajBarrier` (part 2), `Barriers`, `ChainBarrier` |
| Theorem 10 | `SlopeEquivalence` |
| Proposition 2 | `SlopeL2` |

All finite certificates are exact rational data checked by the kernel (`decide +kernel` over `ℚ` and `ℤ`).
-/

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThreshold

open InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

run_cmd do
  for result in #[
      -- Lemma 1 (`lem:kl-fisher`)
      ``kl_fisher_integral_identity,
      ``global_kl_of_local_fisher,
      ``global_mi_of_local_fisher,
      ``local_fisher_of_global_mi,
      ``global_mi_iff_local_fisher,
      -- Lemma 2 (`lem:eta-bin`)
      ``binary_output_klContracts,
      ``bsc_klContracts_isLeast,
      ``binary_output_kl_sdpi,
      ``bsc_kl_sdpi,
      -- Proposition 1 (`prop:jensen-mono`)
      ``output_flip_jensen_monotonicity,
      ``not_reliablyComputableIn_of_squaredSensitivity_bound,
      ``threshold_le_of_squaredSensitivity_bound,
      -- Theorem 1 (`thm:copos-sdpi`)
      ``copositive_of_psd_add_nonneg,
      ``copositive_kl_sdpi,
      -- Theorem 2 (`thm:martingale-sdpi`)
      ``martingale_variance_kl_sdpi_iff,
      ``jensen_quadratic_kl_sdpi,
      ``nestedWeights_sum_and_cost,
      -- Theorem 3 (`thm:master-peeling`)
      ``master_peeling_unlayered,
      ``master_peeling_layered,
      -- Theorem 4 (`thm:k2-unlayered`)
      ``k2_unlayered_converse,
      ``k2_bound_lt_evansSchulman,
      ``k2_gap_closure,
      -- Theorem 5 (`thm:k3-unlayered-g208`)
      ``k3_unlayered_converse,
      ``k3_boundedSkip_converse,
      ``profileBound_exact_1_2_3,
      ``k3_sparse_converse,
      ``k3_sparse_threshold,
      -- Theorem 6 (`thm:layered-all256`)
      ``layered_all256_converse,
      ``layered_gap_closure,
      -- Theorem 7 (`thm:layered-maj3`)
      ``layered_maj3_converse,
      ``layered_maj3_no_constants,
      ``circuitOutputProb_not,
      ``layered_maj3_const_zero,
      ``layered_maj3_const_converse,
      -- Lemma 3 (`lem:quad-garble`)
      ``inQuad_iff_isGarblingOfBsc,
      ``isGarblingOfBsc_iff_mem_convexHull,
      ``quadrilateral_garbling_step,
      -- Theorem 8 (`thm:subpoly-sharing`)
      ``transcript_bound,
      ``sharing_lower_bound_at_sixth,
      ``sharing_lower_bound_above_sixth,
      ``subpolynomial_sharing_threshold,
      ``formula_achievability,
      -- Theorem 9 (`thm:barriers`)
      ``tree_mixture,
      ``tree_cost_decay,
      ``one_layer_maj3_exact_barrier,
      ``one_layer_maj3_exact_values,
      ``one_layer_maj3_iff,
      ``one_layer_maj3_root,
      ``output_noise_only_barrier,
      ``f25_one_fresh_weak_barrier,
      ``skip_chain_barrier,
      ``skip_chain_value,
      ``skip_chain_cost_ge,
      ``split_requirement,
      ``pure_f25_forces,
      -- Theorem 10 (`thm:slope-equiv`)
      ``slope_equivalence,
      ``nand_simulation_of_slope,
      ``reliable_set_eq,
      ``threshold_ge_sixth,
      ``threshold_eq_sixth_iff,
      ``integer_test_readOnce,
      -- Proposition 2 (`prop:es-l2-slope`)
      ``es_l2_slope,
      -- Proposition 3 (`prop:pairwise-obstruction`)
      ``pairwise_marginal_obstruction_law
    ] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThreshold
