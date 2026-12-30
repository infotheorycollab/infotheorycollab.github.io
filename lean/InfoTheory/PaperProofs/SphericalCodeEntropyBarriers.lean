import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.EntropyCoupling
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.Transport
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.CountableMixture
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.CitedInputs
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.ConflictIdentity
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.GaussianMixtureCoupling
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.CenteredQuantization
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.SingleSummandFromL2
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.SubspaceCoupling
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.VarianceAndFiniteN
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.RateBoundGlue
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.ExactFiniteNAndDichotomy
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.PermutationOrbits
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.SublinearKLAndMixing
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.ExactOrbitAndGaussianBarriers
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.Exchangeable
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.QuadraticKL
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.GapIndependentBlocks
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.ExactMixingBarriers
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.LargeDeviationCollapse
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.AllAngleSeparation

/-!
# Entropy-Coupling Barriers for Spherical Codes (Kernel-Checked Entry Module)

This entry module re-exports the Lean developments for the spherical-code
entropy-barriers manuscript. Its compile-time guard checks the listed results
and each theorem in their shared namespace against the standard axiom list.
-/

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
  let required : List Name := [
    -- Proposition 1 (Conflict-Probability Identity, Caro–Wei bound, uniform-code attainment)
    ns ++ `proposition_1_conflict_identity,
    ns ++ `inv_maxCodeSize_le_conflict_prob,
    ns ++ `uniformOnCode_conflict_prob,
    ns ++ `caro_wei,
    -- Theorem 1 (Universal Single-Summand Gaussian-Mixture Entropy Coupling & Subspace Rank)
    ns ++ `theorem_1_finite_support,
    ns ++ `theorem_1_single_summand_coupling,
    ns ++ `exists_centered_centroid_partition,
    ns ++ `theorem_1_single_summand_coupling_from_l2,
    ns ++ `theorem_1_subspace_coupling,
    -- Lemma 1 (Exact Variance Bound for Independent Coupled Summands)
    ns ++ `lemma_1_variance_bound,
    ns ++ `lemma_1_norm_sq_variance,
    -- Theorem 2 (Non-Asymptotic L²-Upgraded Rate Bound & Exact Independent-Summand Forms)
    ns ++ `theorem_2a_variational_rate_bound,
    ns ++ `theorem_2b_explicit_cubic_rate,
    ns ++ `rate_bound_of_w2_summands,
    ns ++ `theorem_2a_from_l2_summands,
    ns ++ `theorem_2b_from_l2_summands,
    -- Corollary 1 (Quantitative Structural Dichotomy & Asymptotic Spherical-Code Sequence)
    ns ++ `corollary_1_structural_dichotomy,
    ns ++ `corollary_1_asymptotic_codes,
    ns ++ `corollary_1_structural_dichotomy_from_l2,
    ns ++ `corollary_1_asymptotic_codes_from_l2,
    -- Lemma 2 (Universal Permutation-to-Product W₂ Coupling: Unsigned & Signed)
    ns ++ `lemma_2_perm_w2_coupling,
    ns ++ `lemma_2_signed_perm_w2_coupling,
    -- Theorem 3(a) & 3(b) (Unconditional Orbit & Sublinear-Rényi-Mixture Barriers)
    ns ++ `theorem_3a_unconditional_perm_orbit_barrier,
    ns ++ `theorem_3a_signed_perm_orbit_barrier,
    ns ++ `theorem_3a_unconditional_perm_orbit_barrier_from_l2,
    ns ++ `theorem_3a_signed_perm_orbit_barrier_from_l2,
    ns ++ `spherical_mixture_barrier,
    ns ++ `theorem_3b_perm_orbit_mixture_barrier,
    -- Corollary 2 (Exchangeable laws)
    ns ++ `corollary_2_exchangeable_barrier,
    -- Theorem 4(a) & 4(b) (Sublinear-KL & Talagrand T₂-Perturbation Barriers)
    ns ++ `theorem_4a_radial_w2_bound,
    ns ++ `theorem_4a_sublinear_kl_barrier,
    ns ++ `theorem_4a_sublinear_kl_barrier_from_l2,
    ns ++ `theorem_4a_kl_converse,
    ns ++ `theorem_4a_kl_converse_ennreal,
    ns ++ `theorem_4b_t2_perturbation_barrier,
    ns ++ `theorem_4b_t2_perturbation_barrier_from_l2,
    -- Proposition 2 (Quadratic KL rate and converse)
    ns ++ `iid_average_tail,
    ns ++ `iid_change_of_measure,
    ns ++ `gaussian_pair_transfer,
    ns ++ `quadratic_uniform,
    ns ++ `proposition_2_quadratic_kl_rate,
    ns ++ `proposition_2_quadratic_kl_converse,
    -- Theorem 5(a) & 5(b) (Weakly Dependent Barriers: m_n-Dependent & β-Mixing)
    ns ++ `theorem_5a_m_dependent_barrier,
    ns ++ `theorem_5a_m_dependent_barrier_from_l2,
    ns ++ `theorem_5b_beta_mixing_barrier,
    ns ++ `theorem_5b_beta_mixing_barrier_from_l2,
    -- Theorem 6(a) & 6(b) (All-Angle Collapse of Large-Deviation Rate Functional)
    ns ++ `theorem_6a_exact_code_size,
    ns ++ `theorem_6b_chernoff_reduction,
    ns ++ `theorem_6b_finite_n_collapse,
    ns ++ `theorem_6b_asymptotic_collapse,
    ns ++ `theorem_6b_pi_over_four_gap,
    ns ++ `theorem_6_all_angle_collapse,
    -- Non-vacuity proofs for explicit literature-input hypotheses
    ns ++ `csiszarIProjectionProp_nonvacuous,
    ns ++ `weakLimitCouplingProp_nonvacuous,
    ns ++ `theorem_4a_finite_excess_from_l2,
    ns ++ `radial_fields_nonempty,
    ns ++ `berbee_identity_witness,
    ns ++ `berbee_small_witness,
    ns ++ `satisfiesT2_dirac
  ]
  let env ← getEnv
  for name in required do
    match env.find? name with
    | none => throwError "Required theorem {name} not found in environment"
    | some info =>
      unless info.isTheorem do
        throwError "Required declaration {name} is not a theorem"
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on nonstandard axiom {dep}"
  let mut count := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      count := count + 1
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on nonstandard axiom {dep}"
  unless count ≥ required.length do
    throwError "The spherical-code axiom guard found fewer theorems ({count}) than required ({required.length})"
