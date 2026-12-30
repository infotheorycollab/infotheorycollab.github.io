import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.Basic
import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.NumberTheory
import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.LiftedAG
import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.Converse
import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.Kernel
import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.SharedTau
import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.GraphBarriers
import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.ProblemP
import Lean.Util.CollectAxioms

/-!
# Universal Lifted Affine-Geometry PIR Codes and Structural Barriers on Redundancy

Guarded entry module for the complete Lean 4 formalization of *Universal Lifted
Affine-Geometry PIR Codes and Structural Barriers on Redundancy*
(`paper/lifted-affine-pir-codes/main.tex`):

- **Preliminaries** (`Basic.lean`): `isPirCode_iff_span` (Def. 1 span/sum equivalence),
  `even_server_identity` (Eq. (3): `r_pir s (2t) = r_pir s (2t - 1) + 1`).
- **Lemma 1** (`lem:crt-omega`, `NumberTheory.lean`): `lemma1_infinitely_many_primes`,
  `lemma1_two_distinct_primes`, `lemma1_crt_omega`.
- **Lemma 2** (`lem:kronecker`, `NumberTheory.lean`): `lemma2_two_prime_density`.
- **Theorem 1 & Remark 2** (`thm:lifted-ag`, `rem:joint`, `LiftedAG.lean`):
  `lifted_ag_finite_field_joint`, `lifted_ag_finite_field`, `theorem1_finite_joint`,
  `theorem1_finite`, `theorem1_limsup_q_add_2`, `theorem1_limsup_q_add_3`.
- **Corollary 1** (`cor:k5-finite`, `LiftedAG.lean`): `corollary1_k5_finite`.
- **Theorem 2** (`thm:converse`, `Converse.lean`): `theorem2_single_parity_converse`,
  `theorem2_exact_sp_limit`, `theorem2_exact_sp_joint_limit`.
- **Theorem 3** (`thm:kernel-dim`, `Kernel.lean`): `exists_rv_normalization`,
  `evalMap_surjective`, `rao_vardy_lower_bound`, `theorem3_exact_kernel_dim`,
  `theorem3_k5_exact_dim_five`, `theorem3_exterior_square_kernel`,
  `theorem3_k5_dim_five`.
- **Theorem 4** (`thm:shared-tau`, `SharedTau.lean`): `theorem4_shared_tau`,
  `theorem4_distinct_tau_lower`.
- **Proposition 1** (`prop:max-deg`, `GraphBarriers.lean`):
  `proposition1_max_degree_obstruction`.
- **Theorem 5** (`thm:cyclomatic`, `GraphBarriers.lean`): `theorem5_cyclomatic_barrier`.
- **Theorem 6 & Appendix B** (`thm:problem-p`, `ProblemP.lean`): `problemP_grid_upper`,
  `theorem6_reduction`, `theorem6_quad_rank_lower`, `theorem6_affine_subspace_lower`,
  `theorem6_two_sided_bounds`, `theorem6_exact_small_values`.
-/

open Lean InfoTheory.PaperProofs.LiftedAffinePirCodes in
run_cmd do
  for result in [
      ``isPirCode_iff_span,
      ``even_server_identity,
      ``lemma1_infinitely_many_primes,
      ``lemma1_two_distinct_primes,
      ``lemma1_crt_omega,
      ``lemma2_two_prime_density,
      ``lifted_ag_finite_field_joint,
      ``lifted_ag_finite_field,
      ``theorem1_finite_joint,
      ``theorem1_finite,
      ``theorem1_eventually_bound,
      ``theorem1_limsup_q_add_2,
      ``theorem1_limsup_q_add_3,
      ``corollary1_k5_finite,
      ``theorem2_single_parity_converse,
      ``theorem2_exact_sp_limit,
      ``theorem2_exact_sp_joint_limit,
      ``exists_rv_normalization,
      ``evalMap_surjective,
      ``rao_vardy_lower_bound,
      ``theorem3_exact_kernel_dim,
      ``theorem3_k5_exact_dim_five,
      ``theorem3_exterior_square_kernel,
      ``theorem3_k5_dim_five,
      ``theorem4_shared_tau,
      ``theorem4_distinct_tau_lower,
      ``proposition1_max_degree_obstruction,
      ``theorem5_cyclomatic_barrier,
      ``problemP_grid_upper,
      ``theorem6_reduction,
      ``theorem6_quad_rank_lower,
      ``theorem6_affine_subspace_lower,
      ``theorem6_two_sided_bounds,
      ``h_P_two,
      ``h_P_three,
      ``h_P_four,
      ``h_P_five,
      ``h_P_six,
      ``theorem6_exact_small_values
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
