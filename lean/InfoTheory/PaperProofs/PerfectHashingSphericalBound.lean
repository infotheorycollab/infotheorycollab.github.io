import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.FourHashRate
import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.AsymptoticRate
import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.CitedInputsCheck
import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.SchurBarrier
import Lean.Util.CollectAxioms

/-! Entry module for the perfect-hashing paper.

* Lemma 2 (pair weights are Hessian entries): `ordered_anchor_hessian`, `elementary_hessian`.
* Lemma 3 (weighted Hansel distance): `weighted_hansel_distance` (step 1: `fixed_anchor_hansel`).
* Lemma 4 (Euclidean embedding, equality and optimality at uniform):
  `perfect_hash_euclidean_embedding`.
* Lemma 8 (Appendix A identity): `embedding_cost_identity`, `elementary_gradient`.
* Theorem 1 (`R_k ≤ ρ_k`, unique root): `perfect_hash_rate_le_unique_root`, which takes the
  published Kabatiansky–Levenshtein bound `KabatianskyLevenshteinBound` (see `CitedInputs`)
  as an explicit hypothesis; `perfectHashRate_four_eq` identifies `R_4` with the four-hash rate.
* Lemmas 5–7 and Theorem 2 (`R_4 < 0.2879`): `four_hash_rate_lt` and the results listed below.
* Proposition 3 (barrier for the local inequality): `schur_row_barrier`.
-/

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

run_cmd do
  for result in #[``kernel_eq_projection, ``kernel_entries, ``kernel_posSemidef, ``kernel_rank,
      ``kernel_distance, ``kernel_mean_diagonal, ``marginalVariance_bound, ``localGap_posSemidef,
      ``kernel_uniform_square, ``localGap_singular_row_three, ``localGap_singular_row_four,
      ``balanced_puncturing, ``symbolFrequency_sum, ``admissible_of_balanced, ``weighted_hansel_four,
      ``totalKernel_hansel, ``totalKernel_mean_diagonal, ``diagonalSelection_card,
      ``kernelTotal_eq_level_one, ``kernelLevel_posSemidef, ``kernelLevel_diag_pos,
      ``kernelLevel_rank, ``kernelLevel_recurrence, ``schur_recurrence_for_code,
      ``trace_sq_le_rank_mul_trace_square, ``rank_bound_of_schur, ``rank_bound_for_schur_witness,
      ``four_hash_ball_rank_bound, ``four_hash_rank_certificate, ``schur_weighted_window, ``schur_window_rank,
      ``punctureCost_lt, ``window_ball_exponent, ``schur_row_with_margin,
      ``schur_window_witness, ``four_hash_rate_lt,
      ``ordered_anchor_hessian, ``elementary_hessian, ``elementary_gradient, ``fixed_anchor_hansel,
      ``weighted_hansel_distance, ``embedding_cost_identity, ``supported_hash_embedding,
      ``perfect_hash_euclidean_embedding, ``uniform_hash_embedding_optimal,
      ``symmetric_embedding_energy_bound, ``kl_sine_eq_cosine, ``kabatiansky_levenshtein_cosine,
      ``spherical_root_unique, ``perfect_hash_code_embedding, ``spherical_lift_of_energy,
      ``perfect_hash_spherical_lift, ``hanselDistance_limit, ``perfect_hash_spherical_rate,
      ``perfect_hash_rate_le_unique_root, ``perfectHashCode_four_iff, ``perfectHashRate_four_eq,
      ``two_le_sphericalCodeMax, ``klSineExponent_pos,
      ``localGap_test_form, ``schur_row_barrier, ``schurRow_clears_barrier] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
