import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.BinaryVariational
import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.GraphBarrier
import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.MainTheorems

/-!
# Formal Verification of "Sequential Interactivity Does Not Help Locally Private Independence Testing"

Entry module re-exporting and axiom-guarding every numbered theorem, proposition, lemma, and
corollary of `paper/ldp-independence-interactivity/main.tex`:

- **Proposition 1** (Feasibility boundary, diagonal witness, attainment & universal envelope):
  `feasibility_boundary`, `scaledOverlap_uniformDiag`, `variational_attainment_and_envelope`,
  and `binary_feasibility` (k = 2).
- **Theorem 1** (Universal NI–SI collapse): `universal_ni_si_collapse` (with NI upper bound
  `ni_upper_bound`).
- **Theorem 2** (Five-regime asymptotic evaluation of `1 / R(k, α)`):
  `five_regime_variational_eval`.
- **Lemma 1** (Reverse-KL chain rule): `reverse_kl_chain_rule`.
- **Lemma 2** (Uniform-marginal subsquare permutation converse): `subsquare_perm_second_moment`,
  `subsquare_si_converse`, `subsquare_si_converse_small_eps`, `universal_diag_si_converse`.
- **Lemma 3** (Large-`F` variational characterization & SI converse): `variationalK_ge_largeF`,
  `large_F_upper_and_converse`.
- **Lemma 4** (Marginal row-sum cap & moments): `marginal_row_sum_cap`,
  `marginal_moment_bounds`, `marginal_moment_bounds_snd`.
- **Lemma 5** (Layer-cake collision & small-`g` greedy pairing):
  `layer_cake_collision_and_greedy_pairing`.
- **Lemma 6** (Four-swap multivariate Leibniz martingale bound):
  `multivariate_leibniz_martingale_bound`, `four_swap_history_l1_bound`.
- **Proposition 2** (Four-swap SI converse on `F ≤ 100 √k`, `g ≤ k^{1/3}`):
  `four_swap_si_converse`.
- **Lemma 7** (Pseudorandom `d`-matching overlap bound):
  `exists_pseudorandom_d_matching`, `nine_pair_charging_bound`, `pseudorandom_d_matching`.
- **Theorem 3** (Exact binary variational curve): `binary_variational_curve`,
  `optimalLaw_pmf`, `optimalCovariance_mem`.
- **Theorem 4** (Non-asymptotic overlap barrier Bounds A, B, C for simple `d`-regular bipartite
  graphs): `barrier_bound_A`, `barrier_bound_B`, `barrier_bound_C`.
- **Corollary 1** (Universal minimax barrier `L(P_G) ≥ k^{1/2} + (1/4) k^{1/4} - 2` for `k ≥ 121`):
  `minimax_barrier_corollary`.
-/

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `InfoTheory.PaperProofs.LdpIndependenceInteractivity
  let required : List Name := [
    ns ++ `feasibility_boundary,
    ns ++ `scaledOverlap_uniformDiag,
    ns ++ `variational_attainment_and_envelope,
    ns ++ `binary_feasibility,
    ns ++ `universal_ni_si_collapse,
    ns ++ `universal_ni_si_collapse_general,
    ns ++ `ni_upper_bound,
    ns ++ `five_regime_variational_eval,
    ns ++ `finite_alphabet_compression,
    ns ++ `generalAchievableSI_iff_achievableSI,
    ns ++ `nSI_general_eq_nSI,
    ns ++ `reverse_kl_chain_rule,
    ns ++ `reverse_kl_chain_rule_expectation,
    ns ++ `subsquare_perm_second_moment,
    ns ++ `subsquare_si_converse,
    ns ++ `subsquare_si_converse_general,
    ns ++ `subsquare_si_converse_small_eps,
    ns ++ `subsquare_si_converse_small_eps_general,
    ns ++ `universal_diag_si_converse,
    ns ++ `universal_diag_si_converse_general,
    ns ++ `variationalK_ge_largeF,
    ns ++ `large_F_upper_and_converse,
    ns ++ `large_F_upper_and_converse_general,
    ns ++ `marginal_row_sum_cap,
    ns ++ `marginal_moment_bounds,
    ns ++ `marginal_moment_bounds_snd,
    ns ++ `layer_cake_collision_and_greedy_pairing,
    ns ++ `multivariate_leibniz_martingale_bound,
    ns ++ `four_swap_history_l1_bound,
    ns ++ `four_swap_si_converse,
    ns ++ `four_swap_si_converse_general,
    ns ++ `exists_pseudorandom_d_matching,
    ns ++ `nine_pair_charging_bound,
    ns ++ `pseudorandom_d_matching,
    ns ++ `binary_variational_curve,
    ns ++ `optimalLaw_pmf,
    ns ++ `optimalCovariance_mem,
    ns ++ `SimpleRegularBipartite.barrier_bound_A,
    ns ++ `SimpleRegularBipartite.barrier_bound_B,
    ns ++ `SimpleRegularBipartite.barrier_bound_C,
    ns ++ `SimpleRegularBipartite.minimax_barrier_corollary
  ]
  let env ← getEnv
  for req in required do
    unless env.contains req do
      throwError "Required theorem {req} is missing from the environment"
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      count := count + 1
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on nonstandard axiom {dep}"
  unless count > 0 do
    throwError "The private independence axiom guard found no public theorems"
  logInfo m!"LdpIndependenceInteractivity axiom guard verified {count} public theorems (standard axioms only)."
