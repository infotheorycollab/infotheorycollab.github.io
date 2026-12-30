import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Core
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Prior
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Degree2Cover
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.NineRules
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Subplotkin
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.NonlinearIdentities
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.NonlinearMinimax
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.NonlinearCurve
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.SchurOpt
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.LinearHash
import InfoTheory.PaperProofs.Ldc3QueryBlocklengthBoundsSupport.Barrier

/-!
# Exponential Blocklength Thresholds for Adaptive Binary 3-Query Locally Decodable Codes

Complete machine-checked Lean 4 formalization of every lemma, proposition, theorem, and
corollary in `paper/ldc-3query-blocklength-bounds/main.tex` (Theorems 1–4, Lemmas 1–10,
Propositions 1–3, and Appendices A–B), verified against standard Lean axioms only.
-/

open Lean InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds in
run_cmd do
  for result in [
      -- Lemma 1 & Lemma 4 (Core.lean)
      ``lem_injectivity,
      ``lem_tree_bound_single,
      ``lem_tree_bound,
      -- Lemma 2 (Prior.lean)
      ``lem_prior_part1,
      ``lem_prior_part2,
      -- Lemma 3 (Degree2Cover.lean)
      ``lem_t2_cover,
      -- Lemma 5 & Appendix A (NineRules.lean)
      ``quartic_cost_identity,
      ``lem_nine_rules_budget,
      ``lem_nine_rules_walsh_l1,
      ``ruleWalsh_expansion,
      ``ruleTripleCoeff_annihilates,
      ``lem_nine_rules_annihilate,
      -- Theorem 1 & Corollaries (Subplotkin.lean)
      ``trim_success_lower,
      ``subplotkin_pretrim_bound,
      ``subplotkin_excess_case3a,
      ``subplotkin_excess_case3b,
      ``thm_subplotkin,
      ``thm_subplotkin_cor_fixed_delta,
      ``thm_subplotkin_cor_endpoint,
      -- Proposition 1, Lemma 6, Lemma 7, Lemma 8 (NonlinearIdentities.lean)
      ``prop_M4_barrier_four,
      ``prop_M4_barrier_general,
      ``lem_M123_marginal_flip,
      ``lem_M123_low_order_zero,
      ``lem_M1_id,
      ``lem_M2_id,
      ``lem_M3_id,
      ``lem_tv_ideal,
      ``lem_moment_ineq,
      -- Appendix B & P_nl properties (NonlinearMinimax.lean)
      ``minimax_regime1,
      ``minimax_regimes234,
      ``Pnl_at_eighth,
      ``Pnl_at_fifth,
      ``Pnl_at_quarter,
      ``Pnl_lt_Pgm,
      ``Pnl_continuousOn,
      ``Pnl_antitoneOn,
      -- Theorem 2 (NonlinearCurve.lean)
      ``unanimous_adversary_bounds,
      ``thm_nonlinear_curve,
      -- Proposition 2 (SchurOpt.lean)
      ``prop_schur_opt,
      -- Lemma 9 & Theorem 3 (LinearHash.lean)
      ``lem_linear_quotient,
      ``lem_linear_cover,
      ``Plin_eq_half_of_ge,
      ``Plin_at_fifth,
      ``Plin_lt_Pgm,
      ``Plin_continuousOn,
      ``thm_linear_hash,
      ``thm_linear_hash_asymp,
      -- Lemma 10, Theorem 4, Proposition 3 (Barrier.lean)
      ``lem_odd_fourier,
      ``lem_odd_fourier_remainder,
      ``thm_barrier_local_kernel,
      ``thm_barrier_frechet_coincidence,
      ``prop_first_order_mono,
      ``prop_first_order_r1_r2] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
