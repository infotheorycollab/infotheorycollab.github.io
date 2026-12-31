import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.Defs
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.FiberRank
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.Wronskian
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.CoordConverse
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.DeltaBL
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.RedundancyDualCore
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.InitialSlope
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.Converses2a
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.RedundancyDualR3Geom
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.RedundancyDualR3Cases
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.RedundancyDualR3D4
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.RedundancyDualR3
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.A2Dichotomy
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.Ell2Exact
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.EntropicBL
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.SmallSConverse
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.SmallSConversePart2

/-!
# List-Recovery Radius Tradeoffs and Folding Thresholds for Folded Reed–Solomon Codes

Guarded entry module for `paper/frs-list-recovery-radius-tradeoff/main.tex`
(full §1.6 closure of all 13 numbered results: Theorems 1–7 and Lemmas 1–6):

- **Lemma 1 (`lem:wronskian`, Folded Wronskian BL Feasibility):**
  `lemma_wronskian_k_eq_one`, `lemma_wronskian_bl_feasible`, `lemma_wronskian_hit_miss_bound`
- **Lemma 2 (`lem:rank-nullity`, Exact Rank-Nullity Identity):**
  `lemma_rank_nullity_identity`, `lemma_rank_nullity_support_bound`
- **Lemma 3 (`lem:coord-converse`, Coordinate-Axis FRS Converse):**
  `lemma_coord_converse_denominators_pos`, `lemma_coord_converse_finite`,
  `lemma_coord_converse_asymp`, `rhoStar_le_Phi`
- **Theorem 1 (`thm:a2-dichotomy`, Exact `a = 2` Dichotomy):**
  `theorem_a2_dichotomy_part1`, `theorem_a2_dichotomy_part2_small`,
  `theorem_a2_dichotomy_part2_large`
- **Theorem 2 (`thm:delta-bl`, Recursive `Δ_ℓ` BL Inequality & Linear Bound):**
  `theorem_delta_bl_bound`, `theorem_delta_bl_linear`, `theorem_delta_bl_frs_achievability`
- **Theorem 3 (`thm:redundancy-dual`, Affine-Redundancy Dual Theorem & `(3,2)`/`(2,3)` Folding):**
  `theorem_redundancy_dual_part1`, `theorem_redundancy_dual_tight`,
  `theorem_redundancy_dual_cbl39`, `theorem_redundancy_dual_cbl39_tight`,
  `theorem_redundancy_dual_fold_32`, `rhoStar_3_2_eq_Phi`,
  `theorem_redundancy_dual_cbl28_lb`, `theorem_redundancy_dual_fold_23`
- **Theorem 4 (`thm:small-s`, Necessary Small-`s` Folding Lower Bounds at `q = Θ(n)`):**
  `theorem_small_s_part1`, `theorem_small_s_part2_23`,
  `theorem_small_s_part2_32`, `theorem_small_s_part2_2a`
- **Theorem 5 (`thm:ell2-and-entropic`, Exact `C_BL(2,1..8)`, `(2,3)` Resolution & `(2,4)` Envelope):**
  `theorem_cbl2_small_ub`, `theorem_cbl2_small_lb`, `rhoStar_2_3_eq_Phi`,
  `theorem_cbl2_le_F2_sharp`, `theorem_cbl2_16_le_24`, `theorem_rhoStar_2_4_comb_lb`,
  `discrete_entropic_bl`, `theorem_entropic_finite_s`, `theorem_rhoStar_ge_rhoEnt`,
  `theorem_24_full_range_envelope`
- **Lemma 4 (`lem:2d-lift`, Unified 2D-Lift Lemma):**
  `lemma_2d_dual_on_plane`, `lemma_2d_lift_part1`, `lemma_2d_lift_part2`
- **Theorem 6 (`thm:converses-2a`, Large-Rate `(2,a)` & `(4,2)` Converses):**
  `converses_24_path_of_5_squares`, `theorem_converses_2a_general_bound`,
  `theorem_converses_2a_strict_disproof_and_limit`, `theorem_converses_24`,
  `theorem_converses_42`
- **Theorem 7 (`thm:initial-slope`, Universal `Θ(log ℓ)` Initial Slope):**
  `theorem_initial_slope_bounds`, `theorem_initial_slope_ratio_iff`
- **Lemma 5 (`lem:bad-lines`, Distinct 1D Bad Lines):**
  `lemma_bad_lines`
- **Lemma 6 (`lem:proj-helly`, Projective Helly Property for 1D Subspaces):**
  `lemma_proj_helly`
-/

open Lean InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff in
run_cmd do
  for result in [
      -- Lemma 1 (lem:wronskian)
      ``lemma_wronskian_k_eq_one,
      ``lemma_wronskian_bl_feasible,
      ``lemma_wronskian_hit_miss_bound,
      -- Lemma 2 (lem:rank-nullity)
      ``lemma_rank_nullity_identity,
      ``lemma_rank_nullity_support_bound,
      -- Lemma 3 (lem:coord-converse)
      ``lemma_coord_converse_denominators_pos,
      ``lemma_coord_converse_finite,
      ``lemma_coord_converse_asymp,
      ``rhoStar_le_Phi,
      -- Theorem 1 (thm:a2-dichotomy)
      ``theorem_a2_dichotomy_part1,
      ``theorem_a2_dichotomy_part2_small,
      ``theorem_a2_dichotomy_part2_large,
      -- Theorem 2 (thm:delta-bl)
      ``theorem_delta_bl_bound,
      ``theorem_delta_bl_linear,
      ``theorem_delta_bl_frs_achievability,
      -- Theorem 3 (thm:redundancy-dual)
      ``theorem_redundancy_dual_part1,
      ``theorem_redundancy_dual_tight,
      ``theorem_redundancy_dual_cbl39,
      ``theorem_redundancy_dual_cbl39_tight,
      ``theorem_redundancy_dual_fold_32,
      ``rhoStar_3_2_eq_Phi,
      ``theorem_redundancy_dual_cbl28_lb,
      ``theorem_redundancy_dual_fold_23,
      -- Theorem 4 (thm:small-s)
      ``theorem_small_s_part1,
      ``theorem_small_s_part2_23,
      ``theorem_small_s_part2_32,
      ``theorem_small_s_part2_2a,
      -- Theorem 5 (thm:ell2-and-entropic)
      ``theorem_cbl2_small_ub,
      ``theorem_cbl2_small_lb,
      ``rhoStar_2_3_eq_Phi,
      ``theorem_cbl2_le_F2_sharp,
      ``theorem_cbl2_16_le_24,
      ``theorem_rhoStar_2_4_comb_lb,
      ``discrete_entropic_bl,
      ``theorem_entropic_finite_s,
      ``theorem_rhoStar_ge_rhoEnt,
      ``theorem_24_full_range_envelope,
      -- Lemma 4 (lem:2d-lift)
      ``lemma_2d_dual_on_plane,
      ``lemma_2d_lift_part1,
      ``lemma_2d_lift_part2,
      -- Theorem 6 (thm:converses-2a)
      ``converses_24_path_of_5_squares,
      ``theorem_converses_2a_general_bound,
      ``theorem_converses_2a_strict_disproof_and_limit,
      ``theorem_converses_24,
      ``theorem_converses_42,
      -- Theorem 7 (thm:initial-slope)
      ``theorem_initial_slope_bounds,
      ``theorem_initial_slope_ratio_iff,
      -- Lemma 5 (lem:bad-lines)
      ``lemma_bad_lines,
      -- Lemma 6 (lem:proj-helly)
      ``lemma_proj_helly] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
