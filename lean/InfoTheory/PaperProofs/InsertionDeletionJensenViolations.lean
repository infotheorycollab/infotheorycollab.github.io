import Lean
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.ChannelBasics
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SubadditivityAndBracket
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.UniversalIdentity
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SingleEditCompat
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.FixedBlocklengthPart1
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.FixedBlocklength
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.FixedBlocklengthMain
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SkellamEntropy
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SkellamCrossover
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SparseEditParser
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SparseEditSupport
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.WindowTransfer
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.BlockPartition
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SparseEditMoments
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SparseEditConverse
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SkellamLimit
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.LowNoiseExpansion
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.HighReplacementWalshCore
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.HighReplacementWalshBridge
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.HighReplacementWalsh
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.HighReplacementAchievabilityCore
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.HighReplacementAchievability
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.DeletionThinning
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.Obstructions

/-!
# Formal Verification of "Fixed-Blocklength Jensen Violations, Asymptotic Convexity Regimes, and Zero-Edge Reductions for Gallager's Insertion–Deletion Channel"

This top-level module imports all support modules and audits that every stated theorem,
proposition, and lemma in the manuscript (all 9 analytic environments; Proposition 1 is
certified numerically via exact rational transition matrices and Topsøe duality in
`paper/insertion-deletion-jensen-violations/code/verify_paper.py`) depends solely on the
standard Lean 4 axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Theorem-to-Lean Map
* **Lemma 1 (`lem:basic-identities`)**:
  - `idsMaxMI_subadd`, `idsCapacity_eq_tendsto`, `idsCapacity_ge_div_sub_lengthEntropy`,
    `idsMaxMI_sub_lengthEntropy_le`
  - `idsMI_le_universal`, `idsMI_uniform_eq_universal`, `idsMI_le_keepProb`,
    `idsCapacity_le_keepProb`
* **Lemma 2 (`lem:compat`)**:
  - `delCompat_interval`, `insCompat_interval`, `M_D_law`, `M_I_law`,
    `expectation_M_I_eq_M_D`, `c_n_eq_ins`, `c_n_tendsto`
* **Theorem 1 (`thm:fixed-n`)**:
  - `thm1_uniform_expansion`, `thm1_maxMI_expansion`, `thm1_jensen_gap`,
    `thm1_strict_violation`, `thm1_strict_satisfaction`
* **Proposition 1 (`prop:n2-witness`)**:
  - Certified numerically via exact rational transition matrices and Topsøe duality (`NUMERIC`).
* **Theorem 2 (`thm:skellam`)**:
  - `thm2_skellam_limit`, `thm2_jensen_gap_tendsto`, `thm2_sign_reversal_crossover`
* **Theorem 3 (`thm:low-noise`)**:
  - `thm3_low_noise_lower`, `thm3_low_noise_upper`, `thm3_polar_expansion`,
    `thm3_boundary_removal_excess`, `thm3_capacity_jensen_gap_tendsto`,
    `thm3_jsUnnorm_pos`, `thm3_local_joint_convexity`
* **Theorem 4 (`thm:high-repl`)**:
  - `thm4_walsh_limit`, `thm4_high_repl_upper`, `thm4_high_repl_lower`,
    `thm4_high_repl_cap`, `thm4_hypotenuse_jensen_gap`, `thm4_hypotenuse_strict_convexity`
* **Lemma 3 (`lem:TD`)**:
  - `TD_holds`, `radialCap_div_monotone`, `radialCap_le_mul`,
    `radialLimit_tendsto`, `lem3_radialLimit_asymp`
* **Theorem 5 (`thm:zero-edge`)**:
  - `edgeChords_iff_TI`, `thm5_TI_at_origin`, `thm5_near_edge_strict_convexity`
* **Proposition 2 (`prop:obstructions`)**:
  - `prop2_routing_tv`, `prop2_no_routing_kernel`, `prop2_gal_cond_law`, `prop2_resampling_tv`
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open Lean in
run_cmd do
  for result in #[
      -- Lemma 1 (lem:basic-identities)
      ``idsMaxMI_subadd,
      ``idsCapacity_eq_tendsto,
      ``idsCapacity_ge_div_sub_lengthEntropy,
      ``idsMaxMI_sub_lengthEntropy_le,
      ``idsMI_le_universal,
      ``idsMI_uniform_eq_universal,
      ``idsMI_le_keepProb,
      ``idsCapacity_le_keepProb,
      -- Lemma 2 (lem:compat)
      ``delCompat_interval,
      ``insCompat_interval,
      ``M_D_law,
      ``M_I_law,
      ``expectation_M_I_eq_M_D,
      ``c_n_eq_ins,
      ``c_n_tendsto,
      -- Theorem 1 (thm:fixed-n)
      ``thm1_uniform_expansion,
      ``thm1_maxMI_expansion,
      ``thm1_jensen_gap,
      ``thm1_strict_violation,
      ``thm1_strict_satisfaction,
      -- Theorem 2 (thm:skellam)
      ``thm2_skellam_limit,
      ``thm2_jensen_gap_tendsto,
      ``thm2_sign_reversal_crossover,
      -- Theorem 3 (thm:low-noise)
      ``thm3_low_noise_lower,
      ``thm3_low_noise_upper,
      ``thm3_polar_expansion,
      ``thm3_boundary_removal_excess,
      ``thm3_capacity_jensen_gap_tendsto,
      ``thm3_jsUnnorm_pos,
      ``thm3_local_joint_convexity,
      -- Theorem 4 (thm:high-repl)
      ``thm4_walsh_limit,
      ``thm4_high_repl_upper,
      ``thm4_high_repl_lower,
      ``thm4_high_repl_cap,
      ``thm4_hypotenuse_jensen_gap,
      ``thm4_hypotenuse_strict_convexity,
      -- Lemma 3 (lem:TD)
      ``TD_holds,
      ``radialCap_div_monotone,
      ``radialCap_le_mul,
      ``radialLimit_tendsto,
      ``lem3_radialLimit_asymp,
      -- Theorem 5 (thm:zero-edge)
      ``edgeChords_iff_TI,
      ``thm5_TI_at_origin,
      ``thm5_near_edge_strict_convexity,
      -- Proposition 2 (prop:obstructions)
      ``prop2_routing_tv,
      ``prop2_no_routing_kernel,
      ``prop2_gal_cond_law,
      ``prop2_resampling_tv] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
