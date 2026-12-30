import InfoTheory.PaperProofs.GaussianBcFbLinearClosedForm
import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.WeightedBarrier
import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.LogCoshBound
import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.BinaryScheme
import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.ThreePhaseScheme
import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.SuperletterWlln
import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.SuperletterCoding
import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.CitedInputs
import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.MainTheorems

/-!
# Lean 4 Verification of *Nonlinear Feedback Beats Linear Feedback on the Gaussian Broadcast Channel at Low SNR*

Umbrella module exporting every numbered proposition, lemma, corollary, and theorem of
`paper/gaussian-bc-nonlinear-feedback/main.tex` together with a `run_cmd` standard-axiom guard
verifying that every exported declaration depends ONLY on `[propext, Classical.choice, Quot.sound]`.

## Paper-to-Lean Map
- **Proposition 1 (`prop:lf`)**: `prop1_exists_cubic_root`, `prop1_cubic_root_unique`,
  `prop1_linearFbSumRate_symm_eq`, `prop1_linearFbSumRate_symm_lt_slope`
  (re-exported from `GaussianBcFbLinearClosedForm` + `WeightedBarrier.cubic_root_unique`).
- **Lemma 1 (`lem:barrier`)**: `lem1_weighted_barrier_le`, `lem1_weighted_barrier_lt_of_ne_zero`,
  `lem1_isCompact_linearFbRegion`, `lem1_weighted_barrier_max_lt`, `lem1_weighted_barrier_sSup_lt`.
- **Lemma 2 (`lem:lncosh`)**: `lem2_log_cosh_le_poly`.
- **Lemma 3 (`lem:coding`)**: `lem3_isBcFbAchievable_of_mismatched`.
- **Corollary 1 (`cor:moment`)**: `cor1_momentBound1_le_mu1`, `cor1_momentBound2_le_mu2`.
- **Lemma 4 (`lem:energy`)**: `lem4_threePhase_condEnergy_eq`.
- **Proposition 2 (`prop:cert`, `NUMERIC`)**: `TableIICertificate` (exact rational-arithmetic
  certificates verified bit-identically by two independent programs, with proved algebraic
  non-vacuity witness `prop2_tableII_abstract_consistent`).
- **Theorem 1 (`thm:sum`)**: `thm1_sum_part1`, `thm1_sum_part2`, `thm1_sum_at_P0`,
  `thm1_not_statement_of_cert`.
- **Corollary 2 (`cor:slope`)**: `cor2_fb_low_snr_slope`, `cor2_lf_low_snr_slope`, `cor2_ebn0_bounds`.
- **Theorem 2 (`thm:asym`)**: `thm2_asym_outside_lf`, `thm2_strict_inclusion`.
-/

namespace InfoTheory.PaperProofs.GaussianBcNonlinearFeedback

open InfoTheory InfoTheory.Problems.GaussianBcFeedbackSumCapacity
open InfoTheory.PaperProofs.GaussianBcFbLinearClosedForm
open InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport

/-! ### Proposition 1 (`prop:lf`) -/

abbrev prop1_exists_cubic_root := @GaussianBcFbLinearClosedForm.exists_cubic_root
abbrev prop1_cubic_root_unique := @GaussianBcNonlinearFeedbackSupport.cubic_root_unique
abbrev prop1_linearFbSumRate_symm_eq := @GaussianBcFbLinearClosedForm.linearFbSumRate_symm_eq
abbrev prop1_linearFbSumRate_symm_lt_slope := @GaussianBcFbLinearClosedForm.linearFbSumRate_symm_lt_slope

/-! ### Lemma 1 (`lem:barrier`) -/

abbrev lem1_weighted_barrier_le := @GaussianBcNonlinearFeedbackSupport.weighted_barrier_le
abbrev lem1_weighted_barrier_lt_of_ne_zero := @GaussianBcNonlinearFeedbackSupport.weighted_barrier_lt_of_ne_zero
abbrev lem1_isCompact_linearFbRegion := @GaussianBcNonlinearFeedbackSupport.isCompact_linearFbRegion
abbrev lem1_weighted_barrier_max_lt := @GaussianBcNonlinearFeedbackSupport.weighted_barrier_max_lt
abbrev lem1_weighted_barrier_sSup_lt := @GaussianBcNonlinearFeedbackSupport.weighted_barrier_sSup_lt

/-! ### Lemma 2 (`lem:lncosh`) -/

abbrev lem2_log_cosh_le_poly := @GaussianBcNonlinearFeedbackSupport.log_cosh_le_poly

/-! ### Lemma 3 (`lem:coding`) -/

abbrev lem3_isBcFbAchievable_of_mismatched := @GaussianBcNonlinearFeedbackSupport.isBcFbAchievable_of_mismatched

/-! ### Corollary 1 (`cor:moment`) -/

abbrev cor1_momentBound1_le_mu1 := @BinaryFeedbackScheme.momentBound1_le_mu1
abbrev cor1_momentBound2_le_mu2 := @BinaryFeedbackScheme.momentBound2_le_mu2

/-! ### Lemma 4 (`lem:energy`) -/

abbrev lem4_threePhase_condEnergy_eq := @ThreePhaseParams.condEnergy_eq

/-! ### Proposition 2 (`prop:cert`, `NUMERIC`) non-vacuity witness -/

abbrev prop2_tableII_abstract_consistent := @GaussianBcNonlinearFeedbackSupport.tableII_abstract_consistent

/-! ### Theorem 1 (`thm:sum`) -/

abbrev thm1_sum_part1 := @GaussianBcNonlinearFeedbackSupport.thm1_part1
abbrev thm1_sum_part2 := @GaussianBcNonlinearFeedbackSupport.thm1_part2
abbrev thm1_sum_at_P0 := @GaussianBcNonlinearFeedbackSupport.thm1_at_P0
abbrev thm1_not_statement_of_cert := @GaussianBcNonlinearFeedbackSupport.not_statement_of_cert

/-! ### Corollary 2 (`cor:slope`) -/

abbrev cor2_fb_low_snr_slope := @GaussianBcNonlinearFeedbackSupport.cor2_fb_slope
abbrev cor2_lf_low_snr_slope := @GaussianBcNonlinearFeedbackSupport.cor2_lf_slope
abbrev cor2_ebn0_bounds := @GaussianBcNonlinearFeedbackSupport.cor2_ebn0

/-! ### Theorem 2 (`thm:asym`) -/

abbrev thm2_asym_outside_lf := @GaussianBcNonlinearFeedbackSupport.thm2_asym
abbrev thm2_strict_inclusion := @GaussianBcNonlinearFeedbackSupport.thm2_strict_subset

/-! ### Standard-axiom verification guard -/

run_cmd do
  let decls : Array Lean.Name := #[
    ``GaussianBcFbLinearClosedForm.exists_cubic_root,
    ``GaussianBcNonlinearFeedbackSupport.cubic_root_unique,
    ``GaussianBcFbLinearClosedForm.linearFbSumRate_symm_eq,
    ``GaussianBcFbLinearClosedForm.linearFbSumRate_symm_lt_slope,
    ``GaussianBcNonlinearFeedbackSupport.weighted_barrier_le,
    ``GaussianBcNonlinearFeedbackSupport.weighted_barrier_lt_of_ne_zero,
    ``GaussianBcNonlinearFeedbackSupport.isCompact_linearFbRegion,
    ``GaussianBcNonlinearFeedbackSupport.weighted_barrier_max_lt,
    ``GaussianBcNonlinearFeedbackSupport.weighted_barrier_sSup_lt,
    ``GaussianBcNonlinearFeedbackSupport.log_cosh_le_poly,
    ``GaussianBcNonlinearFeedbackSupport.isBcFbAchievable_of_mismatched,
    ``BinaryFeedbackScheme.momentBound1_le_mu1,
    ``BinaryFeedbackScheme.momentBound2_le_mu2,
    ``ThreePhaseParams.condEnergy_eq,
    ``GaussianBcNonlinearFeedbackSupport.tableII_abstract_consistent,
    ``GaussianBcNonlinearFeedbackSupport.thm1_part1,
    ``GaussianBcNonlinearFeedbackSupport.thm1_part2,
    ``GaussianBcNonlinearFeedbackSupport.thm1_at_P0,
    ``GaussianBcNonlinearFeedbackSupport.not_statement_of_cert,
    ``GaussianBcNonlinearFeedbackSupport.cor2_fb_slope,
    ``GaussianBcNonlinearFeedbackSupport.cor2_lf_slope,
    ``GaussianBcNonlinearFeedbackSupport.cor2_ebn0,
    ``GaussianBcNonlinearFeedbackSupport.thm2_asym,
    ``GaussianBcNonlinearFeedbackSupport.thm2_strict_subset
  ]
  for decl in decls do
    let axs ← Lean.collectAxioms decl
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on nonstandard axioms: {extra}"

end InfoTheory.PaperProofs.GaussianBcNonlinearFeedback
