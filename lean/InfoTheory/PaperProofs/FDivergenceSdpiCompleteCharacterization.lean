import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.Defs
import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.UniversalCollapse
import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.SeparationAndDual
import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.AlphaMonotonicity
import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.Branch1AndUniform
import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.PhiF3Exact
import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.K4Galois
import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.QuantumHT
import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.ChannelReductions
import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.ProbabilityLaws

/-!
# Complete Characterization of the Universal Contraction Class for `f`-Divergences and Sharp Phase Transitions Beyond It

Guarded entry module for `paper/f-divergence-sdpi-complete-characterization/main.tex`
(algebraic and scalar ingredients for a partial formalization):

- **Core definitions (`Defs`):** `FPlus`, `FPlus.f0`, `FPlus.gbar`, `FPlus.wf`, `FPlus.Wf`,
  `divDiff2`, `fDiv`, `etaF`, `fChiSq`, `inUClass`, `inUClass2xm`, `PhiF`, `Kf`, `Lf`,
  and foundational lemmas `FPlus.f0_nonneg`, `FPlus.f0_pos`, `FPlus.gbar_convex`,
  `FPlus.wf_eq_Wf`, `FPlus.gbar_eq_of_wf`.
- **Lemma 1 & Theorem 1 (`UniversalCollapse`, `ChannelReductions`):**
  `divDiff2_gbar_eq`, `divDiff2_gbar_pos`, `lemma1_loss_identity`,
  `golden_identities`, `theorem1_monotone_wf_implies_contraction_le_tilted_chiSq`,
  `tilted_chiSq_sandwich`, `fMax_wf_eq_sign`, `operator_convex_mixture_wf_mono`,
  `neg_one_third_second_deriv_iff`, `fAlpha_local_C3_iff`.
- **Probability laws (Lemmas 1–2):** Radon–Nikodym midpoint evaluation (including singular
  endpoints), the finite binary-kernel divergence loss, closed-interval finite tilt minimization,
  and the finite two-point splitting identity.
- **Theorem 2 & Theorem 3 (`SeparationAndDual`, `ChannelReductions`):**
  `feps_gbar_eq`, `feps_wf_eq`, `feps_wf_mono_iff`, `feps_pick_violation`,
  `feps_neg_one_third_concave_iff`, `Pkink_pos`, `fkink_wf_mono`,
  `dual_law_Lalpha_boundary_identity`, `dual_envelope_from_monotonicity`,
  `theorem3_flagged_mixture_additivity`.
- **Lemma 3 & Theorem 4 (`AlphaMonotonicity`, `ChannelReductions`):**
  `lemma3_trig_chiSq_eq`, `slope_matched_P_strictMono`, `kernel_dominance_finite`,
  `theorem4_pointmass_mono`.
- **Theorem 5 (`Branch1AndUniform`):**
  `Dpoly_pos`, `R1_inf_lt_three_halves`, `L_inf_analytic_characterization`,
  `pade_power_bound`, `ineq_B_deriv_identity`, `ineq_A`.
- **Theorem 6 (`PhiF3Exact`):**
  `f3_stationarity_factorization`, `f3_stationarity_forces_lambda_half`,
  `phi_f3_curvature_invariant`, `phi_f3_channel_chiSq`, `phi_f3_eval_eq_formula`,
  `phi_f3_at_third`, `phi_f3_K3_limit`, `phi_f3_hasDerivAt`,
  `phi_f3_hasSecondDerivAt`, `phi_f3_L3`, `phi_f3_strictly_increasing`,
  `phi_f3_strictly_concave`.
- **Theorem 7 (`K4Galois`):**
  `stationarity_coupling`, `R1_at_one_identity`, `C2plus_gt_BSC`,
  `Pfull_factorization`, `Q4_root_in_unit_interval`, `Q4_mod_13_factorization`,
  `Q4_mod_17_factorization`, `Q4_mod_43_monic`, `primitive_with_transposition_eq_top`,
  `not_isSolvable_S10`.
- **Theorem 8 (`QuantumHT`):**
  `HT_midpoint_jacobian_cancel`, `binary_CQ_hockey_stick_isometry`,
  `single_qubit_Df1_HT_exact`, `classical_6pt_obstruction`.
-/

open Lean
open InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization
open InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.UniversalCollapse
open InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.SeparationAndDual
open InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.AlphaMonotonicity
open InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.Branch1AndUniform
open InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.PhiF3Exact
open InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.K4Galois
open InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.QuantumHT
open InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.ChannelReductions
open InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.ProbabilityLaws

run_cmd do
  for result in [
      -- Defs
      ``FPlus.f0_nonneg,
      ``FPlus.f0_pos,
      ``FPlus.gbar_convex,
      ``FPlus.wf_eq_Wf,
      ``FPlus.gbar_eq_of_wf,
      -- Lemma 1 & Theorem 1
      ``divDiff2_gbar_eq,
      ``divDiff2_gbar_pos,
      ``lemma1_loss_identity,
      ``golden_identities,
      ``theorem1_monotone_wf_implies_contraction_le_tilted_chiSq,
      ``tilted_chiSq_sandwich,
      ``fMax_wf_eq_sign,
      ``operator_convex_mixture_wf_mono,
      ``neg_one_third_second_deriv_iff,
      ``fAlpha_local_C3_iff,
      -- Probability laws
      ``fDiv_withDensity_midpoint,
      ``fDiv_withDensity_midpoint_fintype,
      ``two_point_split,
      ``finite_midpoint_divergence_loss,
      ``tilted_divDiff2,
      ``finite_tilt_minimizer,
      ``finite_binary_output_law,
      ``binary_kernel_divergence_loss,
      -- Theorem 2 & Theorem 3
      ``feps_gbar_eq,
      ``feps_wf_eq,
      ``feps_wf_mono_iff,
      ``feps_pick_violation,
      ``feps_neg_one_third_concave_iff,
      ``Pkink_pos,
      ``fkink_wf_mono,
      ``dual_law_Lalpha_boundary_identity,
      ``dual_envelope_from_monotonicity,
      ``theorem3_flagged_mixture_additivity,
      -- Lemma 3 & Theorem 4
      ``lemma3_trig_chiSq_eq,
      ``slope_matched_P_strictMono,
      ``kernel_dominance_finite,
      ``theorem4_pointmass_mono,
      -- Theorem 5
      ``Dpoly_pos,
      ``R1_inf_lt_three_halves,
      ``L_inf_analytic_characterization,
      ``pade_power_bound,
      ``ineq_B_deriv_identity,
      ``ineq_A,
      -- Theorem 6
      ``f3_stationarity_factorization,
      ``f3_stationarity_forces_lambda_half,
      ``phi_f3_curvature_invariant,
      ``phi_f3_channel_chiSq,
      ``phi_f3_eval_eq_formula,
      ``phi_f3_at_third,
      ``phi_f3_K3_limit,
      ``phi_f3_hasDerivAt,
      ``phi_f3_hasSecondDerivAt,
      ``phi_f3_L3,
      ``phi_f3_strictly_increasing,
      ``phi_f3_strictly_concave,
      -- Theorem 7
      ``stationarity_coupling,
      ``R1_at_one_identity,
      ``C2plus_gt_BSC,
      ``Pfull_factorization,
      ``Q4_root_in_unit_interval,
      ``Q4_mod_13_factorization,
      ``Q4_mod_17_factorization,
      ``Q4_mod_43_monic,
      ``primitive_with_transposition_eq_top,
      ``not_isSolvable_S10,
      -- Theorem 8
      ``HT_midpoint_jacobian_cancel,
      ``binary_CQ_hockey_stick_isometry,
      ``single_qubit_Df1_HT_exact,
      ``classical_6pt_obstruction] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
