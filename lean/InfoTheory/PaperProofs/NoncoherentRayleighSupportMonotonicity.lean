import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.Base
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.RegularityKKT
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.ZeroCount
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.ContactSaturation
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.JacobianCrossing
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.MonotonicityStaircase
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.LogMeanSurvival
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.MellinCardinality
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.HighSNRCapacity
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.CitedInputs
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.CapacityRegularity
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.OptimalKKT
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.SmallItems
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.SharpHighSNRCapacity
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.SmoothBranch
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.WeakContinuity
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.GlobalMonotonicity
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.IncomingAtomActual
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.MellinPlancherelActual
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.MellinDensityActual

/-!
# Noncoherent Rayleigh Channel: Support Monotonicity, Staircase Structure, and High-SNR Scaling

Top-level entry module collecting the Lean 4 formalization of every numbered theorem,
proposition, lemma, and corollary in `paper/noncoherent-rayleigh-support-monotonicity/main.tex`.

## Explicit Cited and Numerical Interfaces
- **`CitedOptimalLaw` (`CitedInputs.lean`):** Packages the cited Abou-Faycal–Trott–Shamai (2001)
  existence, finiteness, and zero-atom theorem for the optimal discrete input law of the
  noncoherent Rayleigh channel at each `P > 0` (together with `optimalAtZero_witness` verifying
  non-vacuity at `P = 0`). Uniqueness of the optimal law (`optimal_law_unique`) and `K*(P) ≥ 2`
  (`optimal_card_ge_two`) are proved in Lean from `FiniteRateInput` and strict concavity.
- **`CertifiedFirstTransition` (`CitedInputs.lean`):** Packages the interval-certified numerical
  values of Theorem 4 (`0.4578432399 < P₂ < 0.4578432400` and binary boundary contact solution,
  computed by the Krawczyk/Brouwer certificate script `code/first_transition.py`).

## Complete Paper-to-Lean Map
- **Proposition 1 (Regularity, bounds (7), and KKT reformulation):**
  - Part 1 (existence/finiteness/zero-atom): `CitedOptimalLaw` (`CitedInputs.lean`),
    uniqueness `optimal_law_unique` (`CapacityRegularity.lean`), `K*(P) ≥ 2` `optimal_card_ge_two`.
  - Part 2 (concavity, binding budget, continuous strictly decreasing `C'(P) > 0`, bounds (7)):
    `rayleighCapacity_mono`, `rayleighCapacity_concaveOn`, `rayleighCapacity_strictConcaveOn`,
    `rayleighCapacity_strictMonoOn`, `optimal_meanPower_eq`, `hasDerivAt_rayleighCapacity`,
    `deriv_rayleighCapacity_pos`, `deriv_rayleighCapacity_strictAntiOn`,
    `continuousOn_deriv_rayleighCapacity`, `rayleighCapacity_le_log_one_add_L`,
    `log_L_sub_h_le_rayleighCapacity` (`CapacityRegularity.lean`, `OptimalKKT.lean`).
  - Part 3 (KKT contact function `L ≥ 0` on `(0, 1]` with equality on support):
    `kkt_laplace_identity`, `optimal_contactLaplace_kkt` (`RegularityKKT.lean`, `OptimalKKT.lean`).
- **Lemma 1 (Exponential-polynomial and Laplace zero counts):**
  `expPoly_zero_count_le`, `expPoly_linIndep`, `laplace_zero_count_le` (`ZeroCount.lean`).
- **Theorem 1 (Exact contact characterization, multiplicity saturation, and sufficiency):**
  `contact_laplace_split`, `slowest_rate_le_multiplier`, `contact_laplace_small_rate_bound`
  (`Base.lean`); `contactTest_of_kkt`, `contact_saturation`, `contact_sufficiency_global_opt`
  (`ContactSaturation.lean`); full sufficiency for actual `C(P)` and `C'(P)`:
  `contact_sufficiency_actual` (`OptimalKKT.lean`).
- **Lemma 2 (Invertibility of the contact Jacobian and smooth local continuation):**
  `contDiffOn_contactLaplace` (`CompactContact.lean`);
  `contact_jacobian_injective` (`JacobianCrossing.lean`);
  `contact_smooth_continuation` and its pointwise corollary (`SmoothBranch.lean`).
- **Lemma 3 (Saturated eventual-sign propagation and exact zero count):**
  `saturated_eventual_sign` (`ZeroCount.lean`);
  `saturated_eventual_sign_exact` (`SmallItems.lean`).
- **Theorem 2 (Crossing-direction inequality `v_m < 1`):**
  `crossing_direction_lt_one` (`JacobianCrossing.lean`);
  unconditional form without extra branch hypothesis:
  `crossing_direction_lt_one_actual` (`SmoothBranch.lean`).
- **Theorem 3 (Global monotonicity, staircase structure, and incoming-atom asymptotics):**
  - Part 1 (global monotonicity, unit-jump dichotomy, staircase intervals):
    `tendsto_weak_optimal`, `tendsto_uniform_contactLaplace_derivs` (`WeakContinuity.lean`);
    `local_stability_contacts`, `hasLocalUnitJumpDichotomy_actual`, `theorem_3_part1_actual`
    (`GlobalMonotonicity.lean`); abstract staircase `global_monotonicity_staircase`
    (`MonotonicityStaircase.lean`).
  - Part 2 (incoming-atom asymptotics `p_{m+1} ~ c₁ s / |log s|`, `d₀ - δ = O(√b)`):
    `incoming_atom_d0_sub_delta_actual`, `theorem_3_part2_actual` (`IncomingAtomActual.lean`);
    abstract hinge lemmas `hinge_integral_val`, `hinge_integral_deriv`,
    `incoming_atom_asymptotics` (`MonotonicityStaircase.lean`).
- **Theorem 4 (First transition `0.4578432399 < P₂ < 0.4578432400`):**
  Numerically certified via `code/first_transition.py` and interfaced via `CertifiedFirstTransition`.
- **Corollary 1 (Exact binary regime and full integer staircase):**
  `tendsto_optCard_atTop`, `corollary_1_actual` (`GlobalMonotonicity.lean`);
  abstract staircase `exact_binary_regime_and_staircase` (`MonotonicityStaircase.lean`).
- **Proposition 2 (Strict monotonicity of weighted rate transforms):**
  `monotone_weighted_rate_transform` (`LogMeanSurvival.lean`);
  actual optimal-law specialization `monotone_weighted_rate_transform_actual` (`SmallItems.lean`).
- **Theorem 5 (Uniform `L²` survival-function approximation `≤ 4 c`):**
  `uniform_l2_survival_bound` (`LogMeanSurvival.lean`);
  actual optimal-law specialization (with `c ≤ 1`):
  `uniform_l2_survival_bound_actual` (`MellinPlancherelActual.lean`).
- **Theorem 6 (Local support density and `(1 / (4 π²)) log²(1 + P)` cardinality lower bound):**
  `inv_add_eq_mellin_integral`, `mellin_plancherel_identity`,
  `mellin_plancherel_energy_bound_actual` (`MellinPlancherelActual.lean`);
  `localized_fourier_test_bound_actual`, `theorem_6_actual` (`MellinDensityActual.lean`);
  abstract lemmas `local_support_density_lower_bound`, `atom_counting_density_step`,
  `cardinality_quadratic_log_lower_bound` (`MellinCardinality.lean`).
- **Theorem 7 (Sharpened high-SNR capacity expansion to `O(P^{-1/2})`):**
  `deriv_rayleighCapacity_tendsto_zero`, `existsUnique_power_of_multiplier`,
  `hasDerivAt_dualJOfLam`, `sharp_lam_T_bounds`, `theorem_7_capacity_expansion_actual`
  (`SharpHighSNRCapacity.lean`); abstract ODE lemmas `tail_bin_mass_bound`,
  `ode_exists_finite_limit`, `existsUnique_v_sub_log_v`,
  `sharpened_high_snr_capacity_expansion` (`HighSNRCapacity.lean`).
- **Appendix B (Technical Lemmas 4–6):**
  - Lemma 4: `integrable_abs_log_exp_rate`, `integral_abs_log_expChannelPdf_le`
    (`RegularityKKT.lean`); `recLogMean_mul_max_le`, `hasDerivAt_recLogMean_comp`,
    `recLogMean_deriv_ge_one`, `recLogMean_deriv_pos`, `prop2_boundary_tendsto_zero`,
    `thm5_fubini_majorant`, `thm5_boundary_tendsto_zero_zero`,
    `thm5_boundary_tendsto_zero_top` (`LogMeanSurvival.lean`).
  - Lemma 5: `log_one_add_le_two_sqrt`, `incoming_atom_perturbation_bound`
    (`MonotonicityStaircase.lean`); `incoming_atom_d0_sub_delta_actual` (`IncomingAtomActual.lean`).
  - Lemma 6: `cosh_shift_le`, `localized_fourier_test_bound` (`MellinCardinality.lean`);
    `localized_fourier_test_bound_actual` (`MellinDensityActual.lean`).
-/

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

run_cmd do
  for result in #[
      -- Base definitions and lemmas
      ``exponentialMixture, ``contactIntegrand, ``contactLaplace, ``eulerLogConstant,
      ``contact_laplace_split, ``slowest_rate_le_multiplier, ``contact_laplace_small_rate_bound,
      ``contact_integrand_dilation, ``contact_laplace_dilation, ``contact_laplace_deriv_dilation,
      -- Cited interfaces and non-vacuity
      ``optimalAtZero_witness, ``rayleighCapacity_eq_optimal, ``optimal_card_ge_two,
      ``eulerLogConstant_pos,
      -- Proposition 1 (Parts 2–3), capacity regularity, bounds (7), and KKT
      ``kkt_laplace_identity, ``finiteMutualInfo_le_log_B, ``integrable_abs_log_exp_rate,
      ``integral_abs_log_expChannelPdf_le, ``multiplier_unique_from_two_contacts,
      ``one_point_mutualInfo_zero, ``binary_mutualInfo_pos,
      ``outputPdfKL_nonneg, ``outputPdfKL_pos_of_ne, ``finiteMutualInfo_mix_eq,
      ``finiteMutualInfo_mix_ge, ``finiteMutualInfo_mix_gt, ``ordered_unique_of_outputPdf_eq,
      ``optimal_law_unique, ``rayleighCapacity_mono, ``rayleighCapacity_concaveOn,
      ``rayleighCapacity_le_log_one_add_L, ``log_L_sub_h_le_rayleighCapacity,
      ``rayleighCapacity_tendsto_atTop, ``rayleighCapacity_strictMonoOn,
      ``optimal_meanPower_eq, ``rayleighCapacity_strictConcaveOn,
      ``optimal_kkt_of_supporting_slope, ``capRightSlope_eq_capLeftSlope,
      ``hasDerivAt_rayleighCapacity, ``deriv_rayleighCapacity_eq, ``deriv_rayleighCapacity_pos,
      ``rayleighCapacity_le_tangent, ``rayleighCapacity_lt_tangent,
      ``deriv_rayleighCapacity_strictAntiOn, ``continuousOn_deriv_rayleighCapacity,
      ``optimal_contactLaplace_kkt,
      -- Lemma 1 and Lemma 3
      ``rolle_pos_zeros_with_mult, ``shiftDeriv_pos_zeros_with_mult,
      ``expPoly_zero_count_le, ``expPoly_linIndep,
      ``hasAtMostSignChanges_of_hasAtMostPosZeros, ``laplace_zero_count_le,
      ``saturated_eventual_sign, ``saturated_eventual_sign_exact,
      -- Theorem 1
      ``contactTest_of_kkt, ``contact_saturation, ``contact_sufficiency_global_opt,
      ``contact_sufficiency_actual,
      -- Lemma 2 and Theorem 2
      ``contact_jacobian_injective, ``crossing_direction_lt_one,
      ``hasStrictFDerivAt_paramLaplace, ``contact_smooth_branch,
      ``contDiffOn_contactLaplace, ``contact_smooth_continuation,
      ``crossing_direction_lt_one_actual,
      -- Weak continuity, Lemma 5, Theorem 3, and Corollary 1
      ``pinsker_pointwise, ``pinsker_outputPdf, ``outputPdfKL_optimal_le,
      ``tendsto_l1_outputPdf_optimal, ``tendsto_weak_optimal,
      ``tendsto_uniform_contactLaplace_derivs,
      ``local_stability_contacts, ``hasLocalUnitJumpDichotomy_actual,
      ``theorem_3_part1_actual, ``finiteMutualInfo_le_log_card,
      ``tendsto_optCard_atTop, ``corollary_1_actual,
      ``log_one_add_le_two_sqrt, ``incoming_atom_perturbation_bound,
      ``global_monotonicity_staircase, ``hinge_integral_val, ``hinge_integral_deriv,
      ``incoming_atom_asymptotics, ``exact_binary_regime_and_staircase,
      ``incoming_atom_d0_sub_delta_actual, ``theorem_3_part2_actual,
      -- Lemma 4 (log-mean), Proposition 2, and Theorem 5
      ``recLogMean_mul_max_le, ``hasDerivAt_recLogMean_comp,
      ``recLogMean_deriv_ge_one, ``recLogMean_deriv_pos,
      ``prop2_boundary_tendsto_zero, ``thm5_fubini_majorant,
      ``monotone_weighted_rate_transform, ``monotone_weighted_rate_transform_actual,
      ``thm5_boundary_tendsto_zero_zero, ``thm5_boundary_tendsto_zero_top,
      ``uniform_l2_survival_bound, ``uniform_l2_survival_bound_actual,
      -- Mellin–Plancherel, Lemma 6, and Theorem 6
      ``inv_add_eq_mellin_integral, ``mellin_plancherel_identity,
      ``mellin_plancherel_energy_bound_actual,
      ``cosh_shift_le, ``localized_fourier_test_bound, ``localized_fourier_test_bound_actual,
      ``local_support_density_lower_bound, ``atom_counting_density_step,
      ``cardinality_quadratic_log_lower_bound, ``theorem_6_actual,
      -- Theorem 7
      ``deriv_rayleighCapacity_tendsto_zero, ``existsUnique_power_of_multiplier,
      ``hasDerivAt_dualJOfLam, ``sharp_lam_T_bounds, ``theorem_7_capacity_expansion_actual,
      ``tail_bin_mass_bound, ``ode_exists_finite_limit, ``existsUnique_v_sub_log_v,
      ``sharpened_high_snr_capacity_expansion] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
