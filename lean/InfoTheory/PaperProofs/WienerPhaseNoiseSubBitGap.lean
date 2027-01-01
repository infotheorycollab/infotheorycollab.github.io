import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.ToricCoordinates
import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.RadialLaplace
import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.Defs
import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.EndpointClosure
import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.AnalyticCore
import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.PsiCore
import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.RayleighAndPolar
import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.CitedInputs
import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.PrelimAndToric
import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.ScoreAndLaplace
import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.ConverseAndMixture
import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.GapAndBlock

/-!
# Capacity of the Discrete-Time Wiener Phase-Noise Channel to Within 0.900 Bits

Entry module for the concrete channel model and the conditional Lean 4 derivations
for `paper/wiener-phase-noise-sub-bit-gap/main.tex`:

- **Lemma 1** (`lem:prelim`, Existence, symmetrization, and one-step genie):
  `lemma1_prelim`.
- **Lemma 2** (`lem:bayes-fisher`, Circular Bayes–Fisher update and circular Stam):
  `lemma2_bayes_fisher_update`, `lemma2_circular_stam_alg`.
- **Theorem 1** (`thm:riccati`, Toric Riccati–De Bruijn multi-letter lower bounds):
  `Fstar_fixed_point`, `riccati_recursion_le_Fstar`, `harmonic_Fstar_eq`,
  `hasDerivAt_phiRic`, `phiRic_le_sqrt_half`, `theorem1_riccati`.
- **Corollary 1** (`cor:hi-snr`, High-SNR behavior of Toric Riccati–De Bruijn bounds):
  `tendsto_phiRic_sub_half_log_two`, `c0_numeric_bounds`, `corollary1_hi_snr`.
- **Proposition 1** (`prop:score`, Score-projected MMSE lower bounds & circular comparison):
  `schur_complement_identity`, `proposition1a_score_projection`,
  `proposition1b_uniform_phase`, `proposition1c_circular_comparison`.
- **Lemma 3** (`lem:laplace`, Laplace endpoint principle, shifted geometric mean, sharp `erfcx`):
  `lemma3a_laplace_endpoint`, `lemma3b_shifted_geom_mean`, `lemma3c_erfcx_sharp`.
- **Theorem 2** (`thm:converse`, Elementary three-branch score-duality converse `U_sharp`):
  `wt_22_ge_wmin`, `wt_u_ge_wmin`, `theorem2_converse`.
- **Theorem 3** (`thm:mixture`, Asymptotically exact two-component mixture duality):
  `theorem3_mixture`.
- **Theorem 4** (`thm:gap`, Certified sub-`0.900`-bit uniform constant gap):
  `mobius_perspective_endpoint`, `harmonic_sum_concave`, `J_penalized_bound`,
  `exp_neg_ge_pade`, `EJ_PX_sub_half_B_le`, `theorem4_gap`.
- **Lemma 4** (`lem:phase-comp`, Phase-information comparison):
  `lemma4_phase_comp`.
- **Theorem 5** (`thm:block`, Parameter-uniform `O((ln m)/m)` block-genie approximation):
  `Ein1_le_29_36`, `theorem5_block`.
- **Proposition 2** (`prop:computable`, Effective computability of `G_m(P, t)` and `C(P, t)`):
  `proposition2_computable`.

The remaining channel-level obligations and outward-rounded numerical enclosures
(`paper/wiener-phase-noise-sub-bit-gap/code/verify_wiener_phase_audit.py`) appear as
explicit hypotheses in `CitedInputs.lean`. The paper-to-Lean map records their scope.
-/

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap

open Lean in
run_cmd do
  for result in #[
      -- Sanity & constants
      ``c0_pos,
      ``k_erfcx_pos,
      ``B_awgn_pos,
      ``a_param_gt_0571,
      ``b_param_pos,
      ``b_param_lt_a_param,
      -- Analytic core & concrete `E_1`, `ℓ_b(0)`, `Ψ`, `c_3` monotonicity, Rayleigh integration
      ``E1_fun_pos,
      ``E1_fun_le_exp_div,
      ``hasDerivAt_E1_fun,
      ``exp_mul_E1_fun_eq_integral,
      ``hasDerivAt_exp_mul_E1_fun_and_neg,
      ``ell_b_zero_fun_eq,
      ``hasDerivAt_ell_b_zero_fun,
      ``c3_param_antitoneOn,
      ``psiAvg_le_inv_sqrt,
      ``psiAvg_lt_inv,
      ``Psi_fun_le_phiRic,
      ``Psi_fun_sub_half_log_strictAnti,
      ``Psi_fun_sub_half_log_bddBelow,
      ``EJ_PX_fun_le_penalized,
      ``EndpointClosure.shift_mono,
      ``EndpointClosure.endpoint,
      ``EndpointClosure.block,
      -- Concrete laws and endpoint information
      ``ChannelModel.model,
      ``ChannelModel.measurable_output,
      ``ChannelModel.blockLaw_map_fst,
      ``ChannelModel.radial_laplace,
      ``ChannelModel.J_mu_zero,
      ``ChannelModel.J_zero,
      ``ChannelModel.Kt_zero,
      ``ChannelModel.model_J_zero,
      ``ChannelModel.model_Kt_zero,
      ``ToricCoordinates.shear_measurePreserving,
      ``ToricCoordinates.uniformAngle_map_torus,
      ``ToricCoordinates.shift_preserves_product,
      ``ToricCoordinates.increment_law_convolution,
      ``ToricCoordinates.wrappedNoise_conv,
      ``ToricCoordinates.periodic_log_mul_second_derivative,
      ``ToricCoordinates.vonMises_score_second_moment,
      -- Finite-block heat integration, conditional on the entropy and cut identities
      ``ToricBlockHeat.psi,
      ``ToricBlockHeat.phi,
      ``ToricBlockHeat.split_psi,
      ``ToricBlockHeat.split_phi,
      -- Lemma 1 (including Fekete existence)
      ``C_cap_eq_lim,
      ``IGauss_eq_lim,
      ``lemma1_prelim,
      -- Lemma 2
      ``lemma2_bayes_fisher_update,
      ``lemma2_circular_stam_alg,
      -- Theorem 1
      ``Fstar_fixed_point,
      ``riccati_recursion_le_Fstar,
      ``harmonic_Fstar_eq,
      ``phiRic_zero,
      ``hasDerivAt_phiRic,
      ``phiRic_le_sqrt_half,
      ``theorem1_riccati,
      -- Corollary 1
      ``tendsto_phiRic_sub_half_log_two,
      ``c0_numeric_bounds,
      ``corollary1_hi_snr,
      -- Lemma 3
      ``erfc_zero,
      ``erfc_pos,
      ``hasDerivAt_erfc,
      ``tendsto_erfc_atTop,
      ``lemma3c_erfcx_sharp,
      ``lemma3a_laplace_endpoint,
      ``lemma3b_shifted_geom_mean,
      -- Proposition 1
      ``schur_complement_identity,
      ``proposition1a_score_projection,
      ``proposition1b_uniform_phase,
      ``proposition1c_circular_comparison,
      -- Theorem 2
      ``wt_22_ge_wmin,
      ``wt_u_ge_wmin,
      ``theorem2_converse,
      -- Theorem 3
      ``theorem3_mixture,
      -- Theorem 4 & Corollary 2
      ``mobius_perspective_endpoint,
      ``harmonic_sum_concave,
      ``J_penalized_bound,
      ``exp_neg_ge_pade,
      ``EJ_PX_sub_half_B_le,
      ``theorem4_gap,
      ``t_mid_gt_three_tenths,
      ``corollary2_half_bit,
      -- Lemma 4
      ``lemma4_phase_comp,
      -- Theorem 5
      ``Ein1_le_29_36,
      ``theorem5_block,
      -- Proposition 2
      ``proposition2_computable] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
