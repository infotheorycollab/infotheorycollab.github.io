import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Defs
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Majorization
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.TrialCert
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.L2Helpers
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.ConvCont
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Fourier
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.StrictMonotonicity
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.EulerLagrange
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Compactness
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Attainment
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Imbalance
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Localization
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.SpectralAndQuad
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.EqualScales
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.MainTheorems
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.ImbalanceCaps
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.ImbalanceBoxes
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Burchard
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Iteration
import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Assembly

/-!
# Verified Theorems for the Order-Two Rényi Entropy Power Inequality on the Line

Entry module wiring all verified declarations for `renyi-epi-order-two-line`
and enforcing the standard-axiom guard (`propext`, `Classical.choice`, `Quot.sound` only).
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

run_cmd do
  for result in #[
      -- Core definitions & Young's inequality (eq. (3))
      ``Phi_ge_max_sq_div,
      ``half_le_max_sq_div,
      -- Continuity and vanishing at infinity of L² convolutions
      ``continuous_conv_of_hasFiniteL2,
      ``conv_vanishes_at_infty,
      -- Compactness toolkit (Helly, Young (4/3,4/3;2), Fatou, tent witness)
      ``cStar_lt_one,
      ``jConst_ge_tent,
      ``domEnv_rpow_integrable,
      ``young_four_thirds_l2,
      ``helly_symmDecr_subseq,
      -- Lemma 1 (Rearrangement and attainment)
      ``lemma1_a_rearrangement,
      ``symmDecr_domination,
      ``lemma1_b_mass_restoration,
      ``lemma1_c_mass_restoration,
      ``attains_cStar_of_riesz,
      ``attains_jConst_of_riesz,
      ``lemma1_b_attainment,
      ``lemma1_c_attainment,
      -- Lemma 2 (Euler–Lagrange equations and compact support)
      ``lemma2_a_EL,
      ``lemma2_b_EL,
      -- Lemma 3 (Strict monotonicity of convolutions)
      ``lemma3_conv_strict_decr,
      ``lemma3_tripleConv_strict_decr,
      -- Lemma 5 (Cosine Fourier coefficients and periodization bounds)
      ``lemma5_a_zero,
      ``lemma5_a_parseval,
      ``lemma5_b_bound,
      ``lemma5_c_conv_parseval,
      ``lemma5_d_summable,
      ``lemma5_d_pointwise,
      -- Lemma 6 (Majorization)
      ``lemma6_majorization,
      ``twoTerm_majorant_valid,
      -- Lemma 7 (Trial density certificate consequence)
      ``trial_phi_lt,
      -- Lemma 8 & Appendix A (Bounded imbalance)
      ``appendixA_step1_ratio_le,
      ``appendixA_step2_numeric_bounds,
      ``appendixA_step3_unit_cap,
      ``appendixA_step4_deletion_bound,
      ``appendixA_step6_complete_square,
      ``appendixA_step7_box_exclusion,
      ``lemma8_imbalance,
      -- Lemma 9 (Localization)
      ``lemma9_core,
      ``lemma9_local_pair,
      ``lemma9_local_iid,
      -- Lemma 10 (Spectral bound)
      ``lemma10_spectral,
      -- Lemma 11 (Local quadratic bound)
      ``lemma11_vh_bound,
      ``lemma11_uh_bound,
      ``lemma11_quad_v,
      ``lemma11_quad_u,
      -- Proposition 1 (The i.i.d. maximizer)
      ``prop1_iid_bounds,
      ``prop1_iid_unique,
      -- Lemma 12 (Dilation test)
      ``hasDerivAt_m_q,
      ``lemma12_a,
      ``lemma12_b,
      ``lemma12_c,
      -- Proposition 2 (Equal scales)
      ``prop2_equal_scales,
      -- Theorems 1, 2, 3
      ``theorem1_main,
      ``theorem2_value_bounds,
      ``theorem3_a_threshold_and_maximizer,
      ``theorem3_bc_one_step_contraction,
      ``theorem3_c_local_uniqueness,
      -- Handover Item 1: Unit-period cap & finite box certificate → imbalance exclusion
      ``B_unit_pos,
      ``integral_psi_unit,
      ``l2Sq_psi_unit,
      ``cosCoeff_P_unit_one,
      ``cosCoeff_P_unit_two,
      ``parseval_even_zero_mean_unit,
      ``appendixA_step2_supports,
      ``appendixA_step5_two_term,
      ``appendixA_box_excludes,
      ``imbalanceBoxCover_of_certificate,
      ``lemma8_imbalance_cert,
      -- Handover Item 2: Set-level Burchard → function-level equality
      ``tripleSetI_congr_ae,
      ``tripleSetI_le_rearr,
      ``burchardEquality_of_set,
      -- Handover Item 3: Complete iteration operator, fixed point, n-step & limit
      ``iterPsi_fixed_point,
      ``abs_J_sub_le,
      ``theorem3_b_n_step_and_limit,
      ``theorem3_b_from_trial,
      -- Handover Items 1–4: Complete assembled main theorems
      ``theorem1_complete,
      ``theorem2_complete,
      ``theorem3_complete] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "non-standard axioms in {result}: {extra}"

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
