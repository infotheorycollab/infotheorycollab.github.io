import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.BayesFunctional
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.ChannelRisk
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CitedInputs
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CondEnt
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CondMin
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CondOpt
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CondSym
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.ConverseMain
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CountMoments
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CovZ
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CritMain
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CritScore
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CritUpper
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.DiagBalance
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.Experiment
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.ExperimentProduct
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.FaceReduction
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.FiniteExp
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.FourCounter
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.FourMain
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.FourSymbol
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussLaw
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussModel
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussTri
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussV
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussianRisk
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GeneralizedKL
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GlobalBounds
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.KrrValue
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LargeEFinal
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LargeEOptimality
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LargeEStability
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.Layers
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LdpLimit
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LowerFinite
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LowerMain
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.Minimax
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.MinimaxMain
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.PaperForms
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.PoiScalar
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.PriorG
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.RRChan
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiBayes
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiDensity
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiMoment
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiMomentLimit
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiPointwise
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiTwoSided
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.Semiconvex
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SimLower
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SlopeLimit
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SmoothRule
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SoftRule
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SsLimit
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.StabilityMain
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.StairLimit
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.Staircase
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SymDominance
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SymmetricGeometry
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.TangentCone
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.TernaryAndVertex
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.TernaryFinal
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.UpperCond
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.UpperCore
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.UpperGauss
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.UpperMain
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.UpperNet
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.UpperPoisson
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.VPprops
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.Vanish
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.VanishMain
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.VaryingPrivacy
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.VertexFisher
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.VertexId
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.WeakLimit
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.WeakLower
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.WeakMain

/-!
# Sharp Asymptotic Minimax KL Risk Under Local Differential Privacy

Entry module for the formalization of `paper/ldp-minimax-kl-sharp/main.tex`.  Risks are finite-sample minimax risks
over all estimators into the open simplex (`minimaxRisk`), `V` is the Gaussian minimax value over all measurable
positive rules (`gaussV`, `VR`), `g_d` is `gR`, `C(Q)` is `Cgauss` (`CU` on the staircase polytope), and `V_P` is `VP`.

| Printed result | Theorem |
|---|---|
| Lemma 1 | `lemma_one` |
| Lemma 2 | `bernoulliRefinement_mem`, `_garbling`, `refine2_risk`, `_fisher_dpi`, `_equivariant`, `_t_zero_iff`, `isSplitKRR_iff` |
| Theorem 1 | `theorem_one_part1`, `theorem_one_part2`, `binary_closed_form` |
| Lemma 3 | `CU_kRR` |
| Lemma 4 | `gR_diag_balance` |
| Theorem 2 | `ternary_unrestricted`, `ternary_symmetric` |
| Lemma 5 | `gR_semiconvex` |
| Theorem 3 | `stability`, `large_E_optimality`, `exact_slope` |
| Proposition 1 | `prop1_sandwich`, `prop1_ratio`, `prop1_exclusion` |
| Theorem 4 | `symmetric_face_reduction`, `symmetric_adjacent_dominance`, `four_symbol_reduction`, `vertex_dominance_fails` |
| Proposition 2 | `conditional_symmetrization`, `conditional_ternary`, `conditional_quaternary` |
| Theorem 5 | `weak_privacy_part1` (given `BinomialKLUpper`), `weak_privacy_part2`, `_part3`, `_part4` |
| Theorem 6 | `critical_scale` (given `GaussianMIDerivatives`), `vanishing_uniform`, `vanishing_values`, `vanishing_attain_iff`, `membership_mechanism` (given `GaussianMIDerivatives`) |

Two published theorems are explicit hypotheses, stated in `CitedInputs`: the sharp binomial KL estimation bound
(`BinomialKLUpper`, used only for `V_P(0) <= 1/2`) and the gradient and Hessian of mutual information in the matrix
signal-to-noise ratio (`GaussianMIDerivatives`).  The quasi-convexity premise of Proposition 2 is a printed hypothesis.
-/

open Lean InfoTheory.PaperProofs.LdpMinimaxKlSharp in
run_cmd do
  let results : List Name := [
    -- Results as printed
    ``lemma_one, ``refine2_risk, ``isSplitKRR_iff,
    ``theorem_one_part1, ``theorem_one_part2, ``fixed_channel_limit, ``Cgauss_pos, ``CU_lsc, ``CU_continuousAt,
    ``ldp_limit, ``ss_limit, ``Cstar_attained, ``CstarSS_attained, ``binary_closed_form,
    ``rrRisk_eq, ``Cgauss_rrCh,
    ``CU_kRR, ``gR_diag_balance, ``diagBalanceProp_gaussModel, ``ternary_unrestricted, ``ternary_symmetric,
    ``gR_semiconvex, ``semiconvexProp_gaussModel, ``stability, ``large_E_optimality, ``splitKRR_risk_le, ``exact_slope,
    ``prop1_sandwich, ``prop1_ratio, ``prop1_exclusion,
    ``symmetric_face_reduction, ``symmetric_adjacent_dominance, ``four_symbol_reduction, ``vertex_dominance_fails,
    ``conditional_symmetrization, ``conditional_ternary, ``conditional_quaternary,
    ``weak_privacy_part1, ``weak_privacy_part2, ``weak_privacy_part3, ``weak_privacy_part4,
    ``critical_scale, ``HJ_eq, ``vanishing_uniform, ``vanishing_values, ``vanishing_attain_iff, ``membership_mechanism,
    ``binomialKL_instance_zero, ``binomialKL_instance_one, ``gaussianMI_instance_one,
    -- GeneralizedKL
    ``phi_nonneg, ``phi_homog, ``phi_convex_v, ``phi_le_quad, ``phi_le_abs_log,
    ``klNat_normalization_eq, ``klNat_normalization_le, ``two_point_phi_ge, ``two_point_phi_eq_half,
    ``eighth_lt_log_two_div_four, ``clipped_max_one_sq_le, ``phi_clip_upper_le, ``phi_clip_lower_le,
    -- Staircase (Lemma 2 + Theorem 1(2) polytopes)
    ``staircaseChannel_isEpsLDP, ``sum_layerWeight_eq_one,
    ``bernoulliRefinement_mem, ``bernoulliRefinement_garbling,
    ``bernoulliRefinement_klNat_risk_le, ``bernoulliRefinement_fisher_dpi,
    ``bernoulliRefinement_equivariant, ``bernoulliRefinement_t_zero_iff,
    ``staircasePolytope_isCompact, ``singleLayerFace_isCompact,
    ``singleLayerFace_iff_rationalPolytope,
    -- GaussianRisk (Lemma 1 & Lemma 5 constants + A_0)
    ``GaussianRiskModel.g_one_eq, ``semiconvex_fourth_moment_bound, ``semiconvex_sqrt_60_lt_8,
    ``semiconvex_const_192, ``semiconvex_const_13, ``semiconvex_const_130, ``semiconvex_const_1600,
    ``A0_inv_eq, ``A0_posDef, ``kRRStaircase_mem, ``kRRStaircase_vertexPrecision,
    -- TernaryAndVertex (Theorem 1(3), Lemma 3, Theorem 2)
    ``k2_exact_constant, ``Q1_vertex_dominance_poly, ``Q1_vertex_dominance,
    ``k3_balanced_le_A0, ``k3_unrestricted_optimality, ``k3_symmetric_le_A0,
    -- LargeEOptimality & LargeEStability (Theorem 3 & Proposition 1)
    ``quad_expansion_I_plus_K, ``layerScore_le_F2, ``layerScore_F2_lt_F1, ``eta_ge_inv_3d,
    ``avg_vertex_trace_eq, ``prop1_eta_gt_rho_div, ``global_upper_bound_Q1,
    ``secant_lower_bound, ``avg_g_ge_jensen_trace, ``large_t_ratio_lower_bound,
    ``large_E_case2_factor, ``large_E_case1_bracket,
    -- SymmetricGeometry (Theorem 4 & Proposition 2)
    ``Minv_variational_le, ``Minv_operator_concave, ``symVertexEig_reflection,
    ``psi_second_deriv_neg, ``k4_vertex_dominance_le_4, ``k4_tmax_eq,
    ``k4_vertex_dominance_gt_4, ``k4_Q2_E38_counterexample,
    ``schur_variational_le, ``quasiConvex_finset_sum,
    -- VaryingPrivacy (Theorems 5 & 6)
    ``binarySimKernel0_nonneg, ``binarySimKernel1_nonneg, ``binarySimKernel0_sum_one,
    ``binarySimKernel1_sum_one, ``binarySimKernel_marginal, ``weakPrivacy_Q1_sum_bound,
    ``critical_indicator_proj_norm_sq, ``critical_proj_norm_sq_le_Mk,
    ``binary_entropy_ge_impurity, ``shannon_entropy_ge_impurity, ``vanishing_hessian_lower_bound
  ]
  for result in results do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
