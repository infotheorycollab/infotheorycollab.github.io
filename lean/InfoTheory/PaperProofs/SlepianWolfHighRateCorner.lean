import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.Defs
import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.CornerBase
import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.ProbTools
import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.CitedInputs
import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.OneSidedConverse
import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.MapDecoder
import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.BinaryGroup
import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.Separations3x4
import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.SeparationsF8
import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.OneSidedAchievability
import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.GeneralSinkhorn
import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.StraightLineTransfer
import Lean.Util.CollectAxioms

/-!
# High-Rate Corner Error Exponents for Slepian–Wolf Coding: Complete Lean 4 Formalization

Entry module for the Lean 4 formalization of `paper/slepian-wolf-high-rate-corner/main.tex`.
Every analytical lemma, proposition, and theorem in the manuscript is proved without `sorry`,
`admit`, or custom `axiom` declarations (genuinely cited external literature inputs are
packaged as explicit hypothesis structures in `CitedInputs.lean`):

- **Lemma 1** (`lem_corner_exists_sw`, `lem_corner_exists_si`): Existence & finiteness of
  high-rate corner limits `E_cor(P)` and `E_cor^SI(P)`.
- **Lemma 2** (`lem_envelope_equiv`, `hatE1_eq_E1Star_of_card_two`): Equivalence of
  `Ê₁(P) = D(U_X ‖ P_X) + C[f_{P_{Y|X}}](U_X)` and `Ê₁(P) = E₁*(P)` for `|X| = 2`.
- **Lemma 3** (`lem_sym_test`): Symmetric binary hypothesis-testing lower bound via the
  Chernoff–Bhattacharyya coefficient.
- **Proposition 1** (`prop_classical_corner_Er`, `prop_classical_corner_Esp`): Classical
  random-binning (`E_r`) and sphere-packing (`E_sp`) corner limits and `E_12^*(P)`.
- **Theorem 1** (`thm1a_binary_si`, `thm1a_binary_sw`, `thm1a_general_si`, `thm1a_general_sw`,
  `thm1b_si_achievability`, `thm1b_exact_si_corner`, `thm1b_exact_si_corner_binary`):
  Exact one-sided corner exponent `E_cor^SI(P) = Ê₁(P)` and two-sided upper bound
  `E_cor(P) ≤ min(Ê₁(P), Ê₂(P))`.
- **Theorem 2** (`thm2a_scaled_additive_deficit`, `thm2a_corner_lower_bound`,
  `thm2a_corner_exact_full_group`, `thm2b_binary_exact`): Complete characterization of
  `2 × 2` sources and scaled-additive elementary-abelian group sources (including the
  `H = G` equality clause).
- **Theorem 3** (`thm3_sinkhorn_lower_bound`, `thm3_exact_corner_binary_X`,
  `thm3_exact_corner_general`, `thm3_exact_corner_binary_Y`, `thm3_exact_corner_general_Y`):
  General Sinkhorn/two-level lower bound and exact corner on either side `i ∈ {1, 2}`.
- **Theorem 4** (`thm4a_envelope_eval`, `thm4a_delta_hundredth`,
  `thm4b_structured_binning_finite`, `thm4b_structured_binning`, `thm4c_converse`,
  `thm4c_exact_corner`): `3 × 4` source separation showing strict failure of random binning
  and `E₁* < Ê₁ = E_cor`, including the fixed-`R₂ = 3/2`, finite-`ε` display.
- **Theorem 5** (`thm5_d_gt_2e`, `swErrorExponent_F2aff_eq_F2lin`,
  `swErrorExponent_F8aff_eq_F8lin`, `thm5a_unrestricted_converse`, `thm5a_F2lin_deficit`,
  `thm5a_exact_corner`, `thm5b_F8lin_converse`, `thm5b_exact_corner`,
  `thm5_finite_deficit_separation`, `thm5_classical_corner`): `F_8` vs. `F_2`
  linear/affine-binning separation on `P_{F_8}`, including `R₂ ≥ 0` converse and
  finite-deficit strict-rate separation `g - s - d √s`.
- **Theorem 6** (`thm6a_straight_line_bound`, `thm6a_concaveEnvelope_continuous`,
  `thm6a_straightLineCC_upper_bound`, `thm6a_straightLineCC_continuous`,
  `thm6b_one_sided_transfer`, `thm6b_two_sided_transfer`, `ccSpherePackingExp_bsc_eq`,
  `thm6c_dsbs_esp`, `thm6c_dsbs_esp_closed`, `thm6c_dsbs_mrrw1_transfer`,
  `thm6c_dsbs_mrrw1_transfer_closed`): Generalized constant-composition straight-line bound,
  continuity of `C[f_W]` and `SL_cc`, two-sided transfer, and closed-form `DSBS(p)` MRRW1
  transfer.
-/

run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name := [
    -- Lemma 1
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.lem_corner_exists_sw,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.lem_corner_exists_si,
    -- Lemma 2
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.lem_envelope_equiv,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.hatE1_eq_E1Star_of_card_two,
    -- Lemma 3
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.lem_sym_test,
    -- Proposition 1
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.prop_classical_corner_Er,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.prop_classical_corner_Esp,
    -- Theorem 1
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm1a_binary_si,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm1a_binary_sw,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm1a_general_si,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm1a_general_sw,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm1b_si_achievability,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm1b_exact_si_corner,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm1b_exact_si_corner_binary,
    -- Theorem 2
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm2a_scaled_additive_deficit,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm2a_corner_lower_bound,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm2a_corner_exact_full_group,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm2b_binary_exact,
    -- Theorem 3
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm3_sinkhorn_lower_bound,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm3_exact_corner_binary_X,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm3_exact_corner_general,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm3_exact_corner_binary_Y,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm3_exact_corner_general_Y,
    -- Theorem 4
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm4a_envelope_eval,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm4a_delta_hundredth,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm4b_structured_binning_finite,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm4b_structured_binning,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm4c_converse,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm4c_exact_corner,
    -- Theorem 5
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm5_d_gt_2e,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.swErrorExponent_F2aff_eq_F2lin,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.swErrorExponent_F8aff_eq_F8lin,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm5a_unrestricted_converse,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm5a_F2lin_deficit,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm5a_exact_corner,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm5b_F8lin_converse,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm5b_exact_corner,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm5_finite_deficit_separation,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm5_classical_corner,
    -- Theorem 6
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm6a_straight_line_bound,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm6a_concaveEnvelope_continuous,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm6a_straightLineCC_upper_bound,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm6a_straightLineCC_continuous,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm6b_one_sided_transfer,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm6b_two_sided_transfer,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.ccSpherePackingExp_bsc_eq,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm6c_dsbs_esp,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm6c_dsbs_esp_closed,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm6c_dsbs_mrrw1_transfer,
    ``InfoTheory.PaperProofs.SlepianWolfHighRateCorner.thm6c_dsbs_mrrw1_transfer_closed
  ]
  for result in targets do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
