import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.KlTail
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Exponents
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Floor
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.HalfCollapse
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.SDPC
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Universal
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.SDPCFull
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.EQHash
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.SpectralCor

/-! Entry module for the manuscript `communication-direct-product-duality`.

Formalized so far (see the paper-to-Lean ledger):
* Lemma 1 (separator identity and conditional submodularity): `sep_id`, `sep_submod`.
* Theorem 1, Part 1 (finite-`k` converse): `pk_le` (`p_k(C) ≤ 2^{-k E_f(C/k)}`), `converse_log`
  (`-(1/k) log₂ p_k(C) ≥ E_f(C/k)`), `converse_floor` (`-(1/k) log₂ p_k(⌊kr⌋) ≥ E_f(r)`),
  `pk_le_rate`, `pk_pos`; its steps `entropic_converse` (single-letterization),
  `info_le_log_inv` (`I(S; X^k Y^k) ≤ log₂ 1/p`), `protocol_converse` (protocol to joint law).
* Theorem 2, Part 2: `phiMu_half_collapse`, `phi_half_collapse` (`eq:half-collapse`),
  `phiMu_half_both`, `phi_half_both` (`eq:half-both-exact`, with `sup`), `AuxSeq.half_collapse`.
* Theorem 2, Part 3: `AuxSeq.conservation` (`eq:conservation`), `AuxSeq.corr_creation`
  (`eq:corr-creation`).
* Theorem 2, Part 1: `costRegion_convex` (slot-split convexity of `R_μ`, via `slotSplit_L_le`,
  `slotSplit_U_le`), `fenchel_mu` and `fenchel_dual` (`eq:fenchel-dual`, the minimax step is the
  elementary `minimax_1d`), `Phi_mono`, `Phi_zero`, `Phi_nonneg`, `Phi_le_one`, `Ef_antitone`,
  `Ef_lipschitz`, `Ef_convex`, `Ef_zero_eq_Phi_one`, `Ef_zero_eq`, `Ef_zero_bob_of_dep`,
  `Ef_zero_bob_of_indep`, `Ef_zero_both_of_nonconst`, `Ef_zero_both_of_const`,
  `Ef_eq_zero_of_ge`, `r0_formula` (`eq:r0-formula` and `r_0 ≤ log|𝒳| + log|𝒴|`).
* Theorem 3, the directions not using achievability: `scalar_of_constrained` ((4) ⇒ (5)),
  `constrained_of_scalar` ((5) ⇒ (4)), `sdpc_of_constrained`, `sdpc_of_scalar`.
* Theorem 4, Parts 1-3: `xor_bob`, `xor_phi_half`, `xor_both`, `and_bob`, `and_phi_half`,
  `and_muStar_attains`, `and_both_bracket`, `and_rate_one`, `and_r0_ge`, `universal_phi_half`,
  `universal_exponent`.
* Lemma 3 (constant-free KL tail): `kl_tail`.
* Corollary 1, real-variable steps: `add_sqrt_le_Gfun` (the variational description of `G`),
  `chi_Gfun`, `chi_le_of_le`, `chi_lipschitz`, `chi_inversion`; Table 2 entries `table2_*`.
* Theorem 4, Part 2, explicit objective: `and_half_objective_le`, `and_half_objective_attained`.

* Lemma 2 (random-ordering color hashing): `color_hash`, `color_hash'`.
* Theorem 1, Part 2 (achievability and the exact exponent `eq:exact-exponent`): `achievability`,
  `exact_exponent`; steps `typeProt_exists` (per-type protocol), `exists_tau` (cell-wise rounding),
  `PC_obj` (continuity of `max{L, U - r}` in the joint law), `poly_le_exp`. These take the cited
  Csiszár–Körner Lemma 2.5 as the hypothesis `CKShellBound` (`CitedInputs.lean`, non-vacuity
  instance `ckShellBound_unit`).
* Theorem 3, directions (1)/(2) ⇒ (4)/(5): `constrained_of_sdpc`, `scalar_of_sdpc`, and the
  per-convention equivalence `sdpc_tfae` (also with `CKShellBound`).
* Theorem 4, Part 4 (EQ hashing): `Ef_eq_bob_le`, `Ef_eq_both_le`, `Ef_eq_bob_interp`,
  `Ef_EQn_bounds`.
* Theorem 5 (spectral–dyadic master inequality): `spectral_dyadic` (with `sigmaMu`,
  `spectral_bilinear_le`, `two_mul_le_binaryEntropy`, `per_v_spectral_bound`).
* Corollary 1 (explicit spectral exponent bounds and Inner Product `IP_n`):
  Part 1 `spectral_implicit`, Part 2 `spectral_nonasymp` and `spectral_nonasymp_floor`,
  Part 3 `ip_spectral_norm`, `ip_neff`, `ip_bracket`, `ip_bracket_floor`.

Not formalized: Remark `rem:conventions` (cross-convention transfer involving the `Announced`
convention, which is not in the model), Remark `rem:threshold`, and Remark `rem:char-expansion`
(all labelled remarks).
-/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

run_cmd do
  for result in #[``kl_tail, ``add_sqrt_le_Gfun, ``Gfun_nonneg, ``chi_Gfun, ``chi_nonneg,
      ``chi_le_of_le, ``chi_monotoneOn, ``chi_lipschitz, ``chi_le_self, ``chi_inversion,
      ``table2_alpha0, ``table2_alpha025, ``table2_alpha05, ``table2_alpha075, ``table2_alpha09,
      ``slice_entropy_le, ``and_half_objective_le, ``and_half_objective_attained,
      ``sep_id, ``sep_submod, ``entropic_converse, ``info_le_log_inv, ``protocol_converse,
      ``pk_le, ``pk_pos, ``converse_log, ``pk_le_rate, ``converse_floor,
      ``AuxSeq.conservation, ``AuxSeq.corr_creation,
      ``AuxSeq.half_collapse, ``phiMu_half_collapse, ``phi_half_collapse, ``phiMu_half_both,
      ``phi_half_both,
      ``costRegion_convex, ``AuxSeq.slotSplit_L_le, ``AuxSeq.slotSplit_U_le, ``minimax_1d,
      ``fenchel_mu, ``fenchel_dual, ``fenchel_dual_exists, ``Phi_mono, ``Phi_zero, ``Phi_nonneg,
      ``Phi_le_one, ``Ef_nonneg, ``Ef_le_one, ``Ef_antitone, ``Ef_lipschitz, ``Ef_convex,
      ``Ef_zero_eq_Phi_one, ``Ef_zero_eq, ``Ef_zero_bob_of_dep, ``Ef_zero_bob_of_indep,
      ``Ef_zero_both_of_nonconst, ``Ef_zero_both_of_const, ``Ef_eq_zero_of_ge, ``r0_formula,
      ``scalar_of_constrained, ``constrained_of_scalar, ``sdpc_of_constrained, ``sdpc_of_scalar,
      ``xor_bob, ``xor_phi_half, ``xor_both, ``and_bob, ``and_phi_half, ``and_muStar_attains,
      ``and_both_bracket, ``log2_phi_gt_half, ``and_rate_one, ``and_r0_ge, ``universal_phi_half,
      ``universal_exponent, ``color_hash, ``color_hash', ``ckShellBound_unit, ``typeProt_exists,
      ``exists_tau, ``PC_obj, ``poly_le_exp, ``achievability, ``exact_exponent, ``Ef_ge_of_pk,
      ``constrained_of_sdpc, ``scalar_of_sdpc, ``sdpc_tfae, ``Ef_eq_bob_le, ``Ef_eq_both_le,
      ``Ef_eq_bob_interp, ``Ef_EQn_bounds,
      ``sigmaMu_nonneg, ``spectral_bilinear_le, ``two_mul_le_binaryEntropy, ``sum_rpow_half_le,
      ``per_v_spectral_bound, ``spectral_dyadic,
      ``Gfun_mono, ``Gfun_continuous, ``spectral_implicit, ``spectral_nonasymp,
      ``spectral_nonasymp_floor, ``ip_spectral_norm, ``ip_neff, ``ip_bracket,
      ``ip_bracket_floor] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
