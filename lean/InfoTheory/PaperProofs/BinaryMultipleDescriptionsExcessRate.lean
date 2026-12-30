import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Constants
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Phi
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Transport
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.LocalTransport
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Explicit
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Cell
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Reflected
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.FiniteKL
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.CitedInputs
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.CellTest
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Filtration
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Martingale
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Code
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Energy
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Budget
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Master
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.CodeLemmas
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem1
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem2Cell
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem2Code
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem2Bound
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem2Upper
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.InfoMaps
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Lemma1cd
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Prop1
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem2Lower
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Lemma1dLower
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.NearEq
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.LocalTransportFull
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Slices
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Converse3
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Regions
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Prop1a
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem3
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem3Gain
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.ZBRegionPoint

/-!
# Square-root stability of the no-excess-rate bound for binary multiple descriptions

**Complete formalization of the numbered results.**

* Theorem 1 (`stability_converse`, `gain_le`): for every point of the operational region (the
  closure of the ε-achievable set, a weaker achievability notion than the paper's, so the converse
  is stronger), `σ ≥ 0` and `D_*(d) − (D₁+D₂)/2 ≤ ½ Ψ_d(σ,δ)`;
  Corollary 1 (`cor1a`, `cor1b`, `cor1c`, `cor1c_le`);
* Theorem 2 (`theorem2`, `asym_upper`, `asym_lower`, `theorem2_exponent`) and its n-letter steps;
* Theorem 3 (`theorem3`, `theorem3_eps`, `theorem3_gain`) for the closed regions `REGC`, `RZB`
  defined as sets (`Regions`), with the converses `zb_converse`, `egc_converse` (from the slice
  converse `slice_core`) and the constructions `prop1a`, `zb_upper_point`;
* Propositions 1 (`prop1a`; `zb_point_RZB` in `RZB` with no cited input, `zb_point` in the
  operational region; `sigmaZB_le`) and 2 (`MDCode.master`);
* Lemmas 1–9: 1(a) `phi_lower`, `phi_upper`, `phi_upper_nonneg`; 1(b) `pinsker_signs`;
  1(c) `one_sub_h_ge`, `one_sub_h_le`; 1(d) `mi_pinsker`, `mi_lower`, `mi_upper`;
  2 `MDCode.budget`; 3 `MDCode.err_sq_le`, `MDCode.replacement_identity`; 4 `filt_exists`,
  `filt_telescope`, `filt_cell`; 5 `residual_correlation`; 6 `energy_a`, `energy_b`, `energy_c`;
  7 `MDCode.transport_lemma`; 8 `reflected_product`; 9 `local_transport`.

Two cited inputs, stated in `CitedInputs` and taken as hypotheses: `LowerEnvelopeAttained`
(Carathéodory plus compactness; used by Theorems 1–2 and Corollary 1) and `ZBInnerBound` (the
Zhang–Berger inner bound for the binary uniform source; used by Proposition 1(b),(c) as stated for
the operational region, the lower bound of Theorem 2 and Corollary 1(c)).  Theorem 3 uses neither.
-/

open Lean InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate in
run_cmd do
  for result in [``phi_lower, ``phi_upper, ``phi_upper_nonneg, ``phi_taylor,
      ``residual_correlation, ``residual_correlation_le, ``reflected_product, ``Frefl_s, ``log_ge_sub_sq, ``transport_real, ``transport_cell,
      ``local_core, ``local_transport_ii, ``psi_explicit_a, ``psi_explicit_b,
      ``transport_cubic, ``log_ratio_s, ``one_sub_s_sq, ``k_one_add_s, ``one_sub_two_q,
      ``two_q_one_sub_q, ``one_sub_q_sq, ``s_sq_eq, ``half_sub_s_sub_q_sq, ``four_q_identity,
      ``stability_converse, ``gain_le, ``cor1a, ``cor1b, ``cor1c_le, ``psi_shift,
      ``MDCode.budget, ``MDCode.err_sq_le, ``MDCode.replacement_identity, ``filt_exists,
      ``filt_telescope, ``filt_cell, ``energy_a, ``energy_b, ``energy_c, ``MDCode.energy_c_code,
      ``MDCode.transport_lemma, ``MDCode.master, ``code_bound,
      ``cell_bound, ``MDCode.covC_level2, ``MDCode.Eterm_thr, ``code_bound2, ``region_bound2,
      ``asym_real, ``asym_upper, ``asym_lower, ``theorem2, ``theorem2_exponent, ``cor1c,
      ``zb_point, ``sigmaZB_le, ``slack_mem_region, ``one_sub_h_ge, ``one_sub_h_le, ``mi_upper,
      ``shannon_equal_rates, ``CMIf_nonneg, ``MIf_nonneg, ``achievableSlack_of_rate_ge_one,
      ``lowerEnvelopeAttained_unit,
      ``pinsker_signs, ``mi_pinsker, ``mi_lower, ``near_eq, ``local_transport, ``slice_core,
      ``CMIf_decomp, ``MIf_decomp, ``egc_sub_zb, ``REGC_sub_RZB, ``orLaw_MI_bounds, ``prop1a,
      ``zb_converse, ``egc_converse, ``zb_upper_point, ``theorem3_eps, ``theorem3,
      ``theorem3_gain, ``gain_upper_of, ``zb_point_RZB] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
