import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.Consequences
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.CZTensor
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.SpectralArc
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PPTControlled
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PPTDiagonal
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.DiagonalLimit
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PhaseProtocol
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.ControlledHierarchy
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PPTStructure
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.Basic
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.OneWayLOCCAndSchmidtCone
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.WQEnvelopeAndCZ3
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.B3Scaling
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.FactorizationSDPBase
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.FactorizationSDP
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.SepCollapse
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.CZdBounds
import Lean

/-!
# Bipartite Unitary Knitting and Communication — Lean 4 Entry Module

Entry module exporting the Lean 4 formalizations for
`paper/bipartite-unitary-knitting-communication/main.tex`:
- **Proposition 1** (`FactorizationSDP.lean`): SDP strong duality, attainment, optimal
  factorization, multiplicativity, and diamond-norm characterization (`prop_sdp_strong_duality_and_attainment`,
  `exists_optimal_factorization`, `prop_sdp_multiplicativity`, `prop_sdp_diamond_norm`).
- **Proposition 2** (`OneWayLOCCAndSchmidtCone.lean`): Operator-Schmidt instrument identity and
  non-triviality of the Schmidt cone (`prop_schmidt_instrument_identity`, `prop_schmidt_cone_nontrivial`).
- **Lemma 1** (`WQEnvelopeAndCZ3.lean`): `(W, Q)` dual-envelope lower bound (`lem_wq_general`,
  `lem_wq_gammaLO_ge`, `lem_wq_extreme_envelope`).
- **Theorem 1** (`SepCollapse.lean`): Single-copy, `n`-copy, asymptotic-rate, and exponential-saving
  SEP/PPT collapse (`thm_sep_collapse_single`, `thm_sep_collapse_ncopy`, `thm_sep_collapse_rate`,
  `thm_sep_collapse_exp_saving`).
- **Theorem 2**: Rank-sensitive PPT bound, unrestricted and product-restricted dual
  (`thm_ppt_tight`, `thm_ppt_dual`, `thm_ppt_product_iff`), positive controlled and
  diagonal maximizers including equality with the inequality relaxation
  (`thm_ppt_controlled`, `thm_ppt_diagonal`). The finite SDP gap is certified separately.
- **Theorem 3** (`WQEnvelopeAndCZ3.lean`): Exact LO knitting overhead `γ_LO(CZ_3) = 25/8`
  (`thm_cz3_gammaLO_le`, `thm_cz3_gammaLO_ge`, `thm_cz3_exact_gammaLO`).
- **Theorem 4** (`CZdBounds.lean`): Uniform `ℚ(√2)` and `16/5` bounds, Möbius–Chebyshev chain
  bounds, overlap bound, exact `ν_1` and product-extent bounds for `CZ_d` (`czd_chain_lower_bound`,
  `thm_czd_uniform_sqrt2`, `thm_czd_uniform_16_5`, `thm_czd_chebyshev`, `thm_czd_overlap_bound`,
  `thm_czd_nu1_exact`, `thm_czd_extent_bounds`, `thm_cz2_xiHL_exact`, `thm_czd_extent_ge_27_8`,
  `thm_cz3_product_extent_separation`).
- **Theorem 5**: Cohen–Yu normal form (`thm_binary_arc`), finite phase protocol
  (`thm_phase_certificate`) and limit theorem (`thm_cz_limit`). The three phase
  certificate instances are computed separately in exact arithmetic.
- **Theorem 6** (`B3Scaling.lean`): `B₃`-set linear-excess scaling and cyclic minimality
  (`thm_b3_lo_lower_bound`, `thm_b3_linear_excess_and_ratio`, `thm_b3_cyclic_minimality`).
- **Theorem 7**: `thm_multicopy_strict`, `thm_cz_multicopy`, `thm_diagonal_lo`,
  `thm_diagonal_ratio` and `thm_diagonal_rate`. The last part uses the published
  complex mixed Littlewood inequality as an explicit hypothesis.
- **Theorem 8** (`OneWayLOCCAndSchmidtCone.lean`): All-rank one-way LOCC (`A → B` and `B → A`)
  knitting bounds (`thm_all_r_atob`, `thm_all_r_btoa`).
-/

open Lean Elab Command
open InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

run_cmd do
  for result in #[
      -- Proposition 1 (FactorizationSDP)
      ``prop_sdp_strong_duality_and_attainment,
      ``prop_sdp_fact_eq,
      ``thm_variational_max,
      ``prop_schmidt_scalar_ray,
      ``diag_feasible,
      ``thm_ppt_tight,
      ``thm_ppt_dual,
      ``ppt_correction_value,
      ``thm_ppt_product_iff,
      ``thm_ppt_controlled,
      ``thm_ppt_diagonal,
      ``thm_binary_arc,
      ``thm_multicopy_strict,
      ``czPower_entries,
      ``thm_cz_multicopy,
      ``thm_diagonal_lo,
      ``thm_diagonal_ratio,
      ``thm_diagonal_rate,
      ``thm_b3_liminf,

      ``thm_phase_certificate,
      ``thm_cz_limit,
      ``thm_cz_extent_limits,
      ``exists_optimal_factorization,
      ``prop_sdp_multiplicativity,
      ``prop_sdp_diamond_norm,
      -- Proposition 2 & Theorem 8 (OneWayLOCCAndSchmidtCone)
      ``prop_schmidt_instrument_identity,
      ``prop_schmidt_cone_nontrivial,
      ``thm_all_r_atob,
      ``protocol_atob,
      ``protocol_btoa,
      ``pairMessages_budget,
      ``least_odd_prime_messages,
      ``thm_all_r_btoa,
      ``thm_controlled_hierarchy,
      ``thm_b3_hierarchy,
      ``thm_czd_hierarchy,
      -- Lemma 1 & Theorem 3 (WQEnvelopeAndCZ3)
      ``lem_wq_general,
      ``lem_wq_gammaLO_ge,
      ``lem_wq_extreme_envelope,
      ``thm_product_extent_lb_of_overlap,
      ``thm_cz3_gammaLO_le,
      ``thm_cz3_gammaLO_ge,
      ``thm_cz3_exact_gammaLO,
      -- Theorem 1 (SepCollapse)
      ``thm_sep_collapse_single,
      ``thm_sep_collapse_ncopy,
      ``thm_sep_collapse_rate,
      ``thm_sep_collapse_exp_saving,
      -- Theorem 4 (CZdBounds)
      ``czd_chain_lower_bound,
      ``thm_czd_uniform_sqrt2,
      ``thm_czd_uniform_16_5,
      ``thm_czd_chebyshev,
      ``thm_czd_overlap_bound,
      ``thm_czd_nu1_exact,
      ``thm_czd_extent_bounds,
      ``thm_cz2_xiHL_exact,
      ``thm_czd_extent_ge_27_8,
      ``thm_cz3_product_extent_separation,
      -- Theorem 6 (B3Scaling)
      ``thm_b3_lo_lower_bound,
      ``thm_b3_linear_excess_and_ratio,
      ``thm_b3_cyclic_minimality] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
