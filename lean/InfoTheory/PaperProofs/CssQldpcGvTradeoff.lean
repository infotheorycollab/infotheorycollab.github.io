import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.CssProjection
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.DistanceTwoTight
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.MatchingCut
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.RsInner
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.AsymmetricGv
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.PauliOrbit
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.PauliTypicality
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.PauliHashing
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.ErrorBounds
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.GraphMoore
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.IncidenceMoore
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.ClassicalEst
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogConverses
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogAsymptotics
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.GrowingDistance
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.LemmaStatements
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.TransportStatements
import InfoTheory.PaperProofs.QuantumLdpcWeightRateBound

/-!
# The Rate Cost of Low-Weight Checks in CSS Quantum LDPC Codes

Top-level entry point aggregating all Lean 4 formalizations for the paper
`css-qldpc-gv-tradeoff` (complementing the pre-existing formalizations in
`InfoTheory.Solutions.QuantumLdpcRateDistanceSupport.Shortening`,
`InfoTheory.Solutions.QuantumLdpcRateDistanceSupport.ScalarOrbit`,
`InfoTheory.PaperProofs.QuantumLdpcCssTransport`,
`InfoTheory.PaperProofs.QuantumLdpcCssBlockMixing`, and
`InfoTheory.PaperProofs.QuantumLdpcWeightRateBound`):

- **Lemma 1 (`lem:shortening`):** `supportedNormalizers_card_le`, `exactSupportNormalizers_card_le`
- **Lemma 2 (`lem:transport`):** `TransportStatements.lem_transport` (parts 1 and 2),
  `TransportStatements.lem_transport_ensemble` (part 3)
- **Theorem 1 (`thm:block-mixing`):** `TransportStatements.thm_block_mixing`
- **Lemma 3 (`lem:matching-cut`):** `MatchingCut.lem_matching_cut`
- **Lemma 4 (`lem:rs-inner`):** `RsInner.lem_rs_inner`
- **Theorem 2 (`thm:asymmetric-gv`):** `AsymmetricGv.thm_asymmetric_gv`
- **Corollary 1 (`cor:symmetric-gv`):** `AsymmetricGv.cor_symmetric_gv`
- **Theorem 3 (`thm:pauli-hashing`):** `PauliHashing.thm_pauli_hashing`
  (using `PauliOrbit.gl_orbit_coupling_bound` and `PauliTypicality.exists_strongly_typical_set`;
  the decoder uses the strongly typical set `PauliTypicality.stronglyTypical P ν`)
- **Lemma 5 (`lem:cover`):** `QuantumLdpcWeightRateBound.cover_bound`
- **Theorem 4 (`thm:d2-converse`):** `QuantumLdpcWeightRateBound.mul_k_add_two_mul_le`,
  `k_eq_zero_of_weight_le_one`, `weight_lower_bound`
- **Proposition 1 (`prop:d2-tight`):** `DistanceTwoTight.prop_d2_tight`
- **Lemma 6 (`lem:graph-moore`):** `LemmaStatements.lem_graph_moore_stabilizer`,
  `LemmaStatements.lem_graph_moore_code` (from `IncidenceMoore.lem_graph_moore`,
  `IncidenceMoore.lem_graph_moore_classical` and `GraphMoore.alon_hoory_linial`)
- **Lemma 7 (`lem:quantum-deletion`):** `LemmaStatements.lem_quantum_deletion_stabilizer`,
  `LemmaStatements.lem_quantum_deletion_css` (from `WeightedDeletion.lem_quantum_deletion`)
- **Lemma 8 (`lem:classical-est`):** `ClassicalEst.lem_classical_est`
- **Lemma 9 (`lem:css-projection`):** `CssQldpcGvTradeoff.exists_projection_columns`,
  `LemmaStatements.css_graph_edge_projection_int` (from
  `CssQldpcGvTradeoff.css_graph_edge_projection`)
- **Theorem 5 (`thm:css-superlog`):** `SuperlogConverses.thm_css_superlog`, all parts: finite bound,
  `limsup`/`liminf`, rate `→ 0` for `w ≤ 4`, logarithmic distance above the ceiling. The codes are
  `RowWeightCodes.ExistsRowWeightCSSCode`: only row weights are bounded. The variant for codes with
  bounded row and column weights follows by `existsRowWeightCSSCode_of_existsQLDPCCSSCode`.
- **Corollary 2 (`cor:css-growing`):** `GrowingDistance.cor_css_growing`, all parts: `d > (w+1)^(3T)`
  gives `k / n < 1 - 4 / w + 6 / T`; `limsup k / n ≤ 1 - 4 / w` when `d → ∞`; `k / n → 0` for `w ≤ 4`.
  Row weights only. It uses `WeightedDeletion.quantum_deletion_of_lt`, the deletion rounds under
  the weaker hypothesis `d > (w+1)^(3T)`.
- **Corollary 3 (`cor:gv-weight-6`):** `SuperlogConverses.cor_gv_weight_6`, both parts, for row
  weights only and for `d ≥ δ n` or `d / log n → ∞`
- **Theorem 6 (`thm:stab-superlog`):** `SuperlogConverses.thm_stab_superlog`, all parts, for any
  generators of weight at most `w` (`SuperlogConverses.ExistsStabilizerCode`)

Theorems 2 and 3 and Corollary 1 take the base family of Leverrier and Zémor as the explicit
hypothesis `AsymmetricGv.HasHighRateBaseFamily`. No other published result is assumed.
-/

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoff

open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport

run_cmd
  for result in #[
      -- Lemma 1 (exact-support shortening)
      ``InfoTheory.Solutions.QuantumLdpcRateDistanceSupport.supportedNormalizers_card_le,
      ``InfoTheory.Solutions.QuantumLdpcRateDistanceSupport.exactSupportNormalizers_card_le,
      -- Lemma 2 and Theorem 1 (transport and reciprocal scalars)
      ``TransportStatements.existsQLDPCCSSCode_iff,
      ``TransportStatements.lem_transport,
      ``TransportStatements.lem_transport_ensemble,
      ``TransportStatements.thm_block_mixing,
      -- Lemma 5 and Theorem 4 (distance two)
      ``InfoTheory.PaperProofs.QuantumLdpcWeightRateBound.cover_bound,
      ``InfoTheory.PaperProofs.QuantumLdpcWeightRateBound.mul_k_add_two_mul_le,
      ``InfoTheory.PaperProofs.QuantumLdpcWeightRateBound.k_eq_zero_of_weight_le_one,
      ``InfoTheory.PaperProofs.QuantumLdpcWeightRateBound.weight_lower_bound,
      -- Lemma 9 (CSS graph-edge projection)
      ``restrictColumns, ``extendWord, ``supportedWords,
      ``exists_projection_columns, ``css_graph_edge_projection,
      ``LemmaStatements.css_graph_edge_projection_int,
      -- Proposition 1 (d = 2 tightness)
      ``DistanceTwoTight.prop_d2_tight,
      -- Lemma 3 (random-matching cut expansion)
      ``MatchingCut.lem_matching_cut,
      -- Lemma 4 (nested RS pure CSS inner codes)
      ``RsInner.lem_rs_inner,
      -- Theorem 2 & Corollary 1 (asymmetric and symmetric CSS-GV attainment)
      ``AsymmetricGv.build_ael_outer_css,
      ``AsymmetricGv.thm_asymmetric_gv,
      ``AsymmetricGv.cor_symmetric_gv,
      -- Theorem 3 (joint Pauli hashing) + GL_m(𝔽₂) orbit coupling & Appendix A typicality
      ``PauliOrbit.gl_orbit_coupling_bound,
      ``PauliTypicality.exists_strongly_typical_set,
      ``PauliHashing.thm_pauli_hashing,
      -- Appendix B error bounds
      ``ErrorBounds.err_css_lt,
      ``ErrorBounds.err_stab_lt,
      ``ErrorBounds.css_redundancy_eq,
      ``ErrorBounds.stab_redundancy_eq,
      ``ErrorBounds.cor_gv_weight_6_core,
      -- Lemma 6 (incidence Moore bound + Alon–Hoory–Linial)
      ``IncidenceMoore.lem_graph_moore,
      ``IncidenceMoore.lem_graph_moore_classical,
      ``LemmaStatements.lem_graph_moore_stabilizer,
      ``LemmaStatements.lem_graph_moore_code,
      -- Lemma 7 (weighted quantum deletion)
      ``WeightedDeletion.lem_quantum_deletion,
      ``LemmaStatements.lem_quantum_deletion_stabilizer,
      ``LemmaStatements.lem_quantum_deletion_css,
      ``WeightedDeletion.quantum_deletion_of_lt,
      -- Lemma 8 (classical weight-2/3/4 estimation)
      ``ClassicalEst.lem_classical_est,
      -- Corollary 2 (growing distance)
      ``GrowingDistance.four_mul_lightGood_le,
      ``GrowingDistance.css_growing_finite,
      ``GrowingDistance.css_growing_eventually,
      ``GrowingDistance.cor_css_growing,
      -- Theorems 5–6 & Corollary 3 (superlogarithmic-distance converses)
      ``RowWeightCodes.existsRowWeightCSSCode_of_existsQLDPCCSSCode,
      ``SuperlogConverses.existsBinaryStabilizerCode_iff,
      ``SuperlogConverses.css_superlog_finite,
      ``SuperlogConverses.stab_superlog_finite,
      ``SuperlogConverses.css_superlog_eventually,
      ``SuperlogConverses.stab_superlog_eventually,
      ``SuperlogConverses.thm_css_superlog,
      ``SuperlogConverses.cor_gv_weight_6,
      ``SuperlogConverses.thm_stab_superlog] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CssQldpcGvTradeoff
