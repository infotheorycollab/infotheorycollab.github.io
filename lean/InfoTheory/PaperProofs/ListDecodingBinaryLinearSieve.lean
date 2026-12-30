import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.Basic
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.Appendix
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.InnerTilt
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.QTilt
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.Stabilizer
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.ProjGap
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.WitnessAsymptotics
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.LocalBox
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.WitnessScaling
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.CombinatorialChains
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.SmallerRank
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.SmallerRankProp
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.StoppedSieveCore
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.InterBoundsCore
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.InterBounds
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.SmallL
import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.MainTheorems

/-!
# Sharp Poisson List-Decodability Thresholds for Random Linear Codes via a Direct-Sum Subspace Sieve

Entry module re-exporting and axiom-guarding every numbered theorem, proposition, and lemma
in `paper/list-decoding-binary-linear-sieve/main.tex`:

- **Theorem 1 (`thm:poisson`)**: `thm_poisson_large_L`, `thm_poisson_and_existence_binary_L2`,
  `thm_poisson_and_existence_binary_L3`
- **Theorem 2 (`thm:existence`)**: `thm_existence_large_L`, `thm_poisson_and_existence_binary_L2`,
  `thm_poisson_and_existence_binary_L3`
- **Theorem 3 (`thm:rate`)**: `thm_rate_part1`, `thm_rate_part2`
- **Proposition 1 (`prop:Wm`)**: `prop_Wm`
- **Proposition 2 (`prop:smaller-rank`)**: `prop_smaller_rank`
- **Proposition 3 (`prop:inter-bounds`)**: `prop_inter_bounds`
- **Proposition 4 (`prop:small-L`)**: `prop_small_L2`, `prop_small_L3`
- **Lemma 1 (`lem:inner-tilt`)**: `lem_inner_unique_minimizer`, `lem_inner_coset_dominance`,
  `lem_inner_coord_plurality`
- **Lemma 2 (`lem:Q-tilt`)**: `lem_Q_tilt_sandwich`, `lem_Q_tilt_asymp`, `lem_Q_tilt_scalar_strict`,
  `lem_Q_tilt_scalar_rate_gap`
- **Lemma 3 (`lem:proj-gap`)**: `lem_proj_gap`
- **Lemma 4 (`lem:stabilizer`)**: `lem_stabilizer`
- **Lemma 5 (`lem:atypical`)**: `lem_atypical`
- **Lemma 6 (`lem:local-box`)**: `lem_local_box_upper`, `lem_local_box_lower`
- **Lemma 7 (`lem:2-chain`)**: `lem_two_increasing_chain`
- **Lemma 8 (`lem:pair-save`)**: `lem_pair_save`
- **Lemma 9 (`lem:tri-save`)**: `lem_triangular_pivot_extraction`, `lem_cs_shifted_ball`
- **Lemma 10 (`lem:stopped-sieve`)**: `lem_stopped_sieve`
- **Lemma 11 (`lem:stirling-mult`)**: `lem_stirling_factorial`, `lem_stirling_mult`
- **Lemma 12 (`lem:cond-type`)**: `lem_cond_type`
-/

open Lean InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve in
run_cmd do
  for result in [
      -- Lemmas 1–12
      ``lem_inner_unique_minimizer,
      ``lem_inner_coset_dominance,
      ``lem_inner_coord_plurality,
      ``lem_Q_tilt_sandwich,
      ``lem_Q_tilt_asymp,
      ``lem_Q_tilt_scalar_strict,
      ``lem_Q_tilt_scalar_rate_gap,
      ``lem_proj_gap,
      ``lem_stabilizer,
      ``lem_atypical,
      ``lem_local_box_upper,
      ``lem_local_box_lower,
      ``lem_two_increasing_chain,
      ``lem_pair_save,
      ``lem_triangular_pivot_extraction,
      ``lem_cs_shifted_ball,
      ``lem_stopped_sieve,
      ``lem_stirling_factorial,
      ``lem_stirling_mult,
      ``lem_cond_type,
      -- Propositions 1–4
      ``prop_Wm,
      ``prop_smaller_rank,
      ``prop_inter_bounds,
      ``prop_small_L2,
      ``prop_small_L3,
      -- Theorems 1–3
      ``thm_poisson_and_existence_core,
      ``thm_poisson_large_L,
      ``thm_existence_large_L,
      ``thm_poisson_and_existence_binary_L2,
      ``thm_poisson_and_existence_binary_L3,
      ``thm_rate_part1,
      ``thm_rate_part2
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
