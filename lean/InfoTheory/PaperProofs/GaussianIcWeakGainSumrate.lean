import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.BarrierDuality
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Gaps
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.HKSplit
import Lean.Util.CollectAxioms

/-!
# Weak Gaussian interference channel: sum-rate bounds

Entry module.  All statements concern the operational channel (`InGaussianICAchievable`: codes
with per-codeword power constraints and average joint error) and the Gaussian Han--Kobayashi
region with coded time sharing and power control (`InGaussianHKRegion`).

Two inputs enter as visible hypotheses, never as axioms: `CostaConcavity`
(Costa 1985) and `HanKobayashiAchievability`, the standard extension of Han--Kobayashi 1981
(compact form of Chong--Motani--Garg--El Gamal 2008) from discrete memoryless channels to blocks
of the Gaussian channel with Gaussian common parts.

| Paper | Lean |
|---|---|
| Lemma 1(a), (b) | `lem_costa_a`, `lem_costa_b` |
| Theorem 1 | `thm_uniform`, `thm_uniform_gap`, `thm_uniform_faces` |
| Theorem 2 | `thm_sym_finite` |
| Theorem 3 | `Hoff_lim`, `Hoff_bounds`, `slope_limit`, `tdm_advantage`, `tdm_expansion` |
| Theorem 4 | `thm_offset` |
| Theorem 5(a)--(c) | `hk_upper`, `hk_exact`, `hk_split`, `gstar_spec`, `hk_deficit`, `hk_deficit_upper` |
| Proposition 1 | `genie_bounds`, `genie_duality`, `phi_le_genies` |
| Theorem 6 | `exact_half_quarter`, `exact_quarter_half`, `exact_half_half`, `exact_quarter_quarter`, `exact_points` |
| Theorem 8 | `hk_offset` |
| Theorem 9(a), (b) | `two_genie_bound`, `two_genie_symmetric`, `one_genie_bound` |
| Corollary 1 | `weak_gap`, `weak_gap_asymptotic`, `hk_private_offset`, `upper_half_gap` |
| Theorem 7 | `Barrier.thm_barrier` |
-/

namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open Lean in
run_cmd do
  for n in #[``lem_costa_a, ``lem_costa_b, ``thm_uniform, ``thm_uniform_gap, ``thm_uniform_faces,
      ``uniform_converse, ``thm_sym_finite, ``Hoff_lim, ``Hoff_bounds, ``slope_limit,
      ``tdm_advantage, ``tdm_expansion, ``thm_offset, ``hk_upper, ``hk_exact, ``hk_split, ``gstar_spec, ``PhaseRates.mem, ``hk_deficit,
      ``hk_deficit_upper, ``hk_offset, ``dual_max, ``genie_bounds, ``genie_duality,
      ``phi_le_genies, ``curve_mono, ``exact_half_quarter, ``exact_quarter_half,
      ``exact_half_half, ``exact_quarter_quarter, ``exact_points, ``corner_achieved,
      ``two_genie_bound, ``two_genie_symmetric, ``one_genie_bound, ``weak_gap,
      ``weak_gap_asymptotic, ``hk_private_offset, ``upper_half_gap, ``benchmark_one_half,
      ``benchmark_ten_three_quarters, ``region_subset, ``costa_gaussian_instance,
      ``han_kobayashi_zero_instance, ``Barrier.thm_barrier] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on the non-standard axiom {ax}"

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
