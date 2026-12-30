import InfoTheory.PaperProofs.MacSwitchCgpGoldenSupport.SliceCore
import InfoTheory.PaperProofs.MacSwitchCgpGoldenSupport.Defs
import InfoTheory.PaperProofs.MacSwitchCgpGoldenSupport.SliceIdentity
import InfoTheory.PaperProofs.MacSwitchCgpGoldenSupport.IgpBound
import InfoTheory.PaperProofs.MacSwitchCgpGoldenSupport.CgpReduction
import InfoTheory.PaperProofs.MacSwitchCgpGoldenSupport.Attainment

/-!
# Gel'fand–Pinsker Coding on the Binary Switch MAC with Common State: Entry Module

Re-exports and axiom-guards all theorems of the manuscript:
- Core five-parameter slice inequality (`SliceCore`): `K_le_gibbs`, `K_golden`,
  `slice_relax_le_log_goldenRatio`, `slice_relax_le_log_goldenRatio'`, `golden_slice_value`.
- Cell identity (6) and bit-valued slice bound (7) (`SliceIdentity`):
  `slice_cell_identity`, `slice_bits_le_log2_goldenRatio`.
- Independent-auxiliary analytic bounds (`IgpBound`):
  `binEntropy_le_two_mul_log_two_sqrt`, `binaryEntropy_le_two_sqrt`,
  `K_div_log_two_le_two_sqrt`, `slice_fair_condEntS_le_max`,
  `binaryEntropy_add_sub_one_le`, `slice_fair_igp_le`.
- Arbitrary finite-alphabet reductions (`CgpReduction`):
  `cgp_avg_bound_le`, `cgp_sum_rate_le`, `igp_a3_bound_le`, `igp_sum_rate_le`.
- Exact attainment and sum-rate evaluations (`Attainment`):
  `goldenCgpLaw_bounds`, `cgp_golden_attained`, `twoThirdsIgpLaw_bounds`,
  `igp_twoThirds_attained`, `cgpRegion_sum_le`, `golden_mem_cgpRegion`,
  `cgp_sum_rate_eq`, `igpRegion_sum_le`, `twoThirds_mem_igpRegion`, `igp_sum_rate_eq`.
-/

namespace InfoTheory.PaperProofs.MacSwitchCgpGolden

run_cmd do
  for result in #[
      ``K_le_gibbs,
      ``K_golden,
      ``pieceA,
      ``pieceB,
      ``slice_relax_le_log_goldenRatio,
      ``slice_relax_le_log_goldenRatio',
      ``golden_slice_value,
      ``slice_cell_identity,
      ``slice_bits_le_log2_goldenRatio,
      ``binEntropy_le_two_mul_log_two_sqrt,
      ``binaryEntropy_le_two_sqrt,
      ``K_div_log_two_le_two_sqrt,
      ``slice_fair_condEntS_le_max,
      ``binaryEntropy_add_sub_one_le,
      ``slice_fair_igp_le,
      ``cgp_avg_bound_le,
      ``cgp_sum_rate_le,
      ``igp_a3_bound_le,
      ``igp_sum_rate_le,
      ``goldenCgpLaw_bounds,
      ``cgp_golden_attained,
      ``twoThirdsIgpLaw_bounds,
      ``igp_twoThirds_attained,
      ``cgpRegion_sum_le,
      ``golden_mem_cgpRegion,
      ``cgp_sum_rate_eq,
      ``igpRegion_sum_le,
      ``twoThirds_mem_igpRegion,
      ``igp_sum_rate_eq] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MacSwitchCgpGolden
