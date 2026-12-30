import InfoTheory.PaperProofs.NormalityHalfFlip
import InfoTheory.PaperProofs.NormalityConstantBlock
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.MultiplicityRigid
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Terminal
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Doubling
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Corollaries
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Prop2
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.ProductResults
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.CRResults
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.DoublingRadius

/-!
# Paper proofs: "Structural Normality of Binary Codes via Repeated-Coordinate and Terminal-Edge
Obstructions"

Entry module.  Ledger (paper statement → Lean declaration):

* Lemma 1 (sliding and half-flip): `NormalityHalfFlip.normAt_le_half_flip`,
  `NormalityHalfFlip.isNormal_of_weight_le_four`, `NormalityConstantBlock.normAt_add_le_of_constant_block`.
* Theorem 1(a): `localMinWeight_le`, `normAt_le_three`, `acceptable_of_le_mult`;
  1(b): `exists_short_outside`, `acceptable_of_minWeight`; 1(c): `isNormal_of_mult`;
  1(d): `rigidity`.
* Theorem 2(a): `sharp_norm`, `max_norm`; 2(b) (`R - t ≤ 3`, `d_min = 3`): `sharp_norm_dist`.
* Doubling discussion before Proposition 1 (`R ≤ 2` radius formula and twin acceptability;
  minimal length `n ≥ 12` at `R = 3`): `doubled_radius_small`, `doubled_length_R3`.
* Proposition 1(a): `normAt_doubled`, `coveringRadius_doubled`, `acceptable_doubled_iff`;
  1(b): `doubling_counterexample`.
* Theorem 3 (completely regular codes, `IsCR`): (a) `cr_strongly_normal`;
  (b) `cr_norm_one`, `cr_norm_many` (with `card_near_eq`: `g_R` is well defined);
  (c) `subcube_covR`, `subcube_gNorm_fixed`, `subcube_gNorm_free`, `subcube_normal_iff`;
  "in particular": `cr_normal`, `cr_linear_normal`.
* Lemma 2(a): `terminal_attains`; 2(b): `terminal_obstruction`.
* Theorem 4(a): `unacceptable_unique`, `isNormal_of_dist`; 4(b): `unacceptable_structure`;
  4(c): `acceptable_of_not_dvd`, `acceptable_of_selfOrth`, `isNormal_of_even`,
  `isNormal_of_selfOrth` (the last two use the cited input `LowRadiusNormal`).
* Proposition 2: `acceptable_R4`.
* Bridges from arbitrary-code notions to the frozen definitions: `covR_eq`, `gNorm_eq_normAt`;
  deleting a zero coordinate lowers the covering radius: `coveringRadius_puncture_lt`.
* Cited input (disclosed): `LowRadiusNormal` (van Wee, IEEE T-IT 36(6), 1990, Theorem 3; the
  case `R ≤ 2` is Cohen–Lobstein–Sloane 1986, the case `R = 3` rests on Hou 1990), with
  the proved instance `lowRadiusNormal_le_one`.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

run_cmd do
  for result in #[``localMinWeight_le, ``normAt_le_three, ``acceptable_of_le_mult,
      ``exists_short_outside, ``acceptable_of_minWeight, ``isNormal_of_mult, ``rigidity,
      ``normAt_doubled, ``coveringRadius_doubled, ``acceptable_doubled_iff,
      ``terminal_attains, ``terminal_obstruction,
      ``unacceptable_unique, ``isNormal_of_dist, ``unacceptable_structure,
      ``acceptable_of_not_dvd, ``acceptable_of_selfOrth, ``isNormal_of_even,
      ``isNormal_of_selfOrth, ``lowRadiusNormal_le_one, ``acceptable_R4,
      ``covR_eq, ``gNorm_eq_normAt, ``coveringRadius_puncture_lt,
      ``sharp_norm, ``max_norm, ``sharp_norm_dist, ``doubling_counterexample,
      ``card_near_eq, ``cr_strongly_normal, ``cr_norm_one, ``cr_norm_many, ``subcube_covR,
      ``subcube_gNorm_fixed, ``subcube_gNorm_free, ``subcube_normal_iff, ``cr_normal,
      ``cr_linear_normal, ``doubled_radius_small, ``doubled_length_R3,
      ``InfoTheory.PaperProofs.NormalityHalfFlip.normAt_le_of_weight_le,
      ``InfoTheory.PaperProofs.NormalityHalfFlip.normAt_le_half_flip,
      ``InfoTheory.PaperProofs.NormalityHalfFlip.isNormal_of_weight_le_four,
      ``InfoTheory.PaperProofs.NormalityConstantBlock.normAt_add_le_of_constant_block] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
