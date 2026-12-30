import InfoTheory.PaperProofs.WatermarkPackingSupport.Defs
import InfoTheory.PaperProofs.WatermarkPackingSupport.Coupling
import InfoTheory.PaperProofs.WatermarkPackingSupport.Concentration
import InfoTheory.PaperProofs.WatermarkPackingSupport.Theorem1
import InfoTheory.PaperProofs.WatermarkPackingSupport.Corollary1
import InfoTheory.PaperProofs.WatermarkPackingSupport.Theorem2
import InfoTheory.PaperProofs.WatermarkPackingSupport.Corollary2

/-!
# Exact-Cover Watermarking With a Prescribed Key Law

Guarded entry module for the complete Lean 4 formalization of *Exact-Cover Watermarking
With a Prescribed Key Law* (`paper/watermark-packing/main.tex`):

- **Theorem 1** (`thm:round`): `WatermarkModel.theorem1_converse`,
  `WatermarkModel.theorem1_achievability`, and
  `WatermarkModel.theorem1_prescribed_key_rounding` (in `Theorem1.lean`) — exact-cover
  converse `1 - e ≤ V(J)` and fractional-packing rounding bound `1 - V(B) + 5 η`
  whenever `J ⌈100 η⁻² ln(8 J H)⌉ ≤ η B` for `0 < η < 1/4`.
- **Corollary 1** (`cor:rate`): `corollary1_operational_threshold` (in `Corollary1.lean`)
  — under `ln H_n = O(n)`, both exact-cover capacity and vanishing-TV capacity equal
  `sup {R ≥ 0 : V_n(2^{nR}) → 1}`.
- **Theorem 2** (`thm:test`): `packingVal_le_testVal`, `unrestricted_key_achievability`,
  `theorem2_unrestricted_capacity`, `short_uniform_key_packing`, and
  `theorem2_short_uniform_key` (in `Theorem2.lean`) — unrestricted-key capacity equals
  `sup {R ≥ 0 : U_n(2^{nR}) → 1}` without any alphabet growth condition, and under
  `ln H_n = O(n)` a uniform key of `⌈log₂(n |Y_n|)⌉` bits (`n ≥ 2`) suffices.
- **Corollary 2** (`cor:edit`): `testObj_editRelation`,
  `corollary2_edit_relation_capacity`, and `corollary2_substitution_capacity`
  (in `Corollary2.lean`) — adversarial edit-relation inverse-neighborhood capacity
  formula and exact `q`-ary substitution capacity `log₂ q - h₂(p) - p log₂(q - 1)`
  for `0 ≤ p ≤ 1 - 1/q` and `0` above.
-/

open Lean InfoTheory.PaperProofs.WatermarkPacking in
run_cmd do
  for result in [
      ``WatermarkModel.exists_optimal_test,
      ``WatermarkModel.Code.repair_isExact,
      ``WatermarkModel.Code.repair_success_ge,
      ``WatermarkModel.ExtCode.repairExt_isExact,
      ``WatermarkModel.ExtCode.repairExt_success_ge,
      ``WatermarkModel.ExtCode.repairExt_hasErrorAtMost,
      ``bernstein_upper,
      ``bernstein_lower,
      ``lemma2_bernstein_countable,
      ``WatermarkModel.lemma1_converse_avg,
      ``WatermarkModel.theorem1_converse,
      ``WatermarkModel.theorem1_achievability,
      ``WatermarkModel.theorem1_prescribed_key_rounding,
      ``isExactAchievableRate_iff_isTVAchievableRate,
      ``exactCapacity_eq_tvCapacity,
      ``corollary1_operational_threshold,
      ``packingVal_le_testVal,
      ``unrestricted_key_achievability,
      ``isUnrestrictedAchievableRate_iff_tv,
      ``theorem2_unrestricted_capacity,
      ``short_uniform_key_packing,
      ``theorem2_short_uniform_key,
      ``testObj_editRelation,
      ``corollary2_edit_relation_capacity,
      ``corollary2_substitution_capacity
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
