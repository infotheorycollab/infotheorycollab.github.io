import InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.OctantDeficit
import InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.PlaneGeometry
import InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.SliceStability
import InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.NearMaxClassification
import InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.LocalRigidityPart1
import InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.LocalRigidity

/-!
# Quantitative Stability, Local Rigidity, and Octant-Clique Obstructions for `C_9`

Guarded entry module for the formalization of `paper/shannon-capacity-c9-bounds/main.tex`.

## Paper-to-Lean Verification Map

* **Lemma 1 (`lem:syndrome`)** — `PlaneGeometry`:
  - `syndrome_degree_law`, `deg3Outsiders_card`, `deg4Outsiders_card`, `outsiders3_card`
  - `stabilizer_transitive_deg3`, `stabilizer_transitive_deg4`
  - `outsider_nbr_injective`, `nonconfusable_outsider_inter_le_two`,
    `nonconfusable_outsider_union_ge_four`, `union_four_pair_deg3`,
    `union_four_partner_count`, `nonconfusable_union_four_ordered_count`,
    `nonconfusable_union_four_pair_count`
* **Lemma 2 (`lem:slope`)** — `SliceStability`:
  - `parallel_line_pair_inter_unit`, `parallel_line_pair_inter_nonunit`,
    `parallel_line_pair_inter_le_six`
* **Theorem 1 (`thm:slice-margin`)** — `SliceStability`:
  - Part (1) uniqueness: `slice_margin_plane_unique`
  - Part (1) sharpness at `77`: `S77_isIndepSet`, `S77_card`,
    `S77_B0_margin_ge_six`, `S77_all_planes_min_margin_le_six`
  - Part (2) (`α(C_9^{⊠ 4}) ≤ 346`, `α(C_9^{⊠ 5}) ≤ 1557`):
    `at_most_two_heavy_directions`, `indepNumber_c9_pow4_le_346`, `indepNumber_c9_pow5_le_1557`
    (assuming the finite full-slice certificate `SliceMargin78`, certified in `code/verify_paper.py`)
* **Theorem 2 (`thm:classify-78`)** — `NearMaxClassification`:
  - `nearest_plane_unique`, `size80_classification`, `size80_total_count`,
    `size79_unique_plane`, `size79_per_plane_counts`, `size79_total_counts`,
    `size78_unique_plane`, `outsider_deficit_ge_two`, `size78_outsiders_connected`,
    `size78_maximal_iff`, `size78_table2_totals`
    (assuming the finite leaf-outsider certificate `LeafOutsiderBounds`, certified in `code/verify_paper.py`)
* **Corollary 1 (`cor:a1`)** — `NearMaxClassification`:
  - `a1_linear_d_sub_2`, `a1_linear_d_sub_3`, `a1_linear_d_sub_4`,
    `a1_exact_values`, `a1_superadditive`
* **Lemma 3 (`lem:line-discharging`)** — `LocalRigidityPart1`:
  - `nbrQ_card_ge_three_pow`, `line_slice_le_third`, `line_slice_le_eight`, `line_discharging`
* **Lemma 4 (`lem:dacc`)** — `LocalRigidityPart1`:
  - `DACCProperty` (finite 18,823-mask certificate, certified in `code/verify_paper.py`),
    `bBound`, `single_two_block_group_bound`
* **Lemma 5 (`lem:k4-free`)** — `LocalRigidity`:
  - `overlap_graph_k4_free`, `total_x2_deficit`
* **Theorem 3 (`thm:local-rigidity`)** — `LocalRigidity`:
  - `local_optimality_and_rigidity_std`, `local_optimality_and_rigidity`,
    `sharpness_witness_54`, `exact_radius_k1`
* **Theorem 4 (`thm:octant`)** — `OctantDeficit` (100% unconditional, computer-free):
  - `octantPlane_isIndepSet`, `octantPlane_card`, `octant_covering_multiplicity`,
    `octant_clique_deficit_std_nat`, `octant_clique_deficit_std_real`,
    `octant_clique_deficit`, `octant_two_block_projection_nat`, `octant_two_block_projection`
-/

namespace InfoTheory.PaperProofs.ShannonCapacityC9Bounds

open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.OctantDeficit
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.PlaneGeometry
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.SliceStability
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.NearMaxClassification
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.LocalRigidityPart1
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.LocalRigidity

run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let results : Array Lean.Name := #[
    -- Theorem 4 (OctantDeficit)
    ``octantPlane_isIndepSet,
    ``octantPlane_card,
    ``octant_covering_multiplicity,
    ``octant_clique_deficit_std_nat,
    ``octant_clique_deficit_std_real,
    ``octant_clique_deficit,
    ``octant_two_block_projection_nat,
    ``octant_two_block_projection,
    -- Plane geometry & Lemma 1 (PlaneGeometry)
    ``allPlanes_card,
    ``plane_card,
    ``plane_isIndepSet,
    ``plane_slice_card,
    ``plane_inter_card_mem,
    ``plane_inter_card_le,
    ``planes_single_orbit,
    ``syndrome_degree_law,
    ``deg4Outsiders_card,
    ``outsiders3_card,
    ``deg3Outsiders_card,
    ``exists_stabilizer_from_e1,
    ``exists_stabilizer_from_e3,
    ``stabilizer_transitive_deg3,
    ``stabilizer_transitive_deg4,
    ``outsider_nbr_injective,
    ``nonconfusable_outsider_inter_le_two,
    ``nonconfusable_outsider_union_ge_four,
    ``union_four_pair_deg3,
    ``union_four_partner_count,
    ``nonconfusable_union_four_ordered_count,
    ``nonconfusable_union_four_pair_count,
    -- Lemma 2 & Theorem 1 (SliceStability)
    ``parallel_line_pair_inter_unit,
    ``parallel_line_pair_inter_nonunit,
    ``parallel_line_pair_inter_le_six,
    ``sum_twoLayerSlice_card,
    ``card_le_of_all_slices_le,
    ``indepNumber_slicing,
    ``indepNumber_c9_pow1_le_4,
    ``indepNumber_c9_pow2_le_18,
    ``indepNumber_c9_pow3_le_81,
    ``indepNumber_c9_pow3_eq_81,
    ``slice_margin_plane_unique,
    ``S77_isIndepSet,
    ``S77_card,
    ``S77_B0_margin_ge_six,
    ``S77_all_planes_min_margin_le_six,
    ``at_most_two_heavy_directions,
    ``indepNumber_c9_pow4_le_346,
    ``indepNumber_c9_pow5_le_1557,
    -- Theorem 2 & Corollary 1 (NearMaxClassification)
    ``nearest_plane_unique,
    ``size80_classification,
    ``size80_total_count,
    ``size79_unique_plane,
    ``size79_per_plane_counts,
    ``size79_total_counts,
    ``size78_unique_plane,
    ``outsider_deficit_ge_two,
    ``size78_outsiders_connected,
    ``size78_maximal_iff,
    ``size78_table2_totals,
    ``a1_linear_d_sub_2,
    ``a1_linear_d_sub_3,
    ``a1_linear_d_sub_4,
    ``a1_exact_values,
    ``a1_superadditive,
    -- Lemma 3 & Lemma 4 (LocalRigidityPart1)
    ``Qstd_card,
    ``Qstd_isIndepSet,
    ``nbrQ_card_ge_three_pow,
    ``line_slice_le_third,
    ``line_slice_le_eight,
    ``line_discharging,
    ``single_two_block_group_bound,
    -- Lemma 5 & Theorem 3 (LocalRigidity)
    ``overlap_graph_k4_free,
    ``total_x2_deficit,
    ``local_optimality_and_rigidity_std,
    ``local_optimality_and_rigidity,
    ``sharpness_witness_54,
    ``exact_radius_k1
  ]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ShannonCapacityC9Bounds
