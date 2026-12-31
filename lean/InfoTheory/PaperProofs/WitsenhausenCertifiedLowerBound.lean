import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Defs
import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Link
import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.TwoPointCeiling
import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Mesh
import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Curvature
import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Rounding
import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Genie
import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.FiniteReduction

/-!
# Certified Lower Bound on Witsenhausen's Counterexample

Guarded entry module for the complete Lean 4 formalization of the analytic layer of
*A Certified Lower Bound on the Optimal Cost of Witsenhausen's Counterexample*:

- **Lemma 1** (`lem:genie`): `V_n_even`, `G_four_le_V_n`, `residue_genie_of_monotone`,
  `residue_genie_bound` (`Genie.lean`).
- **Lemma 2** (`lem:cumulative`): `cumulative_link_bound`, `cumulative_link_bound_mono`,
  `cumulative_link_bound_four_level` (`Link.lean`).
- **Corollary 1** (`cor:four`): `four_level_relaxation` (`Link.lean`).
- **Lemma 3** (`lem:split`): `supermodular_split`, `T_split_le_T_four` (`Link.lean`).
- **Proposition 1** (`prop:ceiling`): `eta_le_bound`, `two_point_ceiling`,
  `two_point_coupling_ceiling` (`TwoPointCeiling.lean`).
- **Lemma 4** (`lem:mesh`): `residue_mesh_G_bound`, `residue_mesh_weight_bound` (`Mesh.lean`).
- **Lemma 5** (`lem:curv`, Appendix A): `F_bin_second_deriv_le`, `F_bin_taylor_upper`
  (`Curvature.lean`).
- **Lemma 6** (`lem:rounding`): `grid_rounding_mean`, `grid_rounding_var`,
  `grid_rounding_gap_values`, `grid_rounding_gap_mean_var`, `grid_rounding_cost_bound`
  (`Rounding.lean`).
- **Lemma 7** (`lem:mono`): `dl_integrand_mono_A1`, `dl_integrand_mono_B`,
  `dl_integrand_anti_A`, `dr_integrand_mono_B1`, `dr_integrand_mono_A`,
  `dr_integrand_anti_B` (`Link.lean`).
- **Proposition 2** (`prop:finite`): `Phi_sub_le_G_four`, `finite_reduction`
  (`FiniteReduction.lean`).
-/

open Lean InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound in
run_cmd do
  for result in #[
      -- Preliminaries
      ``F_bin_eq_sech,
      -- Lemma 1 (lem:genie)
      ``V_n_even,
      ``G_four_le_V_n,
      ``residue_genie_of_monotone,
      ``residue_genie_bound,
      -- Lemma 2 (lem:cumulative) & Corollary 1 (cor:four)
      ``cumulative_link_bound,
      ``cumulative_link_bound_mono,
      ``cumulative_link_bound_four_level,
      ``four_level_relaxation,
      -- Lemma 3 (lem:split)
      ``supermodular_split,
      ``T_split_le_T_four,
      -- Proposition 1 (prop:ceiling)
      ``eta_le_bound,
      ``two_point_ceiling,
      ``two_point_coupling_ceiling,
      -- Lemma 4 (lem:mesh)
      ``residue_mesh_G_bound,
      ``residue_mesh_weight_bound,
      -- Lemma 5 (lem:curv)
      ``F_bin_second_deriv_le,
      ``F_bin_taylor_upper,
      -- Lemma 6 (lem:rounding)
      ``grid_rounding_mean,
      ``grid_rounding_var,
      ``grid_rounding_gap_values,
      ``grid_rounding_gap_mean_var,
      ``grid_rounding_cost_bound,
      -- Lemma 7 (lem:mono)
      ``dl_integrand_mono_A1,
      ``dl_integrand_mono_B,
      ``dl_integrand_anti_A,
      ``dr_integrand_mono_B1,
      ``dr_integrand_mono_A,
      ``dr_integrand_anti_B,
      -- Proposition 2 (prop:finite)
      ``Phi_sub_le_G_four,
      ``finite_reduction
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
