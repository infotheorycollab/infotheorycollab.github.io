import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Contact
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Conormal
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Tail
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Assembly
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Spatial
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Partition
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Clipped
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Persistence
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Signs
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Global
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.General
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Invariance
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Enlarge
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Transfer
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Asymptotic
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Bounds
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Integral
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Adjacent
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Star
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Gluing
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Dihedral
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Edge

/-! Periodization and scaling, exact simplex constant, dihedral obstruction, local identities and rigidity for the edge and vertex terms in the
three-dimensional simplex bound, and asymptotic transfer of the ridge and Zador estimates. The global integral bound remains open here. -/
namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

run_cmd do
  for result in #[``faceParameter, ``face_formula, ``bary_face, ``bary_height,
      ``primitive, ``vertex_sum, ``vertex_rigidity, ``edge_excess, ``edge_rigidity,
      ``dihedral_interval, ``dihedral_obstruction, ``regular_section,
      ``powerGap, ``power_affine, ``power_hull, ``face_to_face, ``sphere_vertex,
      ``no_extra_site, ``glue_cells, ``no_four, ``star_step, ``no_six_cells, ``star_obstruction,
      ``other_cell, ``outside_interior, ``face_neighbor, ``no_regular_edge,
      ``flag_angle, ``flagPrimitive, ``flag_algebra, ``flag_deriv, ``flagj, ``flagJ,
      ``flag_scale, ``flag_integral, ``simplex_constant, ``upperPoly, ``upperPoly_deriv,
      ``arctan_squeeze, ``roots, ``angle_enclosure, ``tau_tight, ``simplex_enclosures,
      ``scaled_change, ``zador_asymptotic, ``log_margin, ``gain_limit, ``ridge_ratio,
      ``ridgeB, ``ridgeH, ``ridgeB_pos, ``ridgeB_sq, ``ridge_kernel, ``power_integral,
      ``ridgeH_bounds, ``ridgeH_limit, ``ridgeTau, ``ridgeTau_limit, ``ridge_asymptotic,
      ``asymptotic_transfer, ``Source, ``cube, ``cube_compact, ``distortion, ``minimumMSE,
      ``periodicLift, ``code_subset, ``periodize, ``dist_scale, ``periodicMean, ``periodicMean_scale,
      ``V, ``sphereBound, ``V_pos, ``cosets, ``cosets_le, ``CubicExcess, ``optimal_scale,
      ``finite_reduction, ``volume_three, ``simplexTau, ``normalized_simplex, ``cs3d_of_excess,
      ``HasCoefficient, ``coefficient_of_excess, ``ridgeTau_pos, ``ridge_of_excess,
      ``asymptotic_of_excess, ``cell, ``cell_closed, ``cell_halfspaces, ``cell_convex,
      ``cell_neighbors, ``PeriodBasis, ``periodGroup, ``sites, ``coverRadius, ``finite_sites,
      ``bounded_dist, ``periodic_cover, ``periodic_voronoi, ``lattice_gap, ``enlarged,
      ``enlarged_group, ``enlarged_separation, ``period_reps, ``reps_exist, ``Reps.mem,
      ``tile, ``tile_floor, ``tile_measurable, ``tile_fundamental, ``mass_index, ``detVol,
      ``spatialMean, ``volume_index, ``site_period, ``mean_index, ``Separated, ``density,
      ``expand, ``Reps.pt, ``reps_cancel, ``expand_separated, ``expand_density,
      ``expand_sites, ``period_enlargement, ``Reps, ``dilation,
      ``dilated_group, ``dilated_sites, ``dilated_sep, ``change_scale, ``detVol_scale,
      ``density_scale, ``mean_scale, ``PeriodicExcess, ``detVol_pos, ``density_pos,
      ``periodic_scaling, ``unitBasis, ``unit_repr, ``unit_volume, ``unit_cube, ``unit_spatial,
      ``lift_reps, ``unrestricted_finite, ``flux, ``coefA, ``coefB, ``coefC,
      ``coefD, ``coefE, ``cutoff_polynomial, ``cutoff_neighborhood, ``cutoff_strict,
      ``radial, ``slopeR, ``radial_tangent, ``radial_differential, ``unsignedU,
      ``unsignedU_anti, ``tangent_euler, ``radial_support, ``interval_deriv, ``blend,
      ``kernelJ, ``kernelU, ``blend_pos, ``kernelJ_cont, ``kernelU_cont, ``kernelJ_deriv,
      ``flagJ_deriv, ``kernel_support, ``J_support, ``scalarH, ``scalarQ, ``H_deriv, ``scalar_vertex,
      ``secondR, ``mixedR, ``joint, ``slopeR_deriv, ``slopeR_swap_deriv, ``joint_deriv,
      ``joint_positive, ``kernelM, ``kernelM_deriv, ``kernelM_cont, ``kernelU_cont_w,
      ``mixed_flagJ, ``positive_mixed, ``kernelW, ``kernelW_deriv, ``kernelW_cont,
      ``kernelJ_cont_w, ``flagJ_W, ``flagJ_euler, ``flag_endpoint, ``endpoint_roots,
      ``endpoint_primitive, ``endpoint_J, ``endpoint_small_j, ``v_chain, ``flagJ_ode,
      ``endpoint_Ju, ``endpoint_Hu, ``endpoint_Q, ``Hu_increasing, ``Hu_negative,
      ``scalarF, ``scalarC, ``smallW, ``smallU, ``small_euler, ``derivative_identity,
      ``F_deriv, ``H_W, ``H_mixed, ``scalarC_identity, ``joint_anti, ``joint_upper,
      ``joint_lower, ``joint_integral, ``mixed_small, ``C_deriv, ``C_decreasing, ``C_endpoint,
      ``integral_lower, ``low_identity, ``low_bound, ``ScalarClaims, ``scalar_neighborhood,
      ``certified_scalars,
      ``primitive_F, ``primitive_Fu, ``edgePrimitive, ``edgeTangent, ``primitive_Q,
      ``chain_square, ``edgePrimitive_deriv, ``edge_reduction, ``cutoff_Q, ``vertex_reduction,
      ``signedB, ``signedD, ``signedG, ``signedSlope, ``signed_support, ``signed_min,
      ``signed_nonneg, ``signed_left, ``signed_right, ``signed_comparison,
      ``signed_certificate, ``obtuse_pair, ``sine_difference, ``triangle_sum,
      ``triangle_squares, ``triangle_cubes, ``triangleT, ``trig_weight, ``signed_triangle,
      ``signed_radial, ``signed_flux, ``sideValue, ``side_remainder, ``weightedFlux,
      ``edge_tangent, ``triangleT_le, ``side_cont, ``clipped_edge,
      ``EdgeData, ``areaK, ``signedZ, ``edgeW, ``edgeT, ``endFlux, ``lineFlux, ``areaK_pos,
      ``line_sum, ``end_cutoff, ``VertexData, ``cornerFlux, ``corner_sum, ``Linked,
      ``linked_flux, ``assembled_edges, ``radialP, ``radialP_deriv, ``radialP_flux,
      ``radial_tail, ``flux_w, ``flux_slope, ``facetComponent, ``facet_partial,
      ``facet_divergence, ``fieldCoeff, ``sphere_charge, ``boundary_sign, ``fieldCoeff_deriv,
      ``spaceComponent, ``space_partial, ``field_balance, ``space_divergence,
      ``facet_transport, ``cells_disjoint, ``nearest_cell, ``cell_shift, ``patch,
      ``patch_fundamental, ``patch_integral, ``cellDefect, ``cell_partition,
      ``conormal, ``conormal_formula, ``sixFacets, ``six_formula, ``six_integral,
      ``boundary_total, ``core, ``insideDefect, ``outsideDefect, ``core_closed,
      ``outside_nonneg, ``cell_split, ``clipped_partition,
      ``dense_nonzero, ``Exclusion, ``genericSet, ``generic_dense, ``nearest_shift,
      ``moving_distance, ``moving_mean, ``det_analytic, ``liftEntry, ``liftDiff,
      ``liftDiff_analytic, ``shifted, ``shifted_analytic, ``positionTest, ``test_analytic,
      ``xyz, ``samples, ``sample, ``test_one, ``test_two, ``test_three, ``test_four,
      ``exclusion, ``inPosition, ``position_dense, ``tuple_test, ``position_distinct,
      ``position_sep, ``LocalPosition, ``LongPeriod, ``position_lift, ``transfer_generic,
      ``periodic_of_position, ``test_independent, ``test_affine, ``test_cutoff,
      ``test_cosphere, ``shell, ``shell_test, ``shell_bound, ``cutoff_independent,
      ``shell_cutoff] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
