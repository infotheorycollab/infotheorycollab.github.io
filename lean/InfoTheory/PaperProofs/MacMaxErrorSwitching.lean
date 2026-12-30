import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.Basic
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SolvableSeries
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SwitchingCommon
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SolvableNoisyConverse
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SolvableNoisy
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.NoisyRayApproximation
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.DetCoset
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.DetCosetChief
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SixLetterBoundary
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.PathOperational
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.PathCosetHull
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.LowerSemicomp
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.MacCertificateSearch
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.K3Corner

/-!
# Maximal-Error Capacity of Algebraic Switching Multiple-Access Channels and Ray Computability

Entry module for the Note Preprint `mac-maximal-error-switching`.
Re-exports and axiom-guards every numbered Lemma, Theorem, Proposition, and Corollary in the
manuscript against the frozen objects `IsMacMaxErrorAchievable` and `macMaxErrorRayCapacity`
of `InfoTheory.Problems.MacDeterministicMaximalErrorCapacity`:

* **Lemma 1 (`lem:basic`):** `macMaxError_downward_closed`, `macMaxError_approx_timesharing`,
  `convex_closure_macMaxErrorRegion`, `macMaxErrorRayCapacity_closure`,
  `macMaxError_det_zero_error`, `closure_macMaxErrorRegion_subset_macOperationalRegion`.
* **Theorem 1 (`thm:solvable-noisy`):** `exists_elemAbelianSeries`,
  `ElemAbelianSeries.conj_cancel_identity`, `noisyGroupQuotientMAC_converse`,
  `solvableGroupSwitching_cl_max_eq_avg`, `solvableGroupSwitching_rayCapacity_maximum`,
  `approximateSwitchingRay_of_rational_transitions`.
* **Theorem 2 (`thm:det-coset`) & Corollary 1 (`cor:small-sdmac`):**
  `detCosetMAC_converse`, `ElemAbelianSeries.coset_index_telescope`,
  `detCosetSwitching_solvable_subgroup`, `exists_chiefSeries`,
  `ChiefSeries.normal_index_telescope`, `detCosetSwitching_chief_series_normal`,
  `det_mac_relabel_eq`, `regularSdMac_card_le_five`.
* **Proposition 1 (`prop:p4`):** `sixMac_eq_p4Mac`, `p4_operationalRegion_eq_avgRegion`,
  `p4AvgRegion_max_sumRate`, `p4_single_letter_coset_obstruction`, `p4_cosetHull_sumRate_max`,
  `p4_two_letter_coset_lift`, `six_maximalClosure_sumRate_attainment`, `p4_two_letter_closure_corner`,
  `p4_length3_zero_error_max`, `p4_exact_R2_one_iff`.
* **Theorem 3 (`thm:lower-semicomp`):** `card_hammingBall_le`, `exists_gv_outer_code`,
  `isMacMaxErrorAchievable_of_noisy_finite_code`, `macMaxErrorRayCapacity_gt_iff_finite_cert`,
  `signedMacCertificateSearch_partrec`, `signedMacCertificateSearch_correct`,
  `validMacRayCapacity_signed_promise_iff_upper_semicomputable`.
* **Theorem 4 (`thm:k3-corner`):** `edgePartitionMac_exact_corner_eq_log_theta`,
  `edgePartitionMac_closure_corner_lim`, `k3_shannonCapacity_eq_one`, `k3_log_shannonCapacity_eq_zero`,
  `k3_closure_corner_lower`, `k3_closure_corner_upper`.
-/

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

run_cmd do
  for result in [
      -- Lemma 1
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.macMaxError_downward_closed,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.macMaxError_approx_timesharing,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.convex_closure_macMaxErrorRegion,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.macMaxErrorRayCapacity_closure,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.macMaxError_det_zero_error,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.closure_macMaxErrorRegion_subset_macOperationalRegion,
      -- Theorem 1
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.exists_elemAbelianSeries,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.ElemAbelianSeries.conj_cancel_identity,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.noisyGroupQuotientMAC_converse,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.solvableGroupSwitching_cl_max_eq_avg,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.solvableGroupSwitching_rayCapacity,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.solvableGroupSwitching_rayCapacity_maximum,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.approximateSwitchingRay_of_rational_transitions,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.switchingRayPromiseDecision_correct,
      -- Theorem 2 & Corollary 1
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.detCosetMAC_converse,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.ElemAbelianSeries.coset_index_telescope,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.detCosetSwitching_solvable_subgroup,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.exists_chiefSeries,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.ChiefSeries.normal_index_telescope,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.detCosetSwitching_chief_series_normal,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.det_mac_relabel_eq,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.regularSdMac_card_le_five,
      -- Proposition 1
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.sixMac_eq_p4Mac,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.p4_operationalRegion_eq_avgRegion,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.six_operationalRegion_eq_avgRegion,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.p4AvgRegion_max_sumRate,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.p4_single_letter_coset_obstruction,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.p4_single_letter_coset_sumRate_le_two,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.p4_cosetHull_sumRate_max,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.p4_two_letter_coset_lift,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.p4_two_letter_sumRate_ge,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.six_maximalClosure_sumRate_attainment,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.p4_two_letter_closure_corner,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.p4_length3_zero_error_max,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.p4_exact_R2_one_iff,
      -- Theorem 3
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.card_hammingBall_le,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.exists_gv_outer_code,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.isMacMaxErrorAchievable_of_noisy_finite_code,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.macMaxErrorRayCapacity_gt_iff_finite_cert,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.promise_computable_iff_upper_semicomputable,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.signedThresholdValue_represents,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.signedMacCertificateSearch_partrec,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.signedMacCertificateSearch_correct,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.validMacRayCapacity_encode,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.validMacRayCapacity_promise_computable_iff_upper_semicomputable,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.validMacRayCapacity_signed_promise_iff_upper_semicomputable,
      -- Theorem 4
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.edgePartitionMac_exact_corner_eq_log_theta,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.closureCorner_tendsto,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.edgePartitionMac_closure_corner_lim,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.k3_shannonCapacity_eq_one,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.k3_log_shannonCapacity_eq_zero,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.k3_closure_corner_lower,
      ``InfoTheory.PaperProofs.MacMaxErrorSwitching.k3_closure_corner_upper] do
    let axioms ← Lean.collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on non-standard axiom {ax}"

end InfoTheory.PaperProofs.MacMaxErrorSwitching
