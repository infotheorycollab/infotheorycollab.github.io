import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Basic
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Duality
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Schmidt
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.TwoSpike
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.PovmReduction
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.QutritBound
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.RankTwoAndDominance
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.OrbitLocalMin

/-!
# POVM Reductions, Spectral Bounds, and Orbit-Minimization Separability for Absolute Separability

Guarded entry module for `paper/absolute-separability-povm-bounds/main.tex`
(full §1.6 closure of all 9 analytical numbered results + Appendix A):

- **Spectral Duality & Schmidt Foundations:**
  `isSeparable_iff_blockPositive_dual`, `forall_unitary_trace_nonneg_iff_eigDesc_eigAsc`,
  `isAbsSeparable_iff_spectral_duality`, `exists_schmidt_decomp`,
  `vidal_tarrach_pure_sep`, `vidal_tarrach_mu1_neg`
- **Proposition 1 (`prop:twospike`):**
  `prop_twospike_appt_iff`, `prop_twospike_as_eq_appt_iff`
- **Lemma 1 (`lem:offdiag`):**
  `blockPositive_diag_posSemidef`, `blockPositive_offdiag_traceNorm_le`
- **Corollary 1 (`cor:cas`):**
  `blockPositive_traceNorm_le`, `blockPositive_negPartTrace_le`, `cas_ratio_isAbsSeparable`
- **Theorem 1 (`thm:povm`):**
  `povmElem_posSemidef`, `povmElem_sum_eq_diag`, `povm_matrix_reduction`
- **Lemma 2 (`lem:hollow`):**
  `hollow_symmetric_lambdaMax_le`
- **Theorem 2 (`thm:qutrit`) & Appendix A (`app:ravi`):**
  `schur_deg3`, `ravi_schur_ineq`, `qutrit_balanced_povm_sum_le`,
  `qutrit_balanced_povm_equality_witness`, `qutrit_rank2_projector_bound`,
  `qutrit_mu1_add_mu2_neg_le`, `qutrit_fourierBalanced_isAbsSeparable`,
  `qutrit_3x3_benchmarks`
- **Theorem 3 (`thm:rank2`):**
  `rank2_povm_sum_le`, `rank2_povm_lambdaMax_le`, `rank2_general_dual_ellipse`,
  `m4_dual_ellipse_and_sum_bound`, `m4_twoSpike_isAbsSeparable`, `m4_4x4_benchmarks`
- **Proposition 2 (`prop:dominance`):**
  `dominance_m2_dual`, `dominance_m2_primal`, `dominance_m_ge_5_dual`,
  `dominance_m_ge_5_primal`, `dominance_m3_dual`, `dominance_m3_primal`
- **Theorem 4 (`thm:orbit`) & Singular-PT Corollary:**
  `thm_orbit_local_min_separable`, `cor_appt_singular_pt_separable`
-/

open Lean InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds in
run_cmd do
  for result in [
      -- Spectral duality & Schmidt foundations
      ``isSeparable_iff_blockPositive_dual,
      ``forall_unitary_trace_nonneg_iff_eigDesc_eigAsc,
      ``isAbsSeparable_iff_spectral_duality,
      ``exists_schmidt_decomp,
      ``vidal_tarrach_pure_sep,
      ``vidal_tarrach_mu1_neg,
      -- Proposition 1 (prop:twospike)
      ``prop_twospike_appt_iff,
      ``prop_twospike_as_eq_appt_iff,
      -- Lemma 1 (lem:offdiag)
      ``blockPositive_diag_posSemidef,
      ``blockPositive_offdiag_traceNorm_le,
      -- Corollary 1 (cor:cas)
      ``blockPositive_traceNorm_le,
      ``blockPositive_negPartTrace_le,
      ``cas_ratio_isAbsSeparable,
      -- Theorem 1 (thm:povm)
      ``povmElem_posSemidef,
      ``povmElem_sum_eq_diag,
      ``povm_matrix_reduction,
      -- Lemma 2 (lem:hollow)
      ``hollow_symmetric_lambdaMax_le,
      -- Theorem 2 (thm:qutrit) & Appendix A (app:ravi)
      ``schur_deg3,
      ``ravi_schur_ineq,
      ``qutrit_balanced_povm_sum_le,
      ``qutrit_balanced_povm_equality_witness,
      ``qutrit_rank2_projector_bound,
      ``qutrit_mu1_add_mu2_neg_le,
      ``qutrit_fourierBalanced_isAbsSeparable,
      ``qutrit_3x3_benchmarks,
      -- Theorem 3 (thm:rank2)
      ``rank2_povm_sum_le,
      ``rank2_povm_lambdaMax_le,
      ``rank2_general_dual_ellipse,
      ``m4_dual_ellipse_and_sum_bound,
      ``m4_twoSpike_isAbsSeparable,
      ``m4_4x4_benchmarks,
      -- Proposition 2 (prop:dominance)
      ``dominance_m2_dual,
      ``dominance_m2_primal,
      ``dominance_m_ge_5_dual,
      ``dominance_m_ge_5_primal,
      ``dominance_m3_dual,
      ``dominance_m3_primal,
      -- Theorem 4 (thm:orbit) & Singular-PT Corollary
      ``thm_orbit_local_min_separable,
      ``cor_appt_singular_pt_separable] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
