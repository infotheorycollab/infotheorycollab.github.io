import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.Threshold
import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.TruncatedRows
import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.InverseTerms
import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.Family
import Lean

/-! Proof checks for the single-duplication run-length channel. -/

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

run_cmd do
  for result in #[``duplicationRow_atom, ``duplicationRow_top_atom, ``duplicationRow_pgf,
      ``duplicationRow_mean, ``strict_rate_of_exclusive_atom, ``duplication_strict_truncation_step,
      ``truncatedCapacity_attained, ``truncatedCapacity_strict_succ, ``truncatedCapacity_one,
      ``inverse_rationalization, ``inverseD_scale,
      ``inverseJ_bounds, ``inversePole_integrand_bounds,
      ``duplicationPGF_principalInverse, ``criticalRoot_pos, ``poleRadius_at_criticalRoot,
      ``poleRadius_strictAnti, ``poleRadius_le_branch_iff, ``criticalRoot_lt_one,
      ``threshold_log_strict,
      -- Proposition 1 (optimal law: existence, uniqueness, infinite support, KKT)
      ``exists_unique_opt, ``exists_opt, ``opt_unique, ``opt_infinite, ``opt_out_pos, ``kkt_le,
      ``kkt_eq, ``opt_mass_le, ``cap_lower, ``cap_le_log_two, ``cap_pos, ``rate_le_cap,
      -- Lemma 1 (entropy lift, Hausdorff moments, root, duality)
      ``bL_row, ``bL_zero, ``bL_cm, ``moment_rep, ``bL_antitone, ``Zf_strictMono, ``exp_bL_ge,
      ``ebL_le, ``exists_unique_root,
      ``row_div, ``cap_le_U, ``duality_id, ``cap_eq_U_iff, ``root_ge_half,
      -- Lemma 2 (inverse coefficients)
      ``Binv_out, ``Binv_unique, ``pmf_eq_Binv, ``exact_iff, ``beta_out, ``beta_scaled,
      ``Binv_mix, ``Binv_geo_eq, ``beta_lower, ``beta_upper_even, ``Ssum_le, ``Ssum_ge,
      ``cat_upper, ``cat_lower, ``Dc_scale, ``Dc_mono, ``ttc_ge, ``Jc_ge, ``Jc_le, ``Binv_pos,
      ``Binv_neg, ``Dc_ge_one_iff, ``bb_ge_iff, ``Cn_bounds, ``beta_Cn,
      -- Theorem 1 (exact capacity criterion)
      ``phase_transition, ``exact_regime, ``loose_regime, ``crossing_iff,
      -- Proposition 2 (the Cheraghchi-Ribeiro family and the published bound)
      ``row_div_Yl, ``family_gibbs, ``family_bound, ``family_bound_eq, ``Binv_smul, ``Yl_Binv,
      ``family_output_iff, ``fixed_mean_exact, ``fixed_output_mean, ``nu_surj, ``famSI_eq,
      ``famB_spec, ``root_admissible, ``nu_surj_from] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
