import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Region
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Face
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.SumRate
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.CeoParams
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Scheme
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Numerics
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Witness
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.NegFamily
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.PosFamily
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.CornerGenie
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.GapBounds
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.GapExtras
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.CitedInputs
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.GapTheorems
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.OuterSound
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.JointHull

/-!
# Single-letter non-Gaussian separation and uniform rate-region gaps in the correlated-noise
quadratic Gaussian CEO problem

Guarded entry module for `paper/gaussian-ceo-correlated-noise/main.tex`.

* **Lemma 1** (`lem:reduction`, algebra): `ceo_H_pos`, `ceoDelta_pos`, `ceoDelta_eq_det`,
  `ceo_k_lt_v`, `ceo_lmmse_weights`, `ceo_posterior_mean_eq`, `ceoD0_eq`, `ceoD0_pos`,
  `ceoD0_lt_s`, `ceoR_lt_one`, `ceoR_sq`, `ceoC_sq`, `ceo_r_sub_c_pos`, `ceo_pos_regime`,
  `ceo_pos_rc_lt`, `ceo_pos_rc_antitone`, `ceo_neg_regime`.
* **Lemma 2** (`lem:btg_face`): `gaussBTPoints_sum_ge`, `RBTG_sum_ge` (part (a));
  `mem_of_face`, `mem_cornerA`, `mem_cornerB`, `mem_of_trichotomy`, `dCornerB_eq`, `dBalance_le`
  (part (b)).
* **Theorem 1** (`thm:single_letter`): `scheme_mem` (general `M ≥ 4`, `k > 0`), with
  `exists_offsets_distortion`, `integral_err_sq`, `gauss_sq_tail_le`, `std_sq_tail_le`,
  `idx_entropy_bounds`, `entropy_diff_le`, `shannonEntropy_le_of_separated`; constants
  `gamma0_le`, `hBar_le`, `two_Rsum_eq`, `Rstar_mem`; part (a) `neg_family_gap`,
  `neg_separation`, `pos_family_gap`, `pos_separation`; part (b) `witnessA`, `witnessB`.
* **Lemma 4** (`lem:outer`): cited hypotheses `EpiOuterBounds`, `GenieOuterBound`,
  `DegradedOuterBound` (non-vacuity `epiOuterBounds_nonvacuous`, `genieOuterBound_nonvacuous`,
  `degradedOuterBound_nonvacuous`); consistency with the inner bound: every Gaussian
  Berger–Tung point satisfies all three (`gaussBTPoints_outer_sound`, `outer_sound_xy`);
  part (c) algebra `c2_over_V_eq`, `c2_over_V_lt`.
* **Lemma 3** (`lem:joint`, joint-`(R₁,R₂,D)` hull): `jointRBTG`, `RBTG_subset_jointRBTG`,
  `jointRBTG_sum_ge`, `jointRBTG_sum_ge_of_lam`, `jointRBTG_sum_ge_of_log`,
  `lam_mul_le_of_poly`, `jointRBTG_sum_lb`; applications (a)–(d) `witnessA_joint`, `witnessB_joint`, `neg_family_gap_joint`,
  `neg_separation_joint`, `kp_gap_instance_joint`, `kp_gap_neg_joint`, `kp_gap_pos_joint`.
* **Theorem 2** (`thm:gap`): (a) `kp_shift_lb`, `kp_gap_instance`, `kp_gap_neg`, `kp_gap_pos`;
  (b) `genie_shift_mem`, `genie_shift_neg`; (c) `uniform_shift_mem`, `uniform_shift_pos`.
* **Proposition 2** (`prop:asym`): `asym_shift_memA`, `asym_shift_memB`, `one_sided_memA`,
  `one_sided_memB`, `rho_half_invariants`.
* **Lemma 5** (`lem:cornerA_genie`): `cornerA_le_of_genie`.
-/

open Lean InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise in
run_cmd do
  for result in [
      -- Lemma 1
      ``ceo_H_pos, ``ceoDelta_pos, ``ceoDelta_eq_det, ``ceo_k_lt_v, ``ceo_lmmse_weights,
      ``ceo_posterior_mean_eq, ``ceoD0_eq, ``ceoD0_pos, ``ceoD0_lt_s, ``ceoR_lt_one, ``ceoR_sq,
      ``ceoC_sq, ``ceo_r_sub_c_pos, ``ceo_pos_regime, ``ceo_pos_rc_lt, ``ceo_pos_rc_antitone,
      ``ceo_neg_regime,
      -- Lemma 2
      ``gaussBTPoints_sum_ge, ``RBTG_sum_ge, ``mem_of_face, ``mem_cornerA, ``mem_cornerB,
      ``mem_of_trichotomy, ``dCornerB_eq, ``dBalance_le,
      -- Theorem 1
      ``scheme_mem, ``exists_offsets_distortion, ``integral_err_sq, ``gauss_sq_tail_le,
      ``std_sq_tail_le, ``idx_entropy_bounds, ``entropy_diff_le, ``shannonEntropy_le_of_separated,
      ``gamma0_le, ``hBar_le, ``two_Rsum_eq, ``Rstar_mem, ``neg_family_gap, ``neg_separation,
      ``pos_family_gap, ``pos_separation, ``witnessA, ``witnessB,
      -- Lemma 3
      ``epiOuterBounds_nonvacuous, ``genieOuterBound_nonvacuous, ``degradedOuterBound_nonvacuous,
      ``c2_over_V_eq, ``c2_over_V_lt, ``gaussBTPoints_outer_sound, ``outer_sound_xy,
      -- joint hull
      ``RBTG_subset_jointRBTG, ``jointRBTG_sum_ge, ``jointRBTG_sum_ge_of_lam,
      ``jointRBTG_sum_ge_of_log, ``lam_mul_le_of_poly, ``witnessA_joint, ``witnessB_joint,
      ``neg_family_gap_joint, ``neg_separation_joint, ``kp_gap_instance_joint,
      ``kp_gap_neg_joint, ``kp_gap_pos_joint,
      -- Theorem 2
      ``kp_shift_lb, ``kp_gap_instance, ``kp_gap_neg, ``kp_gap_pos, ``genie_shift_mem,
      ``genie_shift_neg, ``uniform_shift_mem, ``uniform_shift_pos,
      -- Proposition 2
      ``asym_shift_memA, ``asym_shift_memB, ``one_sided_memA, ``one_sided_memB,
      ``rho_half_invariants,
      -- Lemma 4
      ``cornerA_le_of_genie] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

/-! Second guard: every theorem declared anywhere in this paper's namespace (including all
helper lemmas of the support modules) uses only the three standard axioms. -/
open Lean in
run_cmd do
  let env ← getEnv
  let pre := `InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
  let mut nThm : Nat := 0
  for (name, info) in env.constants.map₁.toList do
    if pre.isPrefixOf name then
      if let .thmInfo _ := info then
        nThm := nThm + 1
        let axioms ← collectAxioms name
        let extra := axioms.filter fun ax =>
          !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
        unless extra.isEmpty do
          throwError "{name} depends on disallowed axioms: {extra}"
  if nThm < 100 then
    throwError "namespace sweep found only {nThm} theorems"
  logInfo m!"axiom sweep passed for {nThm} theorems"
