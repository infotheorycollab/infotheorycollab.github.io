import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.Params
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.CitedInputs
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.GaussianMGF
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.SatoAndStrongSecrecy
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.TruncatedPoisson
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.GaussianHelper
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.ReverseDegraded
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.DegradedSide
import Lean.Util.CollectAxioms

/-!
# Local Secrecy Capacity Near Degradation for the Gaussian Wiretap Channel With a Helping Jammer

Guarded top-level Lean 4 entry module for `paper/gaussian-wiretap-helper-jammer/main.tex`,
covering every numbered theorem, lemma, and proposition:

* **Lemma 1 (`lem:sato`)**: `lemma1_sato_general`, `lemma1_sato_ktau`, `sato_jensen_average`
* **Lemma 2 (`lem:strong-secrecy`)**: `lemma2_part1_memoryless`, `lemma2_part2_gaussian_mac`,
  `mgf_exponential_decay`
* **Lemma 3 (`lem:gauss-mgf`, Appendix A)**: `lemma3_gauss_mgf`, `lemma3_gauss_mgf_deriv`
* **Theorem 1 (`thm:rev-deg`)**: `theorem1_converse`, `theorem1_achievability`, `theorem1_rev_deg`,
  backed by truncated-Poisson Steps A–D (`truncPoisVar_lt_mean`, `truncPois_strict_power_slack`,
  `gauss_tail_chernoff`, `gauss_chisq_integral`, `chisq_exp_bound`,
  `truncPois_fourth_moment_le`, `binomial_cond_var`, `pois_tail_bound`, `truncPois_cond_var_lower`)
* **Theorem 2 (`thm:noiseless`)**: `theorem2_part1`, `theorem2_part2_asymp`,
  `theorem2_part2_ratio`, `theorem2_part3`
* **Theorem 3 (`thm:gaussian-helper`)**: `theorem3_part1`, `theorem3_lagrange_identity`,
  `theorem3_quad_gap_identity`, `theorem3_Gu_uniform_expansion`, `theorem3_Gu_sup_bound`,
  `theorem3_part2_converse`, `theorem3_part2_achievability`, `theorem3_part2_CG_asymp`,
  `theorem3_cubic_coeff_identity`, `theorem3_part2_deficit`
* **Proposition 1 (`prop:degraded-line`)**: `proposition1_part1`, `iid_gaussian_jamming_strictAnti`,
  `proposition1_part2`, `proposition1_part2_example`
* **Theorem 4 (`thm:degraded-off`)**: `theorem4_part1`, `theorem4_part2_delta_identity`,
  `theorem4_part2_beta`, `theorem4_part2_fixed`, `theorem4_part2_opt`,
  `theorem4_part2_asymp`, `theorem4_part3`
* **Non-vacuity witnesses for cited external literature inputs**:
  `satoFanoInput_nonvacuous`, `strongSecrecyResolvabilityInput_nonvacuous`.
-/

open Lean InfoTheory.PaperProofs.GaussianWiretapHelperJammer in
run_cmd do
  for result in [
      -- Non-vacuity of cited external inputs
      ``satoFanoInput_nonvacuous,
      ``strongSecrecyResolvabilityInput_nonvacuous,
      -- Lemma 1 (lem:sato)
      ``sato_jensen_average,
      ``lemma1_sato_general,
      ``lemma1_sato_ktau,
      -- Lemma 2 (lem:strong-secrecy)
      ``mgf_exponential_decay,
      ``lemma2_part1_memoryless,
      ``lemma2_part2_gaussian_mac,
      -- Lemma 3 (lem:gauss-mgf)
      ``lemma3_gauss_mgf,
      ``lemma3_gauss_mgf_deriv,
      -- Truncated-Poisson Steps A-D
      ``truncPoisVar_lt_mean,
      ``truncPois_strict_power_slack,
      ``gauss_tail_chernoff,
      ``gauss_chisq_integral,
      ``chisq_exp_bound,
      ``truncPois_fourth_moment_le,
      ``truncPois_cond_binomial,
      ``binomial_cond_var,
      ``pois_tail_bound,
      ``truncPois_cond_var_lower,
      -- Theorem 1 (thm:rev-deg)
      ``theorem1_converse,
      ``theorem1_achievability,
      ``theorem1_rev_deg,
      -- Theorem 2 (thm:noiseless)
      ``theorem2_part1,
      ``theorem2_part2_asymp,
      ``theorem2_part2_ratio,
      ``theorem2_part3,
      -- Theorem 3 (thm:gaussian-helper)
      ``g_1_at_opt,
      ``theorem3_part1,
      ``theorem3_lagrange_identity,
      ``theorem3_quad_gap_identity,
      ``theorem3_Gu_uniform_expansion,
      ``theorem3_Gu_sup_bound,
      ``theorem3_part2_converse,
      ``theorem3_part2_achievability,
      ``theorem3_part2_CG_asymp,
      ``theorem3_cubic_coeff_identity,
      ``theorem3_part2_deficit,
      -- Proposition 1 (prop:degraded-line)
      ``iid_gaussian_jamming_strictAnti,
      ``proposition1_part1,
      ``proposition1_part2,
      ``proposition1_part2_example,
      -- Theorem 4 (thm:degraded-off)
      ``theorem4_part1,
      ``theorem4_part2_delta_identity,
      ``theorem4_part2_beta,
      ``theorem4_part2_fixed,
      ``theorem4_part2_opt,
      ``theorem4_part2_asymp,
      ``theorem4_part3] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
