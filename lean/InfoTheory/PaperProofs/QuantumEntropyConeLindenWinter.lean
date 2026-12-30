import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.CitedInputs
import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.BoundaryGeometry
import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.SpectralTails
import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.TangentCone
import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.OperationalObstructions

/-!
# Spectral-Tail, Tangent-Cone, and Operational Obstructions to Approximating the Linden–Winter Extreme Rays

Guarded entry module for `paper/quantum-entropy-cone-linden-winter/main.tex`:

- **Section II (Ray Extremality):**
  - `rayI_extreme`, `rayII_extreme`
- **Proposition 1 (`prop:lw-nonlin`):**
  - Part (1): `lw_deficit_identity`, `matus_k1_eq_zy`, `matus_value_rays`
  - Part (2): `pdelta_zero_cmi_and_mi`, `pdelta_quantitative_bounds`,
    `refute_linear_robustness`, `modulus_lower_bound`
- **Proposition 2 (`prop:inner-sep`):**
  - Part (1): `vamos_rayI_decomp`, `vamos_in_closure_of_rayI`
  - Part (2): `ingleton_E_identities`, `F1_to_F4_nonneg_on_S5_vamos`, `F1_to_F4_min_on_rays`
  - Part (3): `phiBasis_hamming_ge_three`, `psi14Basis_hamming_ge_three`,
    `phi_state_exact_formulas`, `phi_one_sixth_witness`, `psi14_witness`
- **Lemma 1 (`lem:inf-markov`):**
  - `countable_markov_decomposition`
- **Theorem 1 (`thm:inf-dm`):**
  - `inf_dim_double_markov_ingleton`
- **Theorem 2 (`thm:residual-cone`):**
  - `aligned_tail_bound`, `pinch_error_bound`, `residual_cone_decomposition`
- **Theorem 3 (`thm:spectral-tails`):**
  - `spectral_tails_zero_cluster_entropy`, `spectral_tails_rank_lower_bound`,
    `spectral_tails_renyi_bound`, `spectral_tails_renyi_divergence`
- **Theorem 4 (`thm:product-exp`):**
  - `frobenius_residual_bound`, `interlacing_entropy_diff_bound`, `product_exp_const_lt_seven`,
    `product_state_entropy_expansion`, `product_overlap_maximizer_zero_singletons`
- **Theorem 5 (`thm:tangent-cone`):**
  - `tangent_cone_subpoly_dist`, `ghz_cut_ingleton_nonneg`, `tangent_cone_subpoly_sharpness`
- **Theorem 6 (`thm:ray-separation`):**
  - `witness_LI_LII_properties`, `ray_quantitative_separation`, `superpolynomial_dimension_growth`
- **Theorem 7 (`thm:bottleneck`):**
  - `bottleneck_and_two_output_bounds`, `bottleneck_uniform_error`
- **Theorem 8 (`thm:agreement`):**
  - `agreement_converse_general`, `agreement_converse_exact`,
    `agreement_intersection_prob_lb`, `classical_agreement_k_cubed`,
    `classical_agreement_general_N`
- **Theorem 9 (`thm:operational-sep`):**
  - `operational_sep_marginals`, `operational_sep_channel_uncertainty`,
    `operational_sep_pair_sum`, `operational_sep_tensorization`,
    `operational_sep_extension_impossibility`
- **Non-vacuity witnesses for cited literature interfaces:**
  - `petzCarboneJencovaInput_nonempty`, `productCutInterlacing_nonempty`,
    `bertaUncertaintyRel_nonempty`, `doubleMarkovRegisterData_nonempty`
-/

open Lean InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter in
run_cmd do
  for result in [
      -- Non-vacuity of cited literature interfaces
      ``petzCarboneJencovaInput_nonempty,
      ``productCutInterlacing_nonempty,
      ``bertaUncertaintyRel_nonempty,
      ``doubleMarkovRegisterData_nonempty,
      -- Section II: Ray extremality
      ``rayI_extreme,
      ``rayII_extreme,
      -- Proposition 1
      ``lw_deficit_identity,
      ``matus_k1_eq_zy,
      ``matus_value_rays,
      ``pdelta_zero_cmi_and_mi,
      ``pdelta_quantitative_bounds,
      ``refute_linear_robustness,
      ``modulus_lower_bound,
      -- Proposition 2
      ``vamos_rayI_decomp,
      ``vamos_in_closure_of_rayI,
      ``ingleton_E_identities,
      ``F1_to_F4_nonneg_on_S5_vamos,
      ``F1_to_F4_min_on_rays,
      ``phiBasis_hamming_ge_three,
      ``psi14Basis_hamming_ge_three,
      ``phi_state_exact_formulas,
      ``phi_one_sixth_witness,
      ``psi14_witness,
      -- Lemma 1 & Theorems 1–3
      ``countable_markov_decomposition,
      ``inf_dim_double_markov_ingleton,
      ``aligned_tail_bound,
      ``pinch_error_bound,
      ``residual_cone_decomposition,
      ``spectral_tails_zero_cluster_entropy,
      ``spectral_tails_rank_lower_bound,
      ``spectral_tails_renyi_bound,
      ``spectral_tails_renyi_divergence,
      -- Theorems 4–6
      ``frobenius_residual_bound,
      ``interlacing_entropy_diff_bound,
      ``product_exp_const_lt_seven,
      ``product_state_entropy_expansion,
      ``product_overlap_maximizer_zero_singletons,
      ``tangent_cone_subpoly_dist,
      ``ghz_cut_ingleton_nonneg,
      ``tangent_cone_subpoly_sharpness,
      ``witness_LI_LII_properties,
      ``ray_quantitative_separation,
      ``superpolynomial_dimension_growth,
      -- Theorems 7–9
      ``bottleneck_and_two_output_bounds,
      ``bottleneck_uniform_error,
      ``agreement_converse_general,
      ``agreement_converse_exact,
      ``agreement_intersection_prob_lb,
      ``classical_agreement_k_cubed,
      ``classical_agreement_general_N,
      ``operational_sep_marginals,
      ``operational_sep_channel_uncertainty,
      ``operational_sep_pair_sum,
      ``operational_sep_tensorization,
      ``operational_sep_extension_impossibility] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
