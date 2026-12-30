import Lean
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.Krawtchouk
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.DelsarteLP
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.SubharmonicPerron
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.EllipticIntegrals
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.EllipticCurvature
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.EllipticPotential
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryDef
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryLaplace
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryZeros
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryBasis
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryResolvent
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryCompleteness
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryHeatKernel
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.FourierLaplace
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AirySignConverse
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AirySignConverseMain
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AirySharpnessWitness
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.FixedLineBenchmark
import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.MassLeakage

/-!
# Sharp Airy-Zero Second-Order Lower Bound for Delsarte's Binary Linear Program

Top-level entry point and axiom audit for all analytical results formalized from
`paper/delsarte-lp-airy-second-order/main.tex`:

- **Preliminaries (Krawtchouk & Delsarte LP duality):**
  `normKrawtchouk_orthogonality`, `normKrawtchouk_parity`, `normKrawtchouk_exp_transform`,
  `boxEvenLP_attained`, `boxEvenLP_strong_duality`, `boxEvenLP_ge_of_leakage`,
  `capped_even_primal_of_boxEvenLP`.
- **Lemma 1 (Airy-squared Laplace, Abel, and Dirichlet Airy heat kernel):**
  `airy_sq_laplace`, `airy_sq_abel`, `airy_heat_kernel_pointwise`, `airy_heat_kernel_bound`.
- **Theorem 1 (Sharp 1-D Airy Sign Uncertainty + explicit L¹ witnesses):**
  `airy_sign_uncertainty_converse`, `airy_sign_uncertainty_sharpness`.
- **Theorem 2 (Elliptic derivative, closed-form cubic curvature, unconditional strip monotonicity):**
  `salmonRate_hasDerivAt`, `salmonRate_C1`, `cubicCurvature_pos`,
  `tendsto_cubicCurvature_zero`, `tendsto_cubicCurvature_one`,
  `Fs_uniform_cubic_remainder`, `perronEnvelope_lipschitz`,
  `perronEnvelope_isSubharmonic`, `perronEnvelope_strip_monotonicity`.
- **Lemma 2 (Uniform Mass Leakage on the Airy Scale, conditional on Hypothesis 1):**
  `coeff_bounds_of_dual`, `mass_leakage_lemma`.
- **Theorem 3 (Sharp Airy-Zero Second-Order Lower Bound & Capped Primal Feasibility,
  conditional on Hypothesis 1):**
  `delsarte_lp_airy_second_order_lower_bound`, `delsarte_lp_capped_even_primal`.
- **Proposition 2 (Fixed-Line Fourier Triangle-Inequality Benchmark, conditional on Hypothesis 1):**
  `fixed_line_benchmark`.
-/

open Lean InfoTheory.PaperProofs.DelsarteLpAirySecondOrder in
run_cmd do
  for result in [
      -- Preliminaries: Krawtchouk identities & box-constrained even-support Delsarte LP duality
      ``normKrawtchouk_orthogonality,
      ``normKrawtchouk_parity,
      ``normKrawtchouk_exp_transform,
      ``boxEvenLP_attained,
      ``boxEvenLP_strong_duality,
      ``boxEvenLP_ge_of_leakage,
      ``capped_even_primal_of_boxEvenLP,
      -- Lemma 1 (lem:heat)
      ``airy_sq_laplace,
      ``airy_sq_abel,
      ``airy_heat_kernel_pointwise,
      ``airy_heat_kernel_bound,
      -- Theorem 1 (thm:airy)
      ``airy_sign_uncertainty_converse,
      ``airy_sign_uncertainty_sharpness,
      -- Theorem 2 (thm:elliptic)
      ``salmonRate_hasDerivAt,
      ``salmonRate_C1,
      ``cubicCurvature_pos,
      ``tendsto_cubicCurvature_zero,
      ``tendsto_cubicCurvature_one,
      ``Fs_uniform_cubic_remainder,
      ``perronEnvelope_lipschitz,
      ``perronEnvelope_isSubharmonic,
      ``perronEnvelope_strip_monotonicity,
      -- Lemma 2 (lem:leakage)
      ``coeff_bounds_of_dual,
      ``mass_leakage_lemma,
      -- Theorem 3 (thm:delsarte)
      ``delsarte_lp_airy_second_order_lower_bound,
      ``delsarte_lp_capped_even_primal,
      -- Proposition 2 (prop:fixedline)
      ``fixed_line_benchmark
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
