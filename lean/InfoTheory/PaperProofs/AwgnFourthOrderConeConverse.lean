import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Defs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CitedInputs
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapAsymptotics
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ConstantDelta
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Calibration
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.GaussianProps
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.PartialCovering
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CapBijection
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ConeDeriv
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ExcessErrorIdentity
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ChiSqIBP
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.LocalLimit
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.Converse
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.RandomCoding
import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.ConeExpansion

/-!
# Partial Sphere Coverings and the Fourth-Order Constant of Shannon's Cone Bound

Guarded entry module for `paper/awgn-fourth-order-cone-converse/main.tex`
(full §1.6 closure of all analytical theorems, propositions, lemmas, corollaries,
and Appendix D):

- **Theorem 1 (`thm:cover`):**
  `theorem1_partial_covering`, `theorem1_exp_neg_two_profile`, `twoexp_identity`
- **Theorem 2 (`thm:main`):**
  `theorem2_converse_eventually`, `theorem2_converse`, `theorem2_converse_real`,
  `theorem2_converse_max_eventually`, `theorem2_converse_max`
- **Corollary 1 (`cor:main`):**
  `corollary1_relative`, `corollary1_absolute`,
  `corollary1_max_relative`, `corollary1_max_absolute`
- **Corollary 2 (`cor:cond`):**
  `corollary2_conditional_relative`, `corollary2_conditional_absolute`
- **Proposition 1 (`prop:delta`):**
  `proposition1_unique_root`, `proposition1_delta_closed_form`
  (numerical enclosures of `t₀` and `Δ` are independently certified in interval
  and exact rational arithmetic)
- **Proposition 2 (`prop:calib`):**
  `proposition2_part_a`, `proposition2_part_b`
- **Proposition 3 (`prop:ach`):**
  `proposition3_random_coding_limit`, `proposition3_achievability_eventually`,
  `proposition3_achievability`
- **Lemma 1 (`lem:caps`):**
  `lemma1_part_a_bound`, `lemma1_part_a_tendsto`, `lemma1_part_b`, `lemma1_part_c`
- **Lemma 2 (`lem:identity`):**
  `lemma2_g_div_M_eq_deriv`, `lemma2_excess_error_identity`
- **Lemma 3 (`lem:local`):**
  `lemma3_part_a`, `lemma3_part_b_threshold`, `lemma3_part_b_density`
- **Appendix D (`app:cone`):**
  `cone_bound_expansion`

External published theorems (Šidák's inequality, Feller's Edgeworth expansion for
chi-square sums, classical spherical disintegration, and Shannon's exact spherical
ensemble mean)
are packaged as explicit hypothesis structures in `CitedInputs.lean` with proved
non-vacuity checks, using zero custom `axiom` declarations.
-/

open Lean InfoTheory.PaperProofs.AwgnFourthOrderConeConverse in
run_cmd do
  for result in [
      -- Lemma 1 (lem:caps)
      ``lemma1_part_a_bound,
      ``lemma1_part_a_tendsto,
      ``lemma1_part_b,
      ``lemma1_part_c,
      -- Proposition 1 (prop:delta)
      ``proposition1_unique_root,
      ``proposition1_delta_closed_form,
      -- Proposition 2 (prop:calib)
      ``exists_random_covering_proved,
      ``proposition2_part_a,
      ``proposition2_part_b,
      -- Theorem 1 (thm:cover)
      ``proj_slab_prob_proved,
      ``tangent_perturbation_reduction_proved,
      ``twoexp_identity,
      ``theorem1_partial_covering,
      ``theorem1_exp_neg_two_profile,
      -- Lemma 2 (lem:identity)
      ``lemma2_g_div_M_eq_deriv,
      ``lemma2_excess_error_identity,
      -- Lemma 3 (lem:local)
      ``lemma3_part_a,
      ``lemma3_part_b_threshold,
      ``lemma3_part_b_density,
      -- Theorem 2 (thm:main)
      ``theorem2_converse_eventually,
      ``theorem2_converse,
      ``theorem2_converse_real,
      ``theorem2_converse_max_eventually,
      ``theorem2_converse_max,
      -- Proposition 3 (prop:ach)
      ``exists_random_code_proved,
      ``proposition3_random_coding_limit,
      ``proposition3_achievability_eventually,
      ``proposition3_achievability,
      -- Appendix D (app:cone)
      ``cone_bound_expansion,
      -- Corollary 1 (cor:main)
      ``corollary1_relative,
      ``corollary1_absolute,
      ``corollary1_max_relative,
      ``corollary1_max_absolute,
      -- Corollary 2 (cor:cond)
      ``corollary2_conditional_relative,
      ``corollary2_conditional_absolute] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
