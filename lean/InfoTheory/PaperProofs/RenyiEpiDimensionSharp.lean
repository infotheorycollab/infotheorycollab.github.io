/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Defs
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.QuarticWitness
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.ScalarLi
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.RadialConv
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SharpYoung1D
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SharpYoung1DProof
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SharpYoung
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.HighDimSharpness
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.HighDimNFold
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.HighDimNFoldProof
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Compactness
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.RieszRearrangement
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Riesz1D
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Riesz1DStrict
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SteinerSymm
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.SteinerApprox
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.EulerLagrange
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.LinearAndPowerGaps
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Computability
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.ComputabilityR1
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.ComputabilityGrid
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.ComputabilityMain

/-!
# Paper Proofs: Dimension-Dependent Gaps, Extremizer Structure, Computability, and Asymptotic Sharpness in the Rényi Entropy Power Inequality

Umbrella module re-exporting all kernel-verified Lean 4 theorems backing
`paper/renyi-epi-dimension-sharp/main.tex` (13/13 stated results, unconditional — including
full proofs of the sharp Young convolution inequality via heat-flow monotonicity and the
Riesz / Steiner symmetric decreasing rearrangement inequalities):

* **Proposition 1** (`SharpYoung1D`, `SharpYoung1DProof`, `SharpYoung`):
  - `sharp_young_nd_conv` (unconditional sharp Young convolution inequality on `ℝ^d`)
  - `prop_young_holder_kernel`, `prop_young_holder_kernel_strict`
  - `prop_young_holder_ram_sason`, `prop_young_holder_ram_sason_strict`
  - `prop_young_holder_li_power`
* **Lemma 1** (`RadialConv`):
  - `lem_radial_conv` (radial nonincreasing preservation under convolution)
* **Proposition 2** (`Defs`, `SharpYoung`):
  - `prop_tensorization` (tensorization monotonicity `c_{kd}(α) ≤ c_d(α)` and `β_{kd}(α) ≥ β_d(α)`)
* **Lemma 2** (`Compactness`):
  - `lem_compactness` (two-factor radial compactness & mass/norm restoration)
* **Theorem 1** (`EulerLagrange`):
  - `thm_el` (coupled Euler–Lagrange integral system, boundedness, continuity, and compact support)
* **Theorem 2** (`RieszRearrangement`, `Riesz1D`, `Riesz1DStrict`, `SteinerSymm`, `SteinerApprox`, `LinearAndPowerGaps`):
  - `thm_linear_gap` (attainment, strong `L^1 ∩ L^α` precompactness, and strict gap `c_*(α) < c_d(α) < 1`)
* **Proposition 3** (`EulerLagrange`):
  - `prop_apriori` (explicit a priori support radius `T` and height `L` box bounds)
* **Theorem 3** (`Computability`, `ComputabilityR1`, `ComputabilityGrid`, `ComputabilityMain`):
  - `computeOptLinearConst` (genuinely computable algorithm)
  - `thm_computable` (`|computeOptLinearConst d hd p q hq hpq ε hε - optLinearConst d (p/q)| ≤ ε`)
* **Proposition 4** (`QuarticWitness`):
  - `prop_witness` (exact 1D `α = 2` quartic witness, `c_1(2) < 954187/1000000`, `β_1(2) > 107256/100000`, Barenblatt `53361/55778`, uniform `9/8`, and box `T = 24, L = 477`)
* **Lemma 3** (`ScalarLi`, `SharpYoung`):
  - `lem_li_scalar_part1` (strict monotonicity of `D_a/h`, limit `0` at `0^+`, and `log K_α ≥ h / β_L(α)`)
  - `lem_li_scalar_part2` (endpoint-ratio exclusion)
* **Theorem 4** (`LinearAndPowerGaps`):
  - `thm_power_sum` (attainment and strict improvement `1 < β_d(α) < β_L(α)`)
* **Theorem 5** (`ScalarLi`, `HighDimSharpness`, `HighDimNFold`, `HighDimNFoldProof`):
  - `radical_hyperplane_bijection`, `cRS_strictAnti_and_limits`
  - `thm_sharp_highd_unequal_balls` (pointwise high-dimensional sharpness of `c_RS(α, t)`)
  - `nfold_ram_sason_lower`, `thm_sharp_highd_nfold_balls` (high-dimensional `n`-ball sharpness of `c_*(α, n)`)
* **Corollary 1** (`HighDimSharpness`):
  - `cor_highd_limits_linear` (`lim_{d→∞} c_d(α) = c_*(α)`)
  - `cor_highd_limits_power` (`lim_{d→∞} β_d(α) = β_L(α)`)

Every exported declaration is audited below to depend solely on the standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.
-/

-- Standard-axiom audit across all 13 stated results and core supporting theorems.
run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name := [
    -- Proposition 1 (Sharp Young & Young–Hölder R-EPI)
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.sharp_young_nd_conv,
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.prop_young_holder_kernel,
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.prop_young_holder_kernel_strict,
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.prop_young_holder_ram_sason,
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.prop_young_holder_ram_sason_strict,
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.prop_young_holder_li_power,
    -- Lemma 1 (Radial Nonincreasing Convolution)
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.lem_radial_conv,
    -- Proposition 2 (Tensorization Monotonicity)
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.prop_tensorization,
    -- Lemma 2 (Two-Factor Radial Compactness)
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.lem_compactness,
    -- Theorem 1 (Coupled Euler–Lagrange & Compact Support)
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.thm_el,
    -- Theorem 2 (Attainment, Precompactness, & Strict Linear Gap)
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.exists_radial_le_repiRatio_approx,
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.thm_linear_gap,
    -- Proposition 3 (Explicit A Priori Support & Height Bounds)
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.prop_apriori,
    -- Theorem 3 (Algorithmic Computability of c_d(α))
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.computeOptLinearConst,
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.thm_computable,
    -- Proposition 4 (Exact 1D α=2 Quartic Witness & Certified Box)
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.prop_witness,
    -- Lemma 3 (Scalar Monotonicity & Endpoint-Ratio Exclusion)
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.lem_li_scalar_part1,
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.lem_li_scalar_part2,
    -- Theorem 4 (Power-Sum Attainment & Strict Exponent Improvement)
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.thm_power_sum,
    -- Theorem 5 (High-Dimensional Sharpness of c_RS(α, t) and c_*(α, n))
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.radical_hyperplane_bijection,
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.cRS_strictAnti_and_limits,
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.thm_sharp_highd_unequal_balls,
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.nfold_ram_sason_lower,
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.thm_sharp_highd_nfold_balls,
    -- Corollary 1 (High-Dimensional Limits)
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.cor_highd_limits_linear,
    ``InfoTheory.PaperProofs.RenyiEpiDimensionSharp.cor_highd_limits_power
  ]
  for result in targets do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
