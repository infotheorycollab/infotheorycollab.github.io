/-
Copyright (c) 2026 Information Theory Collaboration. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.BasicDefs
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.HwClosedFormAndDual
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.FinitePrice
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.BinaryTensionOneDim
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.BinaryTension
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.GenieConverse
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.CornerInner
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.CornerOuter
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.CitedInputs
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.EveryDirection
import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.RareStateAndEveryDirection

/-!
# Binary Reduction, One-Way Corner Asymptotics, and All-Slope Strictness for Blackwell's Binary Multiplying Channel

Guarded entry module for `paper/binary-multiplier-twc-converse/main.tex`
(full §1.6 closure of all 11 analytical numbered results; Theorem 3 is certified numerically
via exact-integer dyadic interval arithmetic in `code/verify_bmc_results.py`):

- **Proposition 1 (`prop:hw_closed_form`):**
  `hw_cond_residualDep_eq_zero`, `hw_residualDep_eq_zero`, `hw_region_closed_form`,
  `C_HW_eq_bmcHWParallelChannelBound`
- **Theorem 1 (`thm:binary_tension`):**
  `binary_tension_domination_point`, `binary_tension_domination`
- **Theorem 2 (`thm:adaptive_binary`):**
  `adaptive_parallel_binary_reduction`, `iInter_R_DB_eq_binary`
- **Proposition 2 (`prop:finite_price`):**
  `hw_kernel_finite_price_suboptimal`
- **Proposition 3 (`prop:hw_dual`):**
  `rho1_bounds`, `rho2_bounds`, `hw_lagrangian_dual_upper`
- **Lemma 1 (`lem:genie_converse`):**
  `input_history_genie_converse`
- **Theorem 4 (`thm:corner_outer`):**
  `Kd_uniform_tangent`, `hw_leakage_expect`, `corner_outer_asymptotics`
- **Theorem 5 (`thm:corner_inner`):**
  `F_in_lower_bound`, `F_in_upper_bound`, `corner_inner_asymptotics`
- **Cited Input Non-Vacuity (`ShannonDerivedChannelInnerBound`):**
  `twcCapacityRegion_zero_mem`
- **Lemma 2 (`lem:derived_rate`):**
  `kuhn_equivalence`, `derived_channel_behavioral_achievable`
- **Proposition 4 (`prop:rare_state_hessian`):**
  `rare_state_Dm_eq_formula`, `rare_state_stationarity_and_hessian`,
  `rare_state_closed_form_and_hessian`
- **Theorem 6 (`thm:every_direction`):**
  `shannon_inner_strictly_suboptimal_all_slopes`
-/

open Lean InfoTheory.PaperProofs.BinaryMultiplierTwcConverse in
run_cmd do
  for result in [
      -- Proposition 1 (prop:hw_closed_form)
      ``hw_cond_residualDep_eq_zero,
      ``hw_residualDep_eq_zero,
      ``hw_region_closed_form,
      ``C_HW_eq_bmcHWParallelChannelBound,
      -- Theorem 1 (thm:binary_tension)
      ``binary_tension_domination_point,
      ``binary_tension_domination,
      -- Theorem 2 (thm:adaptive_binary)
      ``adaptive_parallel_binary_reduction,
      ``iInter_R_DB_eq_binary,
      -- Proposition 2 (prop:finite_price)
      ``hw_kernel_finite_price_suboptimal,
      -- Proposition 3 (prop:hw_dual)
      ``rho1_bounds,
      ``rho2_bounds,
      ``hw_lagrangian_dual_upper,
      -- Lemma 1 (lem:genie_converse)
      ``input_history_genie_converse,
      -- Theorem 4 (thm:corner_outer)
      ``Kd_uniform_tangent,
      ``hw_leakage_expect,
      ``corner_outer_asymptotics,
      -- Theorem 5 (thm:corner_inner)
      ``F_in_lower_bound,
      ``F_in_upper_bound,
      ``corner_inner_asymptotics,
      -- Cited Input Non-Vacuity
      ``twcCapacityRegion_zero_mem,
      -- Lemma 2 (lem:derived_rate)
      ``kuhn_equivalence,
      ``derived_channel_behavioral_achievable,
      -- Proposition 4 (prop:rare_state_hessian)
      ``rare_state_Dm_eq_formula,
      ``rare_state_stationarity_and_hessian,
      ``rare_state_closed_form_and_hessian,
      -- Theorem 6 (thm:every_direction)
      ``shannon_inner_strictly_suboptimal_all_slopes] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
