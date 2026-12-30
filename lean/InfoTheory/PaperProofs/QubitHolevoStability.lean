import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.Defs
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.BlochConcavity
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.NormalForm
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.ResolventCore
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.ResolventEntropy
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.ResolventPauli
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.Resolvent
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.DephasingStability
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.NoSumObstruction
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.InteriorStabilityPartA
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.InteriorStability

/-!
# Quantitative Product-State Stability for the Holevo Capacity of Qubit Channels

Top-level entry point and axiom audit for the machine-checked Lean 4 formalization of
every stated theorem, proposition, lemma, and exact rational table constant in
*Quantitative Product-State Stability for the Holevo Capacity of Qubit Channels*.

## Statement-to-Theorem Map

- **Lemma 1 (`lem:decomp`):** `qubit_rank1_normal_form` (unconditional)
- **Lemma 2 (`lem:resolvent`):** `pauli_dephasing_resolvent_bound` (unconditional)
- **Lemma 3 (`lem:concavity`):** `blochEntropy_strong_concavity`, `constrainedHolevo_ge_det` (unconditional)
- **Assumption 1 (`assump:wu`):** `WuBlockEntropyInequality` (explicit `Prop` hypothesis, not an axiom)
- **Theorem 1(a) (`thm:interior`):** `theorem1a_asymmetric_reserve`, `theorem1a_kstar_surplus` (conditional on `WuBlockEntropyInequality`)
- **Theorem 1(b) (`thm:interior`):** `theorem1b_tensor_power_stability` (conditional on `WuBlockEntropyInequality`)
- **Theorem 1(c) (`thm:interior`):** `theorem1c_pure_product_uniqueness` (conditional on `WuBlockEntropyInequality`)
- **Proposition 1 (`prop:nosum`):** `bscChannel_choiMinEig`, `bscChannel_blochOpNorm`,
  `bscChannel_holevoCap`, `proposition1_no_sum_obstruction`, `proposition1_no_uniform_sum_constant` (unconditional)
- **Theorem 2 (`thm:dephasing`):** `theorem2_dephasing_stability`, `theorem2_dephasing_equality_iff` (unconditional)
- **Table II (`tab:constants`):** `table2_constants` (exact rational & outward-rounded lower bounds)
-/

open Lean InfoTheory.PaperProofs.QubitHolevoStability in
run_cmd do
  for result in [
      -- Lemma 1 (lem:decomp)
      ``qubit_rank1_normal_form,
      -- Lemma 2 (lem:resolvent)
      ``pauli_dephasing_resolvent_bound,
      -- Lemma 3 (lem:concavity)
      ``blochEntropy_strong_concavity,
      ``constrainedHolevo_ge_det,
      -- Theorem 1 (thm:interior, conditional on WuBlockEntropyInequality)
      ``theorem1a_asymmetric_reserve,
      ``theorem1a_kstar_surplus,
      ``convexRoof_channelPower_ge_sum,
      ``theorem1b_tensor_power_stability,
      ``theorem1c_pure_product_uniqueness,
      -- Proposition 1 (prop:nosum)
      ``bscChannel_choiMinEig,
      ``bscChannel_blochOpNorm,
      ``bscChannel_holevoCap,
      ``proposition1_no_sum_obstruction,
      ``proposition1_no_uniform_sum_constant,
      -- Theorem 2 (thm:dephasing)
      ``theorem2_dephasing_stability,
      ``theorem2_dephasing_equality_iff,
      -- Table II (tab:constants)
      ``table2_constants] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
