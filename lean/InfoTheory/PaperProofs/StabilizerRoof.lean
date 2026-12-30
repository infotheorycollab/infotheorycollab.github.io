import InfoTheory.PaperProofs.StabilizerRoofSupport.Pauli
import InfoTheory.PaperProofs.StabilizerRoofSupport.EnsembleComparison
import InfoTheory.PaperProofs.StabilizerRoofSupport.StabilizerOps
import InfoTheory.PaperProofs.StabilizerRoofSupport.FlaggedState
import InfoTheory.PaperProofs.StabilizerRoofSupport.CompactAttainment
import InfoTheory.PaperProofs.StabilizerRoofSupport.FiniteCopies
import InfoTheory.PaperProofs.StabilizerRoofSupport.StabilizerMaps
import InfoTheory.PaperProofs.StabilizerRoofSupport.Operational

/-!
# Regularization and Nonadditivity of the Convex Roof of Stabilizer Entropy

Guarded entry module for the complete Lean 4 formalization of *Regularization and Nonadditivity
of the Convex Roof of Stabilizer Entropy* (`paper/stabilizer-roof/main.tex`):

- **Theorem 1** (`thm:pair`, `EnsembleComparison.lean`):
  `theorem1_general`, `theorem1_pauli_comparison`, `regC_eq_regB` — dimension-independent
  ensemble comparison `0 ≤ C(ρ) - B(ρ) ≤ K log₂ 3` and regularized equality `C^∞(ρ) = B^∞(ρ)`.
- **Proposition 1** (`prop:integer`, `StabilizerOps.lean`):
  `proposition1_instrument`, `proposition1_monotone_B`, `proposition1_monotone_regC` —
  for integer `α ≥ 2`, `G(ρ) ≤ ∑_i t_i G(ρ_i)` for stabilizer instruments, and deterministic
  monotonicity of `B` and `C^∞`.
- **Lemma 1** (`lem:weighted`, `FlaggedState.lean`):
  `lemma1_weighted_pauli`, `lemma1_weighted_pauli_strict`, `etaParam_lt_one_of_large_r`,
  `etaParam_lt_one_of_large_m` — uniform weighted bilinear Pauli estimate
  `2^{-N} ∑_P |⟨z|P|w⟩|^{2α} ≤ [W(z) W(w)]^α`, strict on the diagonal outside single words,
  holding in both large-`r` and large-`m` regimes.
- **Theorem 2** (`thm:rate`, `CompactAttainment.lean`):
  `roofC_attained`, `theorem2_rates_and_gap` — exact single-letter formulas for `G`, `G_p`,
  `L^∞`, and `C^∞` on `ρ_r^{⊗ j}`, strict subadditivity `C^∞(ρ_r) < C(ρ_r^{⊗ j}) / j` for
  every finite `j ≥ 1`, and strict separation `L^∞(ρ_r) < C^∞(ρ_r)`.
- **Theorem 3** (`thm:two`, `FiniteCopies.lean` & `StabilizerMaps.lean`):
  `theorem3_inequalities`, `detStabilizerApply_discardTag`, `detStabilizerApply_prepareTag`,
  `theorem3_two_copy_and_increase` — for `q = 1/2`, any `α > 1`, all sufficiently large `m`:
  two-copy strict subadditivity `C(ρ_r^{⊗ 2}) < 2 C(ρ_r)` for every `r ≥ 0`, strict increase
  `C(ρ_0) < C(ρ_r)` for all sufficiently large `r`, and deterministic stabilizer
  interconvertibility `ρ_0 ↔ ρ_r`.
- **Corollary 1** (`cor:channel`, `Operational.lean`):
  `channelGain_appendChannel`, `channelGain_appendChannelPow2`, `corollary1_channel_gain` —
  strict two-copy subadditivity `Γ(Φ^{⊗ 2}) < 2 Γ(Φ)` of channel magic gain for `Φ(τ) = τ ⊗ ρ_r`.
- **Corollary 2** (`cor:distill`, `Operational.lean`):
  `corollary2_roof_upper`, `corollary2_distillation` — constant roof upper bound
  `C^∞(ρ_r) ≤ C(ρ_r) ≤ -K log₂(1 - q)` alongside explicit deterministic stabilizer distillation
  achieving asymptotic `T`-state rate `≥ q m` with vanishing trace distance.
-/

open Lean InfoTheory.PaperProofs.StabilizerRoof in
run_cmd do
  for result in [
      ``theorem1_general,
      ``theorem1_pauli_comparison,
      ``regC_eq_regB,
      ``measurement_pauliNorm_le,
      ``measurement_pauliNorm_lt,
      ``proposition1_instrument,
      ``proposition1_monotone_B,
      ``proposition1_monotone_regC,
      ``lemma1_weighted_pauli,
      ``lemma1_weighted_pauli_strict,
      ``etaParam_lt_one_of_large_r,
      ``etaParam_lt_one_of_large_m,
      ``roofC_attained,
      ``theorem2_rates_and_gap,
      ``oneCopy_roofC_lower,
      ``twoCopy_roofC_upper,
      ``rhoZero_roofC_upper,
      ``theorem3_inequalities,
      ``detStabilizerApply_discardTag,
      ``detStabilizerApply_prepareTag,
      ``theorem3_two_copy_and_increase,
      ``channelGain_appendChannel,
      ``channelGain_appendChannelPow2,
      ``corollary1_channel_gain,
      ``corollary2_roof_upper,
      ``corollary2_distillation
    ] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
