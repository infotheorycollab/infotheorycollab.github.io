import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockUnmeasured
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Canonical
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Instrument
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.NumericTable
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.OrderWrappers
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Private
import Lean.Util.CollectAxioms

/-!
# A fixed qubit helper and complete channel orders

The finite-dimensional channel model uses Stinespring isometries. Capacities
use their regularized coherent or private information formulas. The positive
one-way distillation predicate uses the Devetak–Winter instrument formula.

The external results used as explicit hypotheses are SmithYard (the finite
erasure identity), SSW (the symmetric-vector bound and additivity), and
Filter.Chen, Filter.Axes, Filter.ChoiAD (extension, local axes, and the
Choi characterization). TableInputs is confined to the four numerical
witnesses. No existence claim is made for the original superactivating pair.
-/

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder Classical

variable (c : Filter.Chen) (a : Filter.Axes) (d : Filter.ChoiAD)

include c a d

/-- Theorem 5, part 2, including the prescribed helper count, exact rank,
one-letter positivity and the regularized conclusion for the fixed pair. -/
theorem logarithmic_activation {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (N : Chan Bit Bit E) (hn : ¬ N.AD) :
    ActivatesOnTwo N ∧ 0 < (N.tensor (damping.power (blockSize N))).Q1 ∧
      0 < (N.tensor damping).Q := by
  have h : ActivatesOnTwo N := Block.activate_rank c a d N hn
  exact ⟨h, activates_regular N h⟩

/-- Theorem 5, part 1, including the restriction to faithful separable
states sharing the same input marginal and using one qubit of reference. -/
theorem complete_order_collapse (s : SSW)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (N : Chan Bit Bit E) :
    Collapsed N :=
  collapse N s (fun hn => Block.activate_rank c a d N hn) (Block.unmeasured c a d N)

theorem qubit_criterion (s : SSW) : QubitCriterion := by
  intro E _ _ _ N
  exact activation_criterion N s (fun hn => Block.activate_rank c a d N hn)

/-- Theorem 6. The criterion needed by the reduction is discharged here. -/
theorem canonical_reductions (s : SSW) :
    (PairExists ↔ FixedExists) ∧ (FixedExists ↔ RationalExists) ∧
      (FixedExists ↔ StateExists) ∧ ∀ ρ : Op (Bit × Bit), IsState ρ →
      (OneWay (shared ρ damping.choi) ↔ ¬ Filter.K ρ) :=
  canonical s (qubit_criterion c a d s) c a d

open Lean in
set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut results := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        if ci matches .thmInfo _ | .axiomInfo _ then
          results := results + 1
          for ax in ← collectAxioms ci.name do
            unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
              throwError "{ci.name} depends on {ax}"
  unless modules == 196 && results > 0 do
    throwError "Incomplete proof imports ({modules} modules, {results} results)"
  for n in #[``dualRail, ``private_rate, ``private_activation, ``two_branch,
      ``universal_rate, ``upper, ``universal_partner, ``universal_pair, ``path_erasures,
      ``Filter.normalization, ``Filter.states, ``Filter.explicit, ``filter_replacement,
      ``Block.polynomial_channels, ``Block.less_noisy_pearson, ``Tie.boundary,
      ``Perturb.boundary, ``logarithmic_activation, ``complete_order_collapse,
      ``qubit_criterion, ``canonical_reductions, ``benchmarks] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {results} results in {modules} support modules"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
