import InfoTheory.PaperProofs.IsingChannelCapacityBracketSupport.DualBound
import InfoTheory.PaperProofs.IsingChannelCapacityBracketSupport.BirchBound

/-! # Certified Capacity Bracket for the Ising Channel (Lemmas 1 and 2)

Top-level entry module collecting the Lean 4 formalizations of the two analytic
lemmas in `paper/ising-channel-capacity-bracket/main.tex`:

- **Lemma 1 (De Bruijn dual bound):** `lemma1_debruijn_dual_bound`
  (and finite-blocklength form `ising_debruijn_dual_finite`, asymptotic form
  `ising_debruijn_dual_limsup`, and longest-path potential theorem
  `exists_potential_bmax_le_maxCycleMean`).
- **Lemma 2 (Birch-type lower bound):** `lemma2_birch_lower_bound`
  (and finite-blocklength form `ising_birch_lower_finite`).

The numerical results (Theorems 1–2, Propositions 1–2, Corollary 1) are certified
by exact rational arithmetic with rigorous logarithm enclosures in the accompanying
verification scripts.
-/

namespace InfoTheory.PaperProofs.IsingChannelCapacityBracket

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `InfoTheory.PaperProofs.IsingChannelCapacityBracket
  let env ← getEnv
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      checked := checked + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} depends on nonstandard axiom {ax}"
  unless checked > 0 do
    throwError "Axiom guard found no theorems in IsingChannelCapacityBracket"
  logInfo m!"IsingChannelCapacityBracket axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.IsingChannelCapacityBracket
