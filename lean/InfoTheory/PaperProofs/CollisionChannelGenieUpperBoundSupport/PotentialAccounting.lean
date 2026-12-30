import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.StatePotential
import Mathlib.Tactic.Ring

/-! Additive bookkeeping of the potential during one genie scan. -/

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

/-- Concatenation records the contributions of two disjoint parts of a state. -/
def PotentialState.append (S T : PotentialState) : PotentialState where
  knownSingletons := S.knownSingletons + T.knownSingletons
  atLeastOne := S.atLeastOne ++ T.atLeastOne
  atLeastTwo := S.atLeastTwo ++ T.atLeastTwo
  one_nonneg x hx := (List.mem_append.mp hx).elim (S.one_nonneg x) (T.one_nonneg x)
  two_nonneg x hx := (List.mem_append.mp hx).elim (S.two_nonneg x) (T.two_nonneg x)

theorem PotentialState.potential_append (S T : PotentialState) (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    (S.append T).potential c ψ₁ ψ₂ = S.potential c ψ₁ ψ₂ + T.potential c ψ₁ ψ₂ := by
  simp only [PotentialState.potential, PotentialState.append, Nat.cast_add, List.map_append,
    List.sum_append]
  ring

/-- The contribution of one known undelivered packet. -/
def PotentialState.singletonCell : PotentialState :=
  ⟨1, [], [], by simp, by simp⟩

@[simp]
theorem PotentialState.potential_singletonCell (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    PotentialState.singletonCell.potential c ψ₁ ψ₂ = 1 - c := by
  simp [PotentialState.singletonCell, PotentialState.potential]

/-- Delivering one known packet removes its contribution and adds one
success, so the gain in the sum of successes and potential is exactly c. -/
theorem PotentialState.gain_deliver_singleton
    (rest : PotentialState) (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    1 + rest.potential c ψ₁ ψ₂ -
      (rest.append PotentialState.singletonCell).potential c ψ₁ ψ₂ = c := by
  rw [PotentialState.potential_append, PotentialState.potential_singletonCell]
  ring

/-- Changing one part of the state cancels the potential of all other cells. -/
theorem PotentialState.gain_replace
    (rest before after : PotentialState) (successes c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) :
    successes + (rest.append after).potential c ψ₁ ψ₂ -
      (rest.append before).potential c ψ₁ ψ₂ =
      successes + after.potential c ψ₁ ψ₂ - before.potential c ψ₁ ψ₂ := by
  rw [PotentialState.potential_append, PotentialState.potential_append]
  ring

/-- The gain over consecutive state updates is the success count plus the
change between the final and initial potentials. This holds pathwise for
any finite number of updates, including an early scan stop. -/
theorem scan_potential_gain_sum (S : ℕ → PotentialState) (J : ℕ → ℝ)
    (c : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((J (i + 1) - J i) + (S (i + 1)).potential c ψ₁ ψ₂ -
      (S i).potential c ψ₁ ψ₂)) =
      J n - J 0 + (S n).potential c ψ₁ ψ₂ - (S 0).potential c ψ₁ ψ₂ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

open Lean Elab Command in
run_cmd do
  for name in [``PotentialState.potential_append, ``PotentialState.potential_singletonCell,
      ``PotentialState.gain_deliver_singleton, ``PotentialState.gain_replace,
      ``scan_potential_gain_sum] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
