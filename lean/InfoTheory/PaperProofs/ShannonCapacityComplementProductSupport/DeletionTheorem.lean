import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.AlonExact
import Lean.Util.CollectAxioms

/-!
# The full inequality chain for the uniform single-density deletion barrier
-/

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known

/-- Theorem 4(b), retaining both inequalities of the printed chain. -/
theorem uniform_deletion_barrier_complete :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ r k p : ℕ,
      2 ≤ p → 1 ≤ k → 2 * k ≤ r → N₀ ≤ Nat.choose r k →
      ∀ (W : Finset (JohnsonVertex r k)), W.Nonempty →
        let N := Nat.choose r k
        let GW := inducedSubgraph (modIntGraph r k p) W
        (Real.sqrt 2 - ε) * T2 N - Real.log ((N : ℝ) / (W.card : ℝ)) ≤
          Real.log ((indepNumber GW : ℝ) * (indepNumber GWᶜ : ℝ)) ∧
        Real.log ((indepNumber GW : ℝ) * (indepNumber GWᶜ : ℝ)) ≤
          Real.log (shannonCapacity GW * shannonCapacity GWᶜ) := by
  intro ε hε
  obtain ⟨N₀, h⟩ := uniform_deletion_barrier ε hε
  refine ⟨N₀, fun r k p hp hk hr hN W hW => ?_⟩
  let GW := inducedSubgraph (modIntGraph r k p) W
  letI : Nonempty {v : JohnsonVertex r k // v ∈ W} := ⟨⟨hW.choose, hW.choose_spec⟩⟩
  have hPos (G : SimpleGraph {v : JohnsonVertex r k // v ∈ W}) : 0 < (indepNumber G : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans_le (one_le_indepNumber G))
  refine ⟨(h r k p hp hk hr hN W hW).1,
    Real.log_le_log (mul_pos (hPos GW) (hPos GWᶜ)) ?_⟩
  exact mul_le_mul (le_shannonCapacity GW) (le_shannonCapacity GWᶜ) (hPos GWᶜ).le
    ((hPos GW).le.trans (le_shannonCapacity GW))

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  for decl in [``projective_clique_union_deletion_complete, ``uniform_deletion_barrier_complete] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
