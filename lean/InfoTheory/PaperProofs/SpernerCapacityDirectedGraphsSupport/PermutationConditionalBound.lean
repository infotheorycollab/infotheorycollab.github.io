import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationProductLaw

/-! Multiplying per-permutation miss bounds after conditioning. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Uniform conditional bounds at each coordinate multiply over the
independent permutation tuple. -/
theorem permProb_conditional_forall_le {n k : ℕ}
    (P C : Fin k → Equiv.Perm (Fin n) → Prop) {q : ℝ}
    (h : ∀ i, singlePermProb n (fun σ => P i σ ∧ C i σ) / singlePermProb n (C i) ≤ q) :
    permProb n k (fun π => (∀ i, P i (π i)) ∧ (∀ i, C i (π i))) /
      permProb n k (fun π => ∀ i, C i (π i)) ≤ q ^ k := by
  rw [permProb_conditional_forall_eq_prod]
  calc
    _ ≤ ∏ _i : Fin k, q := Finset.prod_le_prod₀ (fun i _ => by unfold singlePermProb; positivity) (fun i _ => h i)
    _ = _ := by simp

/-- A bound on missing a prescribed collection of `j` demands in each
permutation contributes a factor `q^(k*j)` for the tuple. -/
theorem permProb_conditional_forall_le_star {n k j : ℕ}
    (P C : Fin k → Equiv.Perm (Fin n) → Prop) {q : ℝ}
    (h : ∀ i, singlePermProb n (fun σ => P i σ ∧ C i σ) / singlePermProb n (C i) ≤ q ^ j) :
    permProb n k (fun π => (∀ i, P i (π i)) ∧ (∀ i, C i (π i))) /
      permProb n k (fun π => ∀ i, C i (π i)) ≤ q ^ (k * j) := by
  rw [Nat.mul_comm k j, pow_mul]
  exact permProb_conditional_forall_le P C h

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
