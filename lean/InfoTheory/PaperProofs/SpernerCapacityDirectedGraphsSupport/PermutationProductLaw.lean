import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.CitedInputs
import Mathlib.Data.Fintype.BigOperators

/-! Factorization of finite permutation probabilities under coordinatewise conditioning. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The uniform probability of a single permutation event. -/
def singlePermProb (n : ℕ) (P : Equiv.Perm (Fin n) → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

/-- Exact independence of separate events on the uniform permutation coordinates. -/
theorem permProb_forall_eq_prod {n k : ℕ} (P : Fin k → Equiv.Perm (Fin n) → Prop) :
    permProb n k (fun π => ∀ i, P i (π i)) = ∏ i, singlePermProb n (P i) := by
  have hCount (decideAll : DecidablePred (fun π : Fin k → Equiv.Perm (Fin n) => ∀ i, P i (π i))) :
      (@Finset.filter _ (fun π : Fin k → Equiv.Perm (Fin n) => ∀ i, P i (π i)) decideAll Finset.univ).card =
      ∏ i : Fin k, (Finset.univ.filter (P i)).card := by
    calc
      _ = Fintype.card {π : Fin k → Equiv.Perm (Fin n) // ∀ i, P i (π i)} :=
        (Fintype.card_of_subtype _ (by simp)).symm
      _ = Fintype.card (∀ i : Fin k, {p : Equiv.Perm (Fin n) // P i p}) :=
        Fintype.card_congr Equiv.subtypePiEquivPi
      _ = _ := by
        rw [Fintype.card_pi]
        exact Finset.prod_congr rfl fun i _ => Fintype.card_of_subtype _ (by simp)
  unfold permProb singlePermProb
  rw [hCount, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]

/-- Conditioning by independent coordinate restrictions preserves the product
formula, with each factor normalized by the probability of its restriction. -/
theorem permProb_conditional_forall_eq_prod {n k : ℕ}
    (P C : Fin k → Equiv.Perm (Fin n) → Prop) :
    permProb n k (fun π => (∀ i, P i (π i)) ∧ (∀ i, C i (π i))) /
        permProb n k (fun π => ∀ i, C i (π i)) =
      ∏ i, singlePermProb n (fun σ => P i σ ∧ C i σ) / singlePermProb n (C i) := by
  have hEvent : (fun π : Fin k → Equiv.Perm (Fin n) => (∀ i, P i (π i)) ∧ (∀ i, C i (π i))) =
      (fun π => ∀ i, P i (π i) ∧ C i (π i)) := by
    funext π
    exact propext forall_and.symm
  rw [hEvent, permProb_forall_eq_prod (fun i σ => P i σ ∧ C i σ),
    permProb_forall_eq_prod C, Finset.prod_div_distrib]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
