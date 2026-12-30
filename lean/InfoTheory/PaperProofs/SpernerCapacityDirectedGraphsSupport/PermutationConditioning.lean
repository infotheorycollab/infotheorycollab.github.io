import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationDemandStars
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStarTail

/-! The factorial-moment estimate on a conditioned permutation sample space. -/

noncomputable section

open scoped Classical
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The finite sample space selected by a permutation event. -/
def permSamples (n k : ℕ) (E : (Fin k → Equiv.Perm (Fin n)) → Prop) :
    Finset (Fin k → Equiv.Perm (Fin n)) := Finset.univ.filter E

@[simp] theorem mem_permSamples {n k : ℕ} {E : (Fin k → Equiv.Perm (Fin n)) → Prop}
    {π : Fin k → Equiv.Perm (Fin n)} : π ∈ permSamples n k E ↔ E π := by
  simp [permSamples]

/-- The conditional probability is the normalized count on the selected sample space. -/
theorem permProb_condition_eq_card_ratio {n k : ℕ} (E P : (Fin k → Equiv.Perm (Fin n)) → Prop) :
    permProb n k (fun π => E π ∧ P π) / permProb n k E =
      (((permSamples n k E).filter P).card : ℝ) / ((permSamples n k E).card : ℝ) := by
  have hEq : permSamples n k (fun π => E π ∧ P π) = (permSamples n k E).filter P := by
    ext π
    simp only [mem_permSamples, Finset.mem_filter]
  let d := (Fintype.card (Fin k → Equiv.Perm (Fin n)) : ℝ)
  have hD : d ≠ 0 := by
    change (Fintype.card (Fin k → Equiv.Perm (Fin n)) : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Fin k → Equiv.Perm (Fin n)) ≠ 0)
  change (((permSamples n k (fun π => E π ∧ P π)).card : ℝ) / d) /
      (((permSamples n k E).card : ℝ) / d) = _
  rw [div_div_div_cancel_right₀ hD, hEq]

set_option maxHeartbeats 600000 in
/-- Bound the conditional high-degree probability from a uniform bound for
all `j`-arc subsets of the incidence star. -/
theorem permProb_conditional_residual_degree_le {n k t j : ℕ}
    (T H : DiGraph (Fin n)) (v : Fin n) (E : (Fin k → Equiv.Perm (Fin n)) → Prop)
    (hE : (permSamples n k E).Nonempty) (hjt : j ≤ t) {p : ℝ} (hp : 0 ≤ p)
    (hStar : ∀ S ∈ (incidentDemands H v).powersetCard j,
      permProb n k (fun π => E π ∧ ∀ a ∈ S, ∀ i, ¬ T.edge (π i a.1) (π i a.2)) /
        permProb n k E ≤ p) :
    permProb n k (fun π => E π ∧ t ≤ demandIncidentDegree (residualDemand T H π) v) /
      permProb n k E ≤
      ((demandIncidentDegree H v : ℝ) / ((t + 1 - j : ℕ) : ℝ)) ^ j * p := by
  let samples := permSamples n k E
  let miss (π : Fin k → Equiv.Perm (Fin n)) (a : Fin n × Fin n) :=
    ∀ i : Fin k, ¬ T.edge (π i a.1) (π i a.2)
  have hCardPos : 0 < (samples.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hE
  have hTail := prob_missed_threshold_le samples (incidentDemands H v) miss hE hjt hp
  have hBound : ((samples.filter (fun π => t ≤ ((incidentDemands H v).filter (miss π)).card)).card : ℝ) /
      (samples.card : ℝ) ≤
      ((demandIncidentDegree H v : ℝ) / ((t + 1 - j : ℕ) : ℝ)) ^ j * p := by
    rw [← incidentDemands_card]
    refine (le_of_eq (congrArg (fun A : Finset (Fin k → Equiv.Perm (Fin n)) =>
      (A.card : ℝ) / (samples.card : ℝ)) ?_)).trans (hTail ?_)
    · ext π
      simp only [Finset.mem_filter, miss]
    · intro S hS
      have hS' := hStar S hS
      rw [permProb_condition_eq_card_ratio] at hS'
      have hSize : 0 < ((permSamples n k E).card : ℝ) := hCardPos
      refine (le_of_eq ?_).trans ((div_le_iff₀ hSize).mp hS')
      apply congrArg (fun A : Finset (Fin k → Equiv.Perm (Fin n)) => (A.card : ℝ))
      ext π
      simp only [samples, miss, Finset.mem_filter]
  rw [permProb_condition_eq_card_ratio]
  refine (le_of_eq ?_).trans hBound
  apply congrArg (fun A : Finset (Fin k → Equiv.Perm (Fin n)) => (A.card : ℝ) / (samples.card : ℝ))
  ext π
  simp only [samples, miss, Finset.mem_filter, residualDemand_incidentDegree_eq_filter]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
