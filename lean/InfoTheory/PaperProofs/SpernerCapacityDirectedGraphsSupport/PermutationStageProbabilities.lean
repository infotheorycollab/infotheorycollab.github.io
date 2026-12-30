import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationAssignmentProbability

/-! Actual star-tail probabilities needed by the local lemma. -/

noncomputable section

open scoped Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The unconditional star-tail estimate. -/
theorem permProb_residual_degree_le {n k t j : ℕ} {T H : DiGraph (Fin n)}
    (hT : IsTournament T) (hk : 0 < k) (hjt : j ≤ t) (hSize : j + 1 < n)
    (v : Fin n) {C : ℝ} (hC : 0 ≤ C)
    (hOut : ∀ y, ((Finset.univ.filter (T.edge y)).card : ℝ) ≤ C)
    (hIn : ∀ y, ((Finset.univ.filter (fun z => T.edge z y)).card : ℝ) ≤ C) :
    let q := C / ((n - (j + 1) : ℕ) : ℝ)
    permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v) ≤
      ((demandIncidentDegree H v : ℝ) / ((t + 1 - j : ℕ) : ℝ)) ^ j * q ^ (k * j) := by
  have hBound := permProb_actual_residual_degree_le (H := H) hT hk hjt hSize v (fun _ => Equiv.refl _)
    (fun _ => ∅) (fun _ => by simp) hC hOut hIn
  have hE : (fun π : Fin k → Equiv.Perm (Fin n) => ∀ i, π i ∈ agreementPerms (Equiv.refl _) ∅) =
      fun _ => True := by
    funext π
    simp [agreementPerms]
  have hOne : permProb n k (fun _ => True) = 1 := by
    unfold permProb
    rw [Finset.filter_true, Finset.card_univ, div_self]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Fin k → Equiv.Perm (Fin n)) ≠ 0)
  have hNum : (fun π : Fin k → Equiv.Perm (Fin n) =>
      (∀ i, π i ∈ agreementPerms (Equiv.refl _) ∅) ∧
        t ≤ demandIncidentDegree (residualDemand T H π) v) =
      fun π => t ≤ demandIncidentDegree (residualDemand T H π) v := by
    funext π
    simp [agreementPerms]
  dsimp only at hBound ⊢
  simpa only [hE, hNum, hOne, div_one] using hBound

/-- The high-degree event intersected with a single prescribed image has
mass at most the star-tail bound scaled by the exact probability of that image. -/
theorem permProb_residual_degree_and_image_le {n k t j : ℕ} {T H : DiGraph (Fin n)}
    (hT : IsTournament T) (hk : 0 < k) (hjt : j ≤ t) (hSize : j + 1 < n)
    (v : Fin n) (i : Fin k) (x y : Fin n) {C : ℝ} (hC : 0 ≤ C)
    (hOut : ∀ y, ((Finset.univ.filter (T.edge y)).card : ℝ) ≤ C)
    (hIn : ∀ y, ((Finset.univ.filter (fun z => T.edge z y)).card : ℝ) ≤ C) :
    let q := C / ((n - (j + 1) : ℕ) : ℝ)
    permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v ∧ π i x = y) ≤
      (((demandIncidentDegree H v : ℝ) / ((t + 1 - j : ℕ) : ℝ)) ^ j * q ^ (k * j)) / (n : ℝ) := by
  let D (a : Fin k) : Finset (Fin n) := if a = i then {x} else ∅
  let base (_ : Fin k) := Equiv.swap x y
  have hD (a : Fin k) : (D a).card ≤ 1 := by by_cases h : a = i <;> simp [D, h]
  have hE : (fun π : Fin k → Equiv.Perm (Fin n) => ∀ a, π a ∈ agreementPerms (base a) (D a)) =
      fun π => π i x = y := by
    funext π
    apply propext
    constructor
    · intro h
      simpa [D, base, agreementPerms] using h i
    · intro h a
      by_cases ha : a = i
      · subst a
        simpa [D, base, agreementPerms] using h
      · simp [D, ha, agreementPerms]
  have h := permProb_actual_residual_degree_le (H := H) hT hk hjt hSize v base D hD hC hOut hIn
  have hNum : (fun π : Fin k → Equiv.Perm (Fin n) =>
      (∀ a, π a ∈ agreementPerms (base a) (D a)) ∧
        t ≤ demandIncidentDegree (residualDemand T H π) v) =
      fun π => π i x = y ∧ t ≤ demandIncidentDegree (residualDemand T H π) v := by
    funext π
    have hEπ := congrFun hE π
    change (∀ a, π a ∈ agreementPerms (base a) (D a)) = (π i x = y) at hEπ
    rw [hEπ]
  dsimp only at h ⊢
  rw [hE, hNum, permProb_image] at h
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hBound := (div_le_iff₀ (one_div_pos.mpr hn)).mp h
  simpa only [and_comm, div_eq_mul_inv, one_mul] using hBound

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
