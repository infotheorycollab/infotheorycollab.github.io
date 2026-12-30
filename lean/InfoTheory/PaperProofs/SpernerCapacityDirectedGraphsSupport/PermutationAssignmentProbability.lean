import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationActualStarExposure
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationConditioning

/-! Unconditional and single-assignment tails for actual degree stars. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- For a uniform permutation the image of any one vertex has probability
exactly `1/n` for every label. -/
theorem singlePermProb_image {n : ℕ} (x y : Fin n) :
    singlePermProb n (fun σ => σ x = y) = 1 / (n : ℝ) := by
  let U : Finset (Equiv.Perm (Fin n)) := Finset.univ
  let R : Finset (Fin n) := Finset.univ
  have hCount := perm_fresh_image_count x U R ⟨y, Finset.mem_univ y⟩
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ _ _ => Finset.mem_univ _) {y}
  have hNatural (h : DecidablePred (fun σ : Equiv.Perm (Fin n) => σ x = y)) :
      (@Finset.filter _ (fun σ => σ x = y) h U).card * n = Fintype.card (Equiv.Perm (Fin n)) := by
    have hc := hCount
    simp only [U, R, Finset.card_univ, Fintype.card_fin, Finset.inter_univ,
      Finset.card_singleton, one_mul] at hc
    refine (congrArg (fun A : Finset (Equiv.Perm (Fin n)) => A.card * n) ?_).trans hc
    ext σ
    simp only [U, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt x.isLt)
  have hden : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin n)))
  unfold singlePermProb
  apply (div_eq_div_iff hden.ne' hn.ne').mpr
  rw [one_mul]
  exact_mod_cast hNatural _

/-- Fixing one image in a particular permutation has the same exact mass
in the independent tuple. -/
theorem permProb_image {n k : ℕ} (i : Fin k) (x y : Fin n) :
    permProb n k (fun π => π i x = y) = 1 / (n : ℝ) := by
  let A (j : Fin k) (σ : Equiv.Perm (Fin n)) := j = i → σ x = y
  have hEq : (fun π : Fin k → Equiv.Perm (Fin n) => π i x = y) = fun π => ∀ j, A j (π j) := by
    funext π
    exact propext ⟨fun h j hj => hj.symm ▸ h, fun h => h i rfl⟩
  have hTrue : singlePermProb n (fun _ => True) = 1 := by
    unfold singlePermProb
    rw [Finset.filter_true, Finset.card_univ, div_self]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm (Fin n)) ≠ 0)
  rw [hEq, permProb_forall_eq_prod, Finset.prod_eq_single i]
  · simpa only [A, true_implies] using singlePermProb_image x y
  · intro j _ hj
    have hA : A j = fun _ => True := by funext σ; simp [A, hj]
    rw [hA, hTrue]
  · simp

/-- The factorial-moment estimate for the actual residual degree under
coordinatewise restrictions to at most one assignment each. -/
theorem permProb_actual_residual_degree_le {n k t j : ℕ} {T H : DiGraph (Fin n)}
    (hT : IsTournament T) (hk : 0 < k) (hjt : j ≤ t) (hSize : j + 1 < n)
    (v : Fin n) (base : Fin k → Equiv.Perm (Fin n)) (D : Fin k → Finset (Fin n))
    (hD : ∀ i, (D i).card ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hOut : ∀ y, ((Finset.univ.filter (T.edge y)).card : ℝ) ≤ C)
    (hIn : ∀ y, ((Finset.univ.filter (fun z => T.edge z y)).card : ℝ) ≤ C) :
    let E (π : Fin k → Equiv.Perm (Fin n)) := ∀ i, π i ∈ agreementPerms (base i) (D i)
    let q := C / ((n - (j + 1) : ℕ) : ℝ)
    permProb n k (fun π => E π ∧ t ≤ demandIncidentDegree (residualDemand T H π) v) /
      permProb n k E ≤
      ((demandIncidentDegree H v : ℝ) / ((t + 1 - j : ℕ) : ℝ)) ^ j * q ^ (k * j) := by
  intro E q
  have hE : (permSamples n k E).Nonempty := ⟨base, mem_permSamples.mpr (fun i => by simp [agreementPerms])⟩
  apply permProb_conditional_residual_degree_le T H v E hE hjt (by dsimp [q]; positivity)
  intro S hS
  obtain ⟨hSub, hCard⟩ := Finset.mem_powersetCard.mp hS
  have h := permProb_actual_star_le hT hk v S hSub (by simpa only [hCard] using hSize)
    base D hD hC hOut hIn
  simpa only [E, q, hCard] using h

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
