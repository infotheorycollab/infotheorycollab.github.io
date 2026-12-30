import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationNeighborhoodMass

/-! Resampling-count bounds for the published permutation swapping theorem. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ a, 0 ≤ x a) (h1 : ∀ a, x a ≤ 1) :
    1 - (∑ i ∈ s, x i) ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      _ ≤ (1 - x a) * (1 - (∑ i ∈ s, x i)) := by
        have hSum : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i _ => h0 i
        nlinarith only [mul_nonneg (h0 a) hSum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 a))

/-- The mass condition gives the product criterion of Harris and Srinivasan
(Theory of Computing, 2017, Theorem 6.1), with weights twice the atom probabilities. -/
theorem permClosedNhdMass_product_criterion {n k : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → Finset (Fin k × Fin n × Fin n))
    (hMass : ∀ a, permClosedNhdMass P a ≤ 1 / 2) (a : ι) :
    let x a := 2 * permProb n k (permCanonicalEvent (P a))
    x a ≤ 1 / 2 ∧
      permProb n k (permCanonicalEvent (P a)) ≤ x a * ∏ b ∈ (permClosedNhd P a).erase a, (1 - x b) := by
  intro x
  have hx0 (b : ι) : 0 ≤ x b := by dsimp [x, permProb]; positivity
  have hxa (b : ι) : x b ≤ (1 : ℝ) / 2 := by
    have hb : b ∈ permClosedNhd P b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    exact (Finset.single_le_sum (fun c _ => hx0 c) hb).trans (hMass b)
  have hSum : (∑ b ∈ (permClosedNhd P a).erase a, x b) ≤ (1 : ℝ) / 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun b _ _ => hx0 b)).trans (hMass a)
  have hProd : (1 : ℝ) / 2 ≤ ∏ b ∈ (permClosedNhd P a).erase a, (1 - x b) :=
    (show (1 : ℝ) / 2 ≤ 1 - (∑ b ∈ (permClosedNhd P a).erase a, x b) by linarith).trans
      (one_sub_sum_le_prod_one_sub _ _ hx0 (fun b => (hxa b).trans (by norm_num)))
  refine ⟨hxa a, ?_⟩
  calc
    _ = x a * (1 / 2) := by dsimp [x]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hProd (hx0 a)


/-- Every enumerated canonical star atom occurs for a witnessed tuple, and
hence has a strictly positive weight in the constructive local lemma. -/
theorem highDegreeStarAtom_probability_pos {n k t : ℕ} {T H : DiGraph (Fin n)}
    (a : HighDegreeAtomIndex k T H t) :
    0 < permProb n k (permCanonicalEvent a.2.1) := by
  obtain ⟨π, _, hπ⟩ := Finset.mem_image.mp a.2.2
  have hCanonical : permCanonicalEvent a.2.1 π := by
    rw [← hπ]
    exact (permCanonicalEvent_demandStarAssignments H a.1 π π).mpr (fun _ _ _ => rfl)
  have hCount (decide : DecidablePred (permCanonicalEvent a.2.1)) :
      0 < (@Finset.filter _ (permCanonicalEvent a.2.1) decide Finset.univ).card :=
    Finset.card_pos.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCanonical⟩⟩
  unfold permProb
  exact div_pos (by exact_mod_cast hCount _) (by positivity)

/-- The total expected-resampling bound from Theorem 6.1 is at most four
times the sum of the centerwise high-degree probabilities. -/
theorem highDegreeStarAtoms_swap_total_le {n k t : ℕ} (T H : DiGraph (Fin n))
    (hMass : ∀ a : HighDegreeAtomIndex k T H t,
      permClosedNhdMass (fun b : HighDegreeAtomIndex k T H t => b.2.1) a ≤ 1 / 2)
    {δ : ℝ} (hTail : ∀ v, permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v) ≤ δ) :
    let x (a : HighDegreeAtomIndex k T H t) := 2 * permProb n k (permCanonicalEvent a.2.1)
    (∑ a : HighDegreeAtomIndex k T H t, x a / (1 - x a)) ≤ 4 * (n : ℝ) * δ := by
  intro x
  have hMassSum :
      (∑ a : HighDegreeAtomIndex k T H t, permProb n k (permCanonicalEvent a.2.1)) =
        ∑ v : Fin n, permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v) := by
    simpa only [Finset.mem_univ, if_true] using
      (highDegreeStarAtoms_sum_by_center (k := k) (t := t) T H Finset.univ)
  calc
    _ ≤ ∑ a : HighDegreeAtomIndex k T H t, 2 * x a := by
      apply Finset.sum_le_sum
      intro a _
      have hx : x a ≤ 1 / 2 := (permClosedNhdMass_product_criterion _ hMass a).1
      have hx0 : 0 ≤ x a := by dsimp [x, permProb]; positivity
      apply (div_le_iff₀ (by linarith : 0 < 1 - x a)).mpr
      nlinarith only [mul_nonneg hx0 (show 0 ≤ 1 - 2 * x a by linarith)]
    _ = 4 * (∑ a : HighDegreeAtomIndex k T H t, permProb n k (permCanonicalEvent a.2.1)) := by
      simp only [x, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      rw [hMassSum, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ ≤ ∑ _v : Fin n, δ := Finset.sum_le_sum fun v _ => hTail v
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
