import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.ParityForestProbability

/-! Bounds from acyclic subsets of a signed constraint system. -/

noncomputable section

open scoped Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A forest of constraints bounds the probability of the full event by
one factor of one half for each edge of the forest. -/
theorem boolProb_satisfiesParity_le_of_forest_subset {X : Type*} [Fintype X]
    (tests forest : Finset (X × X × Bool)) (hsub : forest ⊆ tests) (G : SimpleGraph X)
    (hG : ∀ x y, G.Adj x y ↔ ∃ s : Bool, (x, y, s) ∈ forest ∨ (y, x, s) ∈ forest)
    (hForest : G.IsAcyclic) :
    boolProb X (satisfiesParity tests) ≤ (2 : ℝ) ^ (-(G.edgeSet.ncard : ℤ)) := by
  have hmono (ω : X → Bool) (h : satisfiesParity tests ω) : satisfiesParity forest ω :=
    fun c hc => h c (hsub hc)
  by_cases hex : ∃ ω, satisfiesParity tests ω
  · obtain ⟨base, hbase⟩ := hex
    rw [← boolProb_satisfiesParity_of_forest forest G hG hForest base (hmono base hbase)]
    unfold boolProb boolExpect
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (by positivity)
    by_cases h : satisfiesParity tests ω
    · simp [h, hmono ω h]
    · by_cases h' : satisfiesParity forest ω <;> simp [h, h']
  · have hNone (ω : X → Bool) : ¬ satisfiesParity tests ω := fun h => hex ⟨ω, h⟩
    unfold boolProb boolExpect
    simp only [hNone, if_false, Finset.sum_const_zero, zero_div]
    positivity

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
