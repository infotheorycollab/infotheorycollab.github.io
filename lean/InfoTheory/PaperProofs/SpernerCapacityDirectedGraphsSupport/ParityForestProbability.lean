import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.ParityConstraintCount
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Exact probabilities for consistent parity equations indexed by a forest. -/

noncomputable section

open scoped Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem parityComponents_reachable {X : Type*} (tests : Finset (X × X × Bool))
    (G : SimpleGraph X)
    (hG : ∀ x y, G.Adj x y ↔ ∃ s : Bool, (x, y, s) ∈ tests ∨ (y, x, s) ∈ tests) :
    (parityComponents tests).r = G.Reachable := by
  funext x y
  apply propext
  let R (a b : X) := ∃ s : Bool, (a, b, s) ∈ tests
  change Relation.EqvGen R x y ↔ G.Reachable x y
  constructor
  · intro h
    induction h with
    | rel u v h =>
      obtain ⟨s, hs⟩ := h
      exact ((hG u v).mpr ⟨s, Or.inl hs⟩).reachable
    | refl u => exact SimpleGraph.Reachable.refl u
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  · rintro ⟨w⟩
    induction w with
    | nil => exact Relation.EqvGen.refl _
    | @cons u v z huv _ ih =>
      obtain ⟨s, hs | hs⟩ := (hG u v).mp huv
      · exact Relation.EqvGen.trans u v z (Relation.EqvGen.rel (r := R) u v ⟨s, hs⟩) ih
      · exact Relation.EqvGen.trans u v z
          (Relation.EqvGen.symm v u (Relation.EqvGen.rel (r := R) v u ⟨s, hs⟩)) ih

/-- Every undirected edge in an acyclic constraint graph contributes one
independent bit equation, provided the constraints are jointly consistent. -/
theorem boolProb_satisfiesParity_of_forest {X : Type*} [Fintype X]
    (tests : Finset (X × X × Bool)) (G : SimpleGraph X)
    (hG : ∀ x y, G.Adj x y ↔ ∃ s : Bool, (x, y, s) ∈ tests ∨ (y, x, s) ∈ tests)
    (hForest : G.IsAcyclic) (base : X → Bool) (hbase : satisfiesParity tests base) :
    boolProb X (satisfiesParity tests) = (2 : ℝ) ^ (-(G.edgeSet.ncard : ℤ)) := by
  have hquot : Quotient (parityComponents tests) = G.ConnectedComponent := by
    change Quot (parityComponents tests).r = Quot G.Reachable
    rw [parityComponents_reachable tests G hG]
  have h := boolProb_satisfiesParity tests base hbase
  dsimp only at h
  simp only [← Nat.card_eq_fintype_card] at h
  have hcard := hForest.ncard_edgeSet_add_card_connectedComponent
  rw [hquot, ← hcard, add_comm G.edgeSet.ncard, pow_add] at h
  simpa only [div_mul_cancel_left₀ (by positivity : (2 : ℝ) ^ Nat.card G.ConnectedComponent ≠ 0),
    zpow_neg, zpow_natCast, one_div] using h

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
