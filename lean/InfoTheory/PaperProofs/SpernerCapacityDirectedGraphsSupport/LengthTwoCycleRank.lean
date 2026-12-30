import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialParity
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.ParityComponentRank

/-! The actual pair variables that can contribute cycle savings. -/

noncomputable section

open scoped Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

theorem partialReversalTests_card {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    (partialReversalTests i j).card = Fintype.card (LengthTwoEdge m) := by
  rw [partialReversalTests, Finset.card_image_of_injective, Finset.card_univ]
  intro a b h
  exact (orderedSupport_edges i).injective (congrArg Prod.fst h)

/-- A pair variable in a saturated component lies in the alphabet overlap. -/
theorem partialReversal_saturated_mem_overlap {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    {q : Quotient (parityComponents (partialReversalTests i j))}
    (hSat : q ∈ paritySaturatedComponents (partialReversalTests i j))
    {x : LengthTwoEdge n} (hx : Quotient.mk (parityComponents (partialReversalTests i j)) x = q) :
    x.1.1 ∈ Set.range i ∩ Set.range j ∧ x.1.2 ∈ Set.range i ∩ Set.range j := by
  have hSource := (mem_paritySaturatedComponents (partialReversalTests i j) q).mp hSat x hx
  have hTarget := paritySaturatedComponents_mem_targets (partialReversalTests i j)
    (partialReversalTests_domain_injOn i j) (partialReversalTests_image_injOn i j) hSat hx
  have hSource' : ∃ a ∈ partialReversalTests i j, a.1 = x := by
    letI : DecidableEq (LengthTwoEdge n) := fun u v => Classical.propDecidable (u = v)
    exact Finset.mem_image.mp hSource
  obtain ⟨a, ha, ea⟩ := hSource'
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
  have hIn : x.1.1 ∈ Set.range i ∧ x.1.2 ∈ Set.range i := by
    rw [← ea]
    exact ⟨⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩⟩
  have hTarget' : ∃ b ∈ partialReversalTests i j, b.2.1 = x := by
    letI : DecidableEq (LengthTwoEdge n) := fun u v => Classical.propDecidable (u = v)
    exact Finset.mem_image.mp hTarget
  obtain ⟨b, hb, eb⟩ := hTarget'
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hb
  have hOut : x.1.1 ∈ Set.range j ∧ x.1.2 ∈ Set.range j := by
    rw [← eb]
    by_cases h : j r.1.1 < j r.1.2
    · exact ⟨⟨r.1.1, by simp [canonicalEdge, h]⟩, ⟨r.1.2, by simp [canonicalEdge, h]⟩⟩
    · exact ⟨⟨r.1.2, by simp [canonicalEdge, h]⟩, ⟨r.1.1, by simp [canonicalEdge, h]⟩⟩
  exact ⟨⟨hIn.1, hOut.1⟩, ⟨hIn.2, hOut.2⟩⟩

/-- A singleton cyclic component in a consistent system is a genuine
transposition of the two alphabet symbols, with a vacuous parity equation. -/
theorem partialReversal_singleton_transposition {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    {q : Quotient (parityComponents (partialReversalTests i j))}
    (hSat : q ∈ paritySaturatedComponents (partialReversalTests i j))
    (hOne : (parityComponentVertices (partialReversalTests i j) q).card = 1)
    (ω : TournamentBits n) (hω : satisfiesParity (partialReversalTests i j) ω) :
    ∃ (a b : Fin m) (hab : a < b), i a = j b ∧ i b = j a ∧
      Quotient.mk (parityComponents (partialReversalTests i j))
        (orderedSupport_edges i ⟨(a, b), hab⟩) = q := by
  let tests := partialReversalTests i j
  let key := Quotient.mk (parityComponents tests)
  let V := parityComponentVertices tests q
  obtain ⟨u, hu⟩ := parityComponentVertices_nonempty tests q
  have huq : key u = q := (Finset.mem_filter.mp hu).2
  have hSource : ∃ c ∈ tests, c.1 = u := by
    letI : DecidableEq (LengthTwoEdge n) := fun x y => Classical.propDecidable (x = y)
    exact Finset.mem_image.mp ((mem_paritySaturatedComponents tests q).mp hSat u huq)
  obtain ⟨c, hc, hcu⟩ := hSource
  have hcv : key c.2.1 = q := by
    rw [← huq, ← hcu]
    exact (Quotient.sound (Relation.EqvGen.rel c.1 c.2.1 ⟨c.2.2, hc⟩)).symm
  have hcEq : c.2.1 = c.1 := by
    have hs₁ : c.1 ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu.symm ▸ huq⟩
    have hs₂ : c.2.1 ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv⟩
    exact (Finset.card_le_one.mp hOne.le) _ hs₂ _ hs₁
  have hcSign : c.2.2 = false := by
    have h := hω c hc
    rw [hcEq] at h
    cases hs : c.2.2
    · rfl
    · rw [hs] at h
      cases hω' : ω c.1 <;> simp [hω'] at h
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hc
  have hNot : ¬ j p.1.1 < j p.1.2 := of_decide_eq_false hcSign
  have hFirst := congrArg (fun e : LengthTwoEdge n => e.1.1) hcEq
  have hSecond := congrArg (fun e : LengthTwoEdge n => e.1.2) hcEq
  have hFirstRead : (orderedSupport_edges i p).1.1 = i p.1.1 := rfl
  have hSecondRead : (orderedSupport_edges i p).1.2 = i p.1.2 := rfl
  rw [hFirstRead] at hFirst
  rw [hSecondRead] at hSecond
  refine ⟨p.1.1, p.1.2, p.2, ?_, ?_, ?_⟩
  · simpa [canonicalEdge, hNot] using hFirst.symm
  · simpa [canonicalEdge, hNot] using hSecond.symm
  · exact (congrArg key (show orderedSupport_edges i p = u from hcu)).trans huq

/-- The exact number of equations, discounted only by saturated components,
bounds the probability of an arc-reversing partial bijection. -/
theorem partialReversal_prob_le_of_saturated {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    boolProb (LengthTwoEdge n) (fun ω => ∀ x y, (tournamentOfBits n ω).edge (i x) (i y) ↔
      (tournamentOfBits n ω).edge (j y) (j x)) ≤
      (2 : ℝ) ^ (paritySaturatedComponents (partialReversalTests i j)).card /
        (2 : ℝ) ^ Fintype.card (LengthTwoEdge m) := by
  have hEvent := funext fun ω => propext (partialReversal_iff_satisfiesParity i j ω)
  rw [hEvent, ← partialReversalTests_card i j]
  exact boolProb_satisfiesParity_le_of_saturated _ (partialReversalTests_domain_injOn i j)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
