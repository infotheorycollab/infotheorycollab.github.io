import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialCandidates
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoRefinedCycleCount

/-! Interpret the cycle bounds on the exact partial-bijection candidates. -/

noncomputable section

open scoped Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

abbrev lengthTwoPartialDomain {n m : ℕ} (a : LengthTwoPartialCandidate n m) : Fin m ↪o Fin n :=
  lengthTwoSupportEmbedding a.1

abbrev lengthTwoPartialImage {n m : ℕ} (a : LengthTwoPartialCandidate n m) : Fin m ↪ Fin n :=
  a.2.2.toEmbedding.trans (lengthTwoSupportEmbedding a.2.1).toEmbedding

abbrev lengthTwoPartialShortSet {n m : ℕ} (a : LengthTwoPartialCandidate n m) : Finset (Fin n) :=
  partialReversalShortVertices (lengthTwoPartialDomain a) (lengthTwoPartialImage a)

theorem lengthTwoPartialDomain_range {n m : ℕ} (a : LengthTwoPartialCandidate n m) :
    Set.range (lengthTwoPartialDomain a) = (a.1.val : Set (Fin n)) := by
  unfold lengthTwoPartialDomain lengthTwoSupportEmbedding
  exact Finset.range_orderEmbOfFin _ _

theorem lengthTwoPartialImage_range {n m : ℕ} (a : LengthTwoPartialCandidate n m) :
    Set.range (lengthTwoPartialImage a) = (a.2.1.val : Set (Fin n)) := by
  rw [show Set.range (lengthTwoPartialImage a) = Set.range (lengthTwoSupportEmbedding a.2.1) by
    ext u
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨a.2.2 x, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := a.2.2.surjective x
      exact ⟨y, rfl⟩]
  unfold lengthTwoSupportEmbedding
  exact Finset.range_orderEmbOfFin _ _

theorem lengthTwoPartialOverlap_eq {n m : ℕ} (a : LengthTwoPartialCandidate n m) :
    partialReversalOverlap (lengthTwoPartialDomain a) (lengthTwoPartialImage a) = a.1.val ∩ a.2.1.val := by
  ext u
  rw [mem_partialReversalOverlap, lengthTwoPartialDomain_range, lengthTwoPartialImage_range,
    Finset.mem_inter]
  rfl

/-- Every non-involutive candidate omits at least one domain vertex from
its one- and two-cycles. -/
theorem lengthTwoPartialShort_card_lt_of_nonInvolutive {n m : ℕ} (a : LengthTwoPartialCandidate n m)
    (hNon : lengthTwoNonInvolutive a) :
    (partialReversalShortVertices (lengthTwoPartialDomain a) (lengthTwoPartialImage a)).card < m := by
  let i := lengthTwoPartialDomain a
  let j := lengthTwoPartialImage a
  let D := partialReversalShortVertices i j
  have hOverlap := partialReversalShortVertices_subset_overlap i j
  rw [lengthTwoPartialOverlap_eq a] at hOverlap
  have hAs : D ⊆ a.1.val := hOverlap.trans Finset.inter_subset_left
  have hBs : D ⊆ a.2.1.val := hOverlap.trans Finset.inter_subset_right
  have hAc : a.1.val.card = m := (Finset.mem_powersetCard.mp a.1.property).2
  have hBc : a.2.1.val.card = m := (Finset.mem_powersetCard.mp a.2.1.property).2
  by_contra! h
  have hAe : D = a.1.val := Finset.eq_of_subset_of_card_le hAs (by rw [hAc]; exact h)
  have hBe : D = a.2.1.val := Finset.eq_of_subset_of_card_le hBs (by rw [hBc]; exact h)
  have hSupp : a.1 = a.2.1 := Subtype.ext (hAe.symm.trans hBe)
  have hApply (x : Fin m) : partialReversalAction i j (i x) = i (a.2.2 x) := by
    rw [partialReversalAction_apply]
    change lengthTwoSupportEmbedding a.2.1 (a.2.2 x) = lengthTwoSupportEmbedding a.1 (a.2.2 x)
    rw [hSupp]
  have hInv : Function.Involutive a.2.2 := by
    intro x
    have hiD : i x ∈ D := by
      rw [hAe]
      have h := Set.mem_range_self x (f := i)
      rwa [lengthTwoPartialDomain_range a] at h
    have hSquare := ((mem_partialReversalShortVertices i j (i x)).mp hiD).2.2
    rw [hApply x, hApply (a.2.2 x)] at hSquare
    exact i.injective hSquare
  exact hNon.elim (fun hNe => hNe hSupp) (fun hNe => hNe hInv)

/-- The two probability bounds have the same candidate event as the
non-involutive union bound. -/
theorem lengthTwoPartialEvent_probability_bounds {n m : ℕ} (a : LengthTwoPartialCandidate n m) :
    let b := (a.1.val ∩ a.2.1.val).card
    let d := (partialReversalShortVertices (lengthTwoPartialDomain a) (lengthTwoPartialImage a)).card
    randomTournamentProb n (lengthTwoPartialEvent a) ≤ (2 : ℝ) ^ ((b : ℝ) ^ 2 / 4) / (2 : ℝ) ^ m.choose 2 ∧
      randomTournamentProb n (lengthTwoPartialEvent a) ≤
        (2 : ℝ) ^ (d * d / 4 + (b.choose 2 - d.choose 2) / 3) / (2 : ℝ) ^ m.choose 2 := by
  intro b d
  have hCard : Fintype.card (LengthTwoEdge m) = m.choose 2 := by
    simpa [lengthTwoPairVariables] using lengthTwoPairVariables_card (Finset.univ : Finset (Fin m))
  have hEq : (partialReversalOverlap (lengthTwoPartialDomain a) (lengthTwoPartialImage a)).card = b :=
    congrArg Finset.card (lengthTwoPartialOverlap_eq a)
  have hEvent : lengthTwoPartialEvent a = fun (ω : TournamentBits n) =>
      ∀ x y, (tournamentOfBits n ω).edge (lengthTwoPartialDomain a x) (lengthTwoPartialDomain a y) ↔
        (tournamentOfBits n ω).edge (lengthTwoPartialImage a y) (lengthTwoPartialImage a x) := by
    funext ω
    rfl
  rw [randomTournamentProb_eq_boolProb, hEvent]
  constructor
  · simpa only [hEq, hCard] using partialReversal_prob_le_of_overlap (lengthTwoPartialDomain a) (lengthTwoPartialImage a)
  · simpa only [hEq, d] using partialReversal_prob_le_refined (lengthTwoPartialDomain a) (lengthTwoPartialImage a)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
