import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoMatchingGeometry
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoMatchingProbability

/-! Count equations on any invariant subset of a candidate's support. -/

noncomputable section

open scoped Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

local instance (priority := 2000) closedEdgeLinearOrder {X : Type*} [LinearOrder X] :
    LinearOrder {p : X × X // p.1 < p.2} :=
  LinearOrder.lift' (fun p => toLex p.1) (toLex.injective.comp Subtype.val_injective)

local instance (priority := 3000) closedMatchingEdgeDecidableEq (n : ℕ) : DecidableEq (LengthTwoEdge n) :=
  fun a b => Classical.propDecidable (a = b)

theorem lengthTwoRestrictedMatching_card_le {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m)
    (W : Finset (Fin n)) (hW : W ⊆ a.1.1)
    (hClosed : ∀ u ∈ W, lengthTwoCandidateAction a u ∈ W)
    (tests : Finset (LengthTwoConstraint n)) (hSub : tests ⊆ lengthTwoCandidateMatchingTests a ha)
    (hEndpoints : ∀ c ∈ tests, c.1.1.1 ∈ W ∧ c.1.1.2 ∈ W) :
    tests.card ≤ lengthTwoR W.card := by
  let σ (u : W) : W := ⟨lengthTwoCandidateAction a u, hClosed _ u.property⟩
  have hσ : Function.Involutive σ := fun u => Subtype.ext (lengthTwoCandidateAction_involutive a ha u)
  have hFix (u v : W) (hu : σ u = u) (hv : σ v = v) : u = v :=
    Subtype.ext (lengthTwoCandidateAction_fixed_on_support a ha (hW u.property) (hW v.property)
      (congrArg Subtype.val hu) (congrArg Subtype.val hv))
  let X := {p : W × W // p.1 < p.2}
  let rep (c : tests) : X :=
    ⟨(⟨c.val.1.1.1, (hEndpoints _ c.property).1⟩, ⟨c.val.1.1.2, (hEndpoints _ c.property).2⟩), c.val.1.property⟩
  let lift (p : X) : LengthTwoEdge n := ⟨(p.val.1, p.val.2), p.property⟩
  have hLift (p q : X) : toLex (lift p).val < toLex (lift q).val ↔ toLex p.val < toLex q.val := by
    rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
    exact ⟨fun h => h.imp id (fun ⟨he, hl⟩ => ⟨Subtype.ext he, hl⟩),
      fun h => h.imp id (fun ⟨he, hl⟩ => ⟨congrArg Subtype.val he, hl⟩)⟩
  have hTarget (c : tests) : lift (edgeInvolution σ hσ (rep c)) = c.val.2.1 := by
    have h := lengthTwoMatching_action_eq a ha (hSub c.property)
    apply Subtype.ext
    cases hs : c.val.2.2
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      have hlt : ¬ σ (rep c).1.1 < σ (rep c).1.2 := by
        change ¬ lengthTwoCandidateAction a c.val.1.1.1 < lengthTwoCandidateAction a c.val.1.1.2
        rw [h.1, h.2]
        exact not_lt.mpr c.val.2.1.property.le
      simp only [edgeInvolution, canonicalEdge, dite_eq_right hlt]
      exact Prod.ext h.2 h.1
    · simp only [hs, ↓reduceIte] at h
      have hlt : σ (rep c).1.1 < σ (rep c).1.2 := by
        change lengthTwoCandidateAction a c.val.1.1.1 < lengthTwoCandidateAction a c.val.1.1.2
        rw [h.1, h.2]
        exact c.val.2.1.property
      simp only [edgeInvolution, canonicalEdge, dite_eq_left hlt]
      exact Prod.ext h.1 h.2
  let e (c : tests) : {p : X // toLex p.val < toLex (edgeInvolution σ hσ p).val} :=
    ⟨rep c, (hLift (rep c) (edgeInvolution σ hσ (rep c))).mp (by
      rw [hTarget c]
      exact lengthTwoCandidateMatchingTests_order a ha _ (hSub c.property))⟩
  have hInjective : Function.Injective e := by
    intro c d h
    have he : c.val.1 = d.val.1 := congrArg (fun p => lift p.val) h
    apply Subtype.ext
    exact (lengthTwoCandidateMatchingTests_isMatching a ha).2 _ (hSub c.property) _ (hSub d.property)
      c.val.1 (Or.inl rfl) (Or.inl he)
  have hCount := Fintype.card_le_of_injective e hInjective
  have hRep := @edgeInvolution_strict_representative_count (↥W) _ _ (@closedEdgeLinearOrder (↥W) _) σ hσ hFix
  change Fintype.card {p : X // toLex p.val < toLex (edgeInvolution σ hσ p).val} =
    lengthTwoR (Fintype.card (↥W)) at hRep
  rwa [Fintype.card_coe, hRep, Fintype.card_coe] at hCount

private theorem lengthTwoR_mono : Monotone lengthTwoR := by
  intro a b hab
  unfold lengthTwoR
  exact Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le_sub_right hab 1) (Nat.sub_le_sub_right hab 1))

/-- The joint success probability bound from the actual overlap and agreement
sizes, with the same exponents as the length-two second moment. -/
theorem lengthTwoCandidate_joint_prob_le {n m : ℕ}
    (a b : lengthTwoSupports n m × Equiv.Perm (Fin m))
    (ha : a ∈ lengthTwoCandidates n m) (hb : b ∈ lengthTwoCandidates n m) :
    let s := (a.1.1 ∩ b.1.1).card
    let d := (lengthTwoAgreement a b).card
    randomTournamentProb n (fun ω => lengthTwoCandidateEvent a ω ∧ lengthTwoCandidateEvent b ω) ≤
      (2 : ℝ) ^ (((lengthTwoR s : ℝ) + lengthTwoR d) / 2) / (2 : ℝ) ^ (2 * lengthTwoR m) := by
  let A := lengthTwoCandidateMatchingTests a ha
  let B := lengthTwoCandidateMatchingTests b hb
  let W := lengthTwoClosedOverlap a b
  let D := lengthTwoAgreement a b
  let restricted := A.filter fun c => c.1.1.1 ∈ W ∧ c.1.1.2 ∈ W
  let shared := restricted.image Prod.fst ∪ restricted.image fun c => c.2.1
  have hW : W ⊆ a.1.1 := fun _ hu => (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).1
  have hD : D ⊆ a.1.1 := fun _ hu => (Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).1
  have hClosed (u : Fin n) (hu : u ∈ W) : lengthTwoCandidateAction a u ∈ W :=
    lengthTwoClosedOverlap_mapsTo a b ha hu
  have hRestrict : restricted.card ≤ lengthTwoR W.card :=
    lengthTwoRestrictedMatching_card_le a ha W hW hClosed restricted
      (Finset.filter_subset _ _) (fun _ hc => (Finset.mem_filter.mp hc).2)
  have hCommon : (A ∩ B).card ≤ lengthTwoR D.card := by
    refine lengthTwoRestrictedMatching_card_le a ha D hD (fun _ hu => lengthTwoAgreement_mapsTo a b ha hb hu)
      _ Finset.inter_subset_left ?_
    intro c hc
    exact lengthTwoMatching_common_endpoints_agree a b ha hb hc
  have hVolume : shared.card ≤ 2 * lengthTwoR (a.1.1 ∩ b.1.1).card := by
    have hcard : shared.card ≤ restricted.card + restricted.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have hWcap : W.card ≤ (a.1.1 ∩ b.1.1).card := Finset.card_le_card (Finset.filter_subset _ _)
    have hc := hRestrict.trans (lengthTwoR_mono hWcap)
    omega
  refine lengthTwoCandidate_joint_prob_le_of_shared_counts a b ha hb shared _ _ ?_ hVolume hCommon
  intro q hq x hx
  let key := Quotient.mk (parityComponents (A ∪ B))
  obtain ⟨⟨c, hc, hcx⟩, _⟩ := parityMatching_saturated_cover A B
    (lengthTwoCandidateMatchingTests_isMatching a ha) (lengthTwoCandidateMatchingTests_isMatching b hb) hq hx
  have hX : key x = q := (Finset.mem_filter.mp hx).2
  have hEq : key c.1 = key c.2.1 :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨c.2.2, Finset.mem_union_left _ hc⟩)
  have hFirst : c.1 ∈ parityComponentVertices (A ∪ B) q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hcx with h | h
    · simpa only [← h] using hX
    · exact hEq.trans (h ▸ hX)
  have hRestr : c ∈ restricted := Finset.mem_filter.mpr
    ⟨hc, lengthTwoMatching_saturated_endpoints_closed a b ha hb hq hFirst⟩
  rcases hcx with rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, hRestr, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, hRestr, rfl⟩)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
