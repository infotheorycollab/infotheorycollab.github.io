import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoInvolutionMatching

/-! The actions of the candidate involutions on the endpoints of their equations. -/

noncomputable section

open scoped Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

local instance (priority := 3000) geometryEdgeDecidableEq (n : ℕ) : DecidableEq (LengthTwoEdge n) :=
  fun a b => Classical.propDecidable (a = b)

attribute [local instance] candidateEdgeLinearOrder

private def candidateSupportIso {n m : ℕ} (s : lengthTwoSupports n m) : Fin m ≃o s.1 :=
  s.1.orderIsoOfFin (Finset.mem_powersetCard.mp s.2).2

/-- Extend the candidate action by the identity outside its support. -/
def lengthTwoCandidateAction {n m : ℕ} (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin n) :=
  Equiv.Perm.ofSubtype ((candidateSupportIso a.1).toEquiv.permCongr a.2)

theorem lengthTwoCandidateAction_apply {n m : ℕ} (a : lengthTwoSupports n m × Equiv.Perm (Fin m))
    (x : Fin m) :
    lengthTwoCandidateAction a (lengthTwoSupportEmbedding a.1 x) = lengthTwoSupportEmbedding a.1 (a.2 x) := by
  let e := candidateSupportIso a.1
  change
    Equiv.Perm.ofSubtype (e.toEquiv.permCongr a.2) (e x).val = (e (a.2 x)).val
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ (e x).property, Equiv.permCongr_apply]
  simp

theorem lengthTwoCandidateAction_eq_of_on_support {n m : ℕ}
    (s : lengthTwoSupports n m) (σ τ : Equiv.Perm (Fin m))
    (h : ∀ u ∈ s.1, lengthTwoCandidateAction (s, σ) u = lengthTwoCandidateAction (s, τ) u) :
    σ = τ := by
  apply Equiv.ext
  intro x
  let i := lengthTwoSupportEmbedding s
  have hm : i x ∈ s.1 := Finset.orderEmbOfFin_mem _ _ _
  have he := h (i x) hm
  rw [lengthTwoCandidateAction_apply, lengthTwoCandidateAction_apply] at he
  exact i.injective he

theorem mem_involutionMatchingTests {X : Type*} [Fintype X] [LinearOrder X]
    (σ : X → X) (sign : X → Bool) (c : X × X × Bool) :
    c ∈ involutionMatchingTests σ sign ↔ ∃ p, p < σ p ∧ (p, σ p, sign p) = c := by
  simp only [involutionMatchingTests, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

theorem lengthTwoCandidateAction_involutive {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m) :
    Function.Involutive (lengthTwoCandidateAction a) := by
  have h := (lengthTwoInvolutionCandidate_properties (Fintype.card_fin m) (Finset.mem_product.mp ha).2).1
  let e := candidateSupportIso a.1
  intro u
  by_cases hu : u ∈ a.1.1
  · obtain ⟨x, hx⟩ := e.surjective ⟨u, hu⟩
    have he : lengthTwoSupportEmbedding a.1 x = u := congrArg Subtype.val hx
    rw [← he, lengthTwoCandidateAction_apply, lengthTwoCandidateAction_apply, h x]
  · have he : lengthTwoCandidateAction a u = u := Equiv.Perm.ofSubtype_apply_of_not_mem _ hu
    rw [he, he]

theorem lengthTwoCandidateAction_fixed_on_support {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m)
    {u v : Fin n} (hu : u ∈ a.1.1) (hv : v ∈ a.1.1)
    (hU : lengthTwoCandidateAction a u = u) (hV : lengthTwoCandidateAction a v = v) : u = v := by
  have h := (lengthTwoInvolutionCandidate_properties (Fintype.card_fin m) (Finset.mem_product.mp ha).2).2
  let e := candidateSupportIso a.1
  obtain ⟨i, hi⟩ := e.surjective ⟨u, hu⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨v, hv⟩
  have hi' : lengthTwoSupportEmbedding a.1 i = u := congrArg Subtype.val hi
  have hj' : lengthTwoSupportEmbedding a.1 j = v := congrArg Subtype.val hj
  rw [← hi', lengthTwoCandidateAction_apply] at hU
  rw [← hj', lengthTwoCandidateAction_apply] at hV
  rw [← hi', ← hj', h i j ((lengthTwoSupportEmbedding a.1).injective hU) ((lengthTwoSupportEmbedding a.1).injective hV)]

/-- The sign of a matching equation specifies the order of the two endpoint
images, so an identical equation specifies an identical action on both endpoints. -/
theorem lengthTwoMatching_action_eq {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m)
    {c : LengthTwoConstraint n} (hc : c ∈ lengthTwoCandidateMatchingTests a ha) :
    lengthTwoCandidateAction a c.1.1.1 = (if c.2.2 then c.2.1.1.1 else c.2.1.1.2) ∧
      lengthTwoCandidateAction a c.1.1.2 = (if c.2.2 then c.2.1.1.2 else c.2.1.1.1) := by
  let i := lengthTwoSupportEmbedding a.1
  obtain ⟨b, hb, rfl⟩ := (mem_embedParityTests (orderedSupport_edges i) _ c).mp hc
  obtain ⟨p, _, rfl⟩ := (mem_involutionMatchingTests _ _ b).mp hb
  change lengthTwoCandidateAction a (i p.1.1) = _ ∧ lengthTwoCandidateAction a (i p.1.2) = _
  rw [lengthTwoCandidateAction_apply, lengthTwoCandidateAction_apply]
  by_cases h : a.2 p.1.1 < a.2 p.1.2
  · simp [edgeReversalSign, edgeInvolution, canonicalEdge, h, orderedSupport_edges, i] <;> exact ⟨rfl, rfl⟩
  · simp [edgeReversalSign, edgeInvolution, canonicalEdge, h, orderedSupport_edges, i] <;> exact ⟨rfl, rfl⟩

/-- The part of the overlap preserved by the first candidate's action. -/
def lengthTwoClosedOverlap {n m : ℕ} (a b : lengthTwoSupports n m × Equiv.Perm (Fin m)) :
    Finset (Fin n) :=
  let I := a.1.1 ∩ b.1.1
  I.filter fun u => lengthTwoCandidateAction a u ∈ I

theorem lengthTwoClosedOverlap_mapsTo {n m : ℕ}
    (a b : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m)
    {u : Fin n} (hu : u ∈ lengthTwoClosedOverlap a b) :
    lengthTwoCandidateAction a u ∈ lengthTwoClosedOverlap a b := by
  obtain ⟨hI, hImage⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hImage, (lengthTwoCandidateAction_involutive a ha u).symm ▸ hI⟩

/-- The two actions agree on this subset of the support overlap. -/
def lengthTwoAgreement {n m : ℕ} (a b : lengthTwoSupports n m × Equiv.Perm (Fin m)) : Finset (Fin n) :=
  (a.1.1 ∩ b.1.1).filter fun u => lengthTwoCandidateAction a u = lengthTwoCandidateAction b u

theorem lengthTwoCandidateAction_mem_support {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) {u : Fin n} (hu : u ∈ a.1.1) :
    lengthTwoCandidateAction a u ∈ a.1.1 := by
  let e := candidateSupportIso a.1
  rw [lengthTwoCandidateAction, Equiv.Perm.ofSubtype_apply_of_mem _ hu]
  exact ((e.toEquiv.permCongr a.2) ⟨u, hu⟩).property

theorem lengthTwoAgreement_mapsTo {n m : ℕ}
    (a b : lengthTwoSupports n m × Equiv.Perm (Fin m))
    (ha : a ∈ lengthTwoCandidates n m) (hb : b ∈ lengthTwoCandidates n m)
    {u : Fin n} (hu : u ∈ lengthTwoAgreement a b) :
    lengthTwoCandidateAction a u ∈ lengthTwoAgreement a b := by
  obtain ⟨hI, hImage⟩ := Finset.mem_filter.mp hu
  obtain ⟨hA, hB⟩ := Finset.mem_inter.mp hI
  refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨lengthTwoCandidateAction_mem_support a hA, ?_⟩, ?_⟩
  · rw [hImage]
    exact lengthTwoCandidateAction_mem_support b hB
  · rw [lengthTwoCandidateAction_involutive a ha u, hImage, lengthTwoCandidateAction_involutive b hb u]

theorem lengthTwoMatching_edge_mem {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m)
    {c : LengthTwoConstraint n} (hc : c ∈ lengthTwoCandidateMatchingTests a ha)
    {x : LengthTwoEdge n} (hx : x = c.1 ∨ x = c.2.1) :
    x.1.1 ∈ a.1.1 ∧ x.1.2 ∈ a.1.1 := by
  have h := lengthTwoCandidateMatchingTests_edge_support a ha hc hx
  have he := Finset.range_orderEmbOfFin a.1.1 (Finset.mem_powersetCard.mp a.1.2).2
  change Set.range (lengthTwoSupportEmbedding a.1) = (a.1.1 : Set (Fin n)) at he
  rw [he] at h
  exact h

theorem lengthTwoMatching_common_endpoints_agree {n m : ℕ}
    (a b : lengthTwoSupports n m × Equiv.Perm (Fin m))
    (ha : a ∈ lengthTwoCandidates n m) (hb : b ∈ lengthTwoCandidates n m)
    {c : LengthTwoConstraint n} (hc : c ∈ lengthTwoCandidateMatchingTests a ha ∩ lengthTwoCandidateMatchingTests b hb) :
    c.1.1.1 ∈ lengthTwoAgreement a b ∧ c.1.1.2 ∈ lengthTwoAgreement a b := by
  obtain ⟨hA, hB⟩ := Finset.mem_inter.mp hc
  have hu := lengthTwoMatching_edge_mem a ha hA (Or.inl rfl)
  have hv := lengthTwoMatching_edge_mem b hb hB (Or.inl rfl)
  have hActA := lengthTwoMatching_action_eq a ha hA
  have hActB := lengthTwoMatching_action_eq b hb hB
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hu.1, hv.1⟩, hActA.1.trans hActB.1.symm⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hu.2, hv.2⟩, hActA.2.trans hActB.2.symm⟩⟩

/-- Both endpoints of a bit in a saturated component, and their images
under the first involution, are in the common support. -/
theorem lengthTwoMatching_saturated_endpoints_closed {n m : ℕ}
    (a b : lengthTwoSupports n m × Equiv.Perm (Fin m))
    (ha : a ∈ lengthTwoCandidates n m) (hb : b ∈ lengthTwoCandidates n m)
    {q : Quotient (parityComponents (lengthTwoCandidateMatchingTests a ha ∪ lengthTwoCandidateMatchingTests b hb))}
    (hq : q ∈ parityDoublySaturatedComponents (lengthTwoCandidateMatchingTests a ha) (lengthTwoCandidateMatchingTests b hb))
    {x : LengthTwoEdge n}
    (hx : x ∈ parityComponentVertices (lengthTwoCandidateMatchingTests a ha ∪ lengthTwoCandidateMatchingTests b hb) q) :
    x.1.1 ∈ lengthTwoClosedOverlap a b ∧ x.1.2 ∈ lengthTwoClosedOverlap a b := by
  let A := lengthTwoCandidateMatchingTests a ha
  let B := lengthTwoCandidateMatchingTests b hb
  let key := Quotient.mk (parityComponents (A ∪ B))
  let I := a.1.1 ∩ b.1.1
  have hA := lengthTwoCandidateMatchingTests_isMatching a ha
  have hB := lengthTwoCandidateMatchingTests_isMatching b hb
  have hOverlap (y : LengthTwoEdge n) (hy : key y = q) : y.1.1 ∈ I ∧ y.1.2 ∈ I := by
    have hy' : y ∈ parityComponentVertices (A ∪ B) q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    obtain ⟨⟨c, hc, hcy⟩, ⟨d, hd, hdy⟩⟩ := parityMatching_saturated_cover A B hA hB hq hy'
    have hLeft := lengthTwoMatching_edge_mem a ha hc hcy
    have hRight := lengthTwoMatching_edge_mem b hb hd hdy
    exact ⟨Finset.mem_inter.mpr ⟨hLeft.1, hRight.1⟩, Finset.mem_inter.mpr ⟨hLeft.2, hRight.2⟩⟩
  obtain ⟨⟨c, hc, hcx⟩, _⟩ := parityMatching_saturated_cover A B hA hB hq hx
  have hX : key x = q := (Finset.mem_filter.mp hx).2
  have hEq : key c.1 = key c.2.1 :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨c.2.2, Finset.mem_union_left _ hc⟩)
  have hAct := lengthTwoMatching_action_eq a ha hc
  have hInv := lengthTwoCandidateAction_involutive a ha
  rcases hcx with rfl | rfl
  · obtain ⟨h₁, h₂⟩ := hOverlap c.1 hX
    obtain ⟨h₃, h₄⟩ := hOverlap c.2.1 (hEq.symm.trans hX)
    have hImage₁ : lengthTwoCandidateAction a c.1.1.1 ∈ I := by rw [hAct.1]; split <;> assumption
    have hImage₂ : lengthTwoCandidateAction a c.1.1.2 ∈ I := by rw [hAct.2]; split <;> assumption
    exact ⟨Finset.mem_filter.mpr ⟨h₁, hImage₁⟩, Finset.mem_filter.mpr ⟨h₂, hImage₂⟩⟩
  · obtain ⟨h₁, h₂⟩ := hOverlap c.1 (hEq.trans hX)
    obtain ⟨h₃, h₄⟩ := hOverlap c.2.1 hX
    have hImage : lengthTwoCandidateAction a c.2.1.1.1 ∈ I ∧ lengthTwoCandidateAction a c.2.1.1.2 ∈ I := by
      cases hs : c.2.2
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hAct
        rw [← hAct.2, ← hAct.1, hInv, hInv]
        exact ⟨h₂, h₁⟩
      · simp only [hs, ↓reduceIte] at hAct
        rw [← hAct.1, ← hAct.2, hInv, hInv]
        exact ⟨h₁, h₂⟩
    exact ⟨Finset.mem_filter.mpr ⟨h₃, hImage.1⟩, Finset.mem_filter.mpr ⟨h₄, hImage.2⟩⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
