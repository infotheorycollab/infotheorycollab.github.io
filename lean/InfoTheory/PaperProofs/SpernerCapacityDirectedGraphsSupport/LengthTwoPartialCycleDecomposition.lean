import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoShortPairCycles

/-! Split a partial bijection into its short involution and its residual
bijection, preserving the exact support and overlap cardinalities. -/

noncomputable section

open scoped Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Restrict the partial bijection to the vertices in one- and two-cycles. -/
def partialReversalShortInvolution {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    Equiv.Perm (partialReversalShortVertices i j) :=
  Function.Involutive.toPerm (fun x => ⟨partialReversalAction i j x, partialReversalShortVertices_mapsTo i j x.property⟩)
    (fun x => Subtype.ext ((mem_partialReversalShortVertices i j x).mp x.property).2.2)

theorem partialReversalShortInvolution_spec {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    (ω : TournamentBits n) (hω : satisfiesParity (partialReversalTests i j) ω) :
    let f := partialReversalShortInvolution i j
    Function.Involutive f ∧ ∀ u v, f u = u → f v = v → u = v := by
  intro f
  refine ⟨fun x => Subtype.ext ((mem_partialReversalShortVertices i j x).mp x.property).2.2, ?_⟩
  intro u v hu hv
  exact Subtype.ext (partialReversalShortVertices_fixed_unique i j ω hω u.property v.property
    (congrArg Subtype.val hu) (congrArg Subtype.val hv))

private theorem shortVertices_subset_left {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    partialReversalShortVertices i j ⊆ Finset.univ.image i := by
  intro u hu
  obtain ⟨x, hx⟩ := ((mem_partialReversalShortVertices i j u).mp hu).1
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩

private theorem shortVertices_subset_right {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    partialReversalShortVertices i j ⊆ Finset.univ.image j := by
  intro u hu
  exact (Finset.mem_inter.mp (partialReversalShortVertices_subset_overlap i j hu)).2

/-- The complement of the short set on the left maps bijectively to its
complement on the right. -/
def partialReversalResidualEquiv {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    ↥((Finset.univ.image i) \ partialReversalShortVertices i j) ≃
      ↥((Finset.univ.image j) \ partialReversalShortVertices i j) := by
  let D := partialReversalShortVertices i j
  let A := Finset.univ.image i
  let B := Finset.univ.image j
  let f := partialReversalAction i j
  have hMaps (u : ↥(A \ D)) : f u ∈ B \ D := by
    have hu := Finset.mem_sdiff.mp u.property
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hu.1
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (partialReversalAction_apply i j x).symm.trans (congrArg f hx)
    · exact fun h => hu.2 (partialReversalShortVertices_of_image i j ⟨x, hx⟩ h)
  let F (u : ↥(A \ D)) : ↥(B \ D) := ⟨f u, hMaps u⟩
  apply Equiv.ofBijective F
  constructor
  · intro u v h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp u.property).1
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp v.property).1
    exact Subtype.ext (partialReversalAction_injOn i j ⟨x, hx⟩ ⟨y, hy⟩ (congrArg Subtype.val h))
  · intro v
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp v.property).1
    have hDom : i x ∈ A \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, by
      intro h
      have hIm := partialReversalShortVertices_mapsTo i j h
      rw [partialReversalAction_apply, hx] at hIm
      exact (Finset.mem_sdiff.mp v.property).2 hIm⟩
    exact ⟨⟨i x, hDom⟩, Subtype.ext ((partialReversalAction_apply i j x).trans hx)⟩

/-- Removing the short cycles subtracts exactly their cardinality from both
supports and from the common part of the two supports. -/
theorem partialReversalResidual_sizes {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    let A := Finset.univ.image i
    let B := Finset.univ.image j
    let D := partialReversalShortVertices i j
    (A \ D).card = m - D.card ∧ (B \ D).card = m - D.card ∧
      ((A \ D) ∩ (B \ D)).card = (A ∩ B).card - D.card := by
  intro A B D
  have hLeft : D ⊆ A := shortVertices_subset_left i j
  have hRight : D ⊆ B := shortVertices_subset_right i j
  have hA : A.card = m := by simp [A, Finset.card_image_of_injective, i.injective]
  have hB : B.card = m := by simp [B, Finset.card_image_of_injective, j.injective]
  refine ⟨(Finset.card_sdiff_of_subset hLeft).trans (by rw [hA]),
    (Finset.card_sdiff_of_subset hRight).trans (by rw [hB]), ?_⟩
  have hEq : (A \ D) ∩ (B \ D) = (A ∩ B) \ D := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_inter hLeft hRight)]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
