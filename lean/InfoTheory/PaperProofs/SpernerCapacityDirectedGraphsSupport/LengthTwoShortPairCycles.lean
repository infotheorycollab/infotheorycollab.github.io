import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoShortVertexCycles

/-! A pair component of size at most two uses only short vertex cycles. -/

noncomputable section

open scoped Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem twoSteps_return_of_small_saturated_component {X : Type*} [Fintype X]
    (tests : Finset (X × X × Bool)) (hTarget : Set.InjOn (fun c : X × X × Bool => c.2.1) tests)
    {q : Quotient (parityComponents tests)} (hSat : q ∈ paritySaturatedComponents tests)
    {x : X} (hx : Quotient.mk (parityComponents tests) x = q)
    (hSmall : (parityComponentVertices tests q).card ≤ 2) :
    ∃ c ∈ tests, ∃ d ∈ tests, c.1 = x ∧ d.1 = c.2.1 ∧ d.2.1 = x := by
  let key := Quotient.mk (parityComponents tests)
  let V := parityComponentVertices tests q
  have hSource {u : X} (hu : key u = q) : ∃ c ∈ tests, c.1 = u := by
    letI : DecidableEq X := fun v w => Classical.propDecidable (v = w)
    exact Finset.mem_image.mp ((mem_paritySaturatedComponents tests q).mp hSat u hu)
  have hEdge {c : X × X × Bool} (hc : c ∈ tests) : key c.1 = key c.2.1 :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨c.2.2, hc⟩)
  obtain ⟨c, hc, hcx⟩ := hSource hx
  have hy : key c.2.1 = q := (hEdge hc).symm.trans (hcx.symm ▸ hx)
  by_cases he : c.2.1 = x
  · exact ⟨c, hc, c, hc, hcx, hcx.trans he.symm, he⟩
  obtain ⟨d, hd, hdy⟩ := hSource hy
  have hz : key d.2.1 = q := (hEdge hd).symm.trans (hdy.symm ▸ hy)
  have hNe : d.2.1 ≠ c.2.1 := by
    intro h
    have hcd : d = c := hTarget hd hc h
    exact he (hdy.symm.trans ((congrArg Prod.fst hcd).trans hcx))
  have hZX : d.2.1 = x := by
    by_contra hne
    have hIncl : ({x, c.2.1, d.2.1} : Finset X) ⊆ V := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    have hCard := (Finset.card_le_card hIncl).trans hSmall
    have hNot₁ : x ∉ ({c.2.1, d.2.1} : Finset X) := by simp [Ne.symm he, Ne.symm hne]
    have hNot₂ : c.2.1 ∉ ({d.2.1} : Finset X) := by simp [Ne.symm hNe]
    rw [Finset.card_insert_of_notMem hNot₁, Finset.card_insert_of_notMem hNot₂, Finset.card_singleton] at hCard
    omega
  exact ⟨c, hc, d, hd, hcx, hdy, hZX⟩

private theorem partialReversalTests_image_endpoints {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    {c : LengthTwoConstraint n} (hc : c ∈ partialReversalTests i j) :
    let f := partialReversalAction i j
    (f c.1.1.1 = c.2.1.1.1 ∧ f c.1.1.2 = c.2.1.1.2) ∨
      (f c.1.1.1 = c.2.1.1.2 ∧ f c.1.1.2 = c.2.1.1.1) := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hc
  intro f
  have hi₁ : ((orderedSupport_edges i) p).val.1 = i p.1.1 := rfl
  have hi₂ : ((orderedSupport_edges i) p).val.2 = i p.1.2 := rfl
  simp only [hi₁, hi₂]
  by_cases h : j p.1.1 < j p.1.2
  · left
    simp [f, canonicalEdge, h]
  · right
    simp [f, canonicalEdge, h]

theorem partialReversalShortVertices_of_image {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    {u : Fin n} (hu : u ∈ Set.range i) (h : partialReversalAction i j u ∈ partialReversalShortVertices i j) :
    u ∈ partialReversalShortVertices i j := by
  obtain ⟨hImage, hSquare, hCube⟩ := (mem_partialReversalShortVertices i j _).mp h
  have hRet := partialReversalAction_injOn i j hSquare hu hCube
  exact (mem_partialReversalShortVertices i j _).mpr ⟨hu, hImage, hRet⟩

private theorem partialReversalTest_shortPair_iff {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    {c : LengthTwoConstraint n} (hc : c ∈ partialReversalTests i j) :
    (c.1.1.1 ∈ partialReversalShortVertices i j ∧ c.1.1.2 ∈ partialReversalShortVertices i j) ↔
      (c.2.1.1.1 ∈ partialReversalShortVertices i j ∧ c.2.1.1.2 ∈ partialReversalShortVertices i j) := by
  have hDom : c.1.1.1 ∈ Set.range i ∧ c.1.1.2 ∈ Set.range i := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩⟩
  rcases partialReversalTests_image_endpoints i j hc with h | h
  · rw [← h.1, ← h.2]
    exact ⟨fun hS => ⟨partialReversalShortVertices_mapsTo i j hS.1, partialReversalShortVertices_mapsTo i j hS.2⟩,
      fun hS => ⟨partialReversalShortVertices_of_image i j hDom.1 hS.1,
        partialReversalShortVertices_of_image i j hDom.2 hS.2⟩⟩
  · rw [← h.1, ← h.2]
    exact ⟨fun hS => ⟨partialReversalShortVertices_mapsTo i j hS.2, partialReversalShortVertices_mapsTo i j hS.1⟩,
      fun hS => ⟨partialReversalShortVertices_of_image i j hDom.1 hS.2,
        partialReversalShortVertices_of_image i j hDom.2 hS.1⟩⟩

/-- A pair component lies either wholly inside or wholly outside the pair
variables supported on short vertex cycles. -/
theorem partialReversal_component_shortPair_iff {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    {x y : LengthTwoEdge n} (h : Quotient.mk (parityComponents (partialReversalTests i j)) x =
      Quotient.mk (parityComponents (partialReversalTests i j)) y) :
    (x.1.1 ∈ partialReversalShortVertices i j ∧ x.1.2 ∈ partialReversalShortVertices i j) ↔
      (y.1.1 ∈ partialReversalShortVertices i j ∧ y.1.2 ∈ partialReversalShortVertices i j) := by
  have hPath := Quotient.exact h
  clear h
  change Relation.EqvGen (fun x y => ∃ s : Bool, (x, y, s) ∈ partialReversalTests i j) x y at hPath
  induction hPath with
  | rel x y h => obtain ⟨s, hs⟩ := h; exact partialReversalTest_shortPair_iff i j hs
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Saved constraints from small pair components are already explained by
one- and two-cycles of the underlying partial bijection. -/
theorem partialReversal_smallComponent_shortEndpoints {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    (ω : TournamentBits n) (hω : satisfiesParity (partialReversalTests i j) ω)
    {q : Quotient (parityComponents (partialReversalTests i j))}
    (hSat : q ∈ paritySaturatedComponents (partialReversalTests i j))
    {x : LengthTwoEdge n} (hx : Quotient.mk (parityComponents (partialReversalTests i j)) x = q)
    (hSmall : (parityComponentVertices (partialReversalTests i j) q).card ≤ 2) :
    x.1.1 ∈ partialReversalShortVertices i j ∧ x.1.2 ∈ partialReversalShortVertices i j := by
  let tests := partialReversalTests i j
  let key := Quotient.mk (parityComponents tests)
  let f := partialReversalAction i j
  obtain ⟨c, hc, d, hd, hcx, hdy, hdx⟩ := twoSteps_return_of_small_saturated_component tests
    (partialReversalTests_image_injOn i j) hSat hx hSmall
  have hy : key c.2.1 = q :=
    (Quotient.sound (Relation.EqvGen.rel c.1 c.2.1 ⟨c.2.2, hc⟩)).symm.trans (hcx.symm ▸ hx)
  obtain ⟨hu, hv⟩ := partialReversal_saturated_mem_overlap i j hSat hx
  obtain ⟨hyu, hyv⟩ := partialReversal_saturated_mem_overlap i j hSat hy
  have hcImg := partialReversalTests_image_endpoints i j hc
  have hdImg := partialReversalTests_image_endpoints i j hd
  rw [hcx] at hcImg
  rw [hdy, hdx] at hdImg
  refine partialReversalShortVertices_of_pair_return i j ω hω x.2.ne hu.1 hv.1 ?_ ?_ ?_
  · exact hcImg.elim (fun h => h.1.symm ▸ hyu.1) (fun h => h.1.symm ▸ hyv.1)
  · exact hcImg.elim (fun h => h.2.symm ▸ hyv.1) (fun h => h.2.symm ▸ hyu.1)
  · rcases hcImg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hdImg with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨(congrArg f h1).trans h3, (congrArg f h2).trans h4⟩
    · exact Or.inr ⟨(congrArg f h1).trans h3, (congrArg f h2).trans h4⟩
    · exact Or.inr ⟨(congrArg f h1).trans h4, (congrArg f h2).trans h3⟩
    · exact Or.inl ⟨(congrArg f h1).trans h4, (congrArg f h2).trans h3⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
