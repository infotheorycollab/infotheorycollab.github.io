import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.ParityMatchingRank

/-! Count saturated components by their disjoint sets of bits. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

theorem parityMatching_saturated_even {X : Type*} [Fintype X]
    (left right : Finset (X × X × Bool))
    {q : Quotient (parityComponents (left ∪ right))}
    (hq : q ∈ parityDoublySaturatedComponents left right) :
    Even (parityComponentVertices (left ∪ right) q).card := by
  obtain ⟨_, h⟩ := Finset.mem_filter.mp hq
  exact even_iff_two_dvd.mpr ⟨_, h.1.symm⟩

/-- A saturated component uses at least two variables, and a saturated
component with more than two uses at least four. -/
theorem parityMatching_saturated_count_le {X : Type*} [Fintype X]
    (left right : Finset (X × X × Bool)) (support : Finset X)
    (hSupport : ∀ q ∈ parityDoublySaturatedComponents left right,
      parityComponentVertices (left ∪ right) q ⊆ support) :
    let S := parityDoublySaturatedComponents left right
    let V := parityComponentVertices (left ∪ right)
    4 * S.card ≤ support.card + 2 * (S.filter fun q => (V q).card = 2).card := by
  let T := left ∪ right
  let Q := Quotient (parityComponents T)
  let S := parityDoublySaturatedComponents left right
  let V := parityComponentVertices T
  let cl := Quotient.mk (parityComponents T)
  let B := S.filter fun q => (V q).card = 2
  have hSize (q : Q) (hq : q ∈ S) : 4 ≤ (V q).card + if (V q).card = 2 then 2 else 0 := by
    obtain ⟨k, hk⟩ := parityMatching_saturated_even left right hq
    change (V q).card = k + k at hk
    have hNonempty : 0 < (V q).card := by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    split <;> omega
  have hFiber (q : Q) (hq : q ∈ S) : V q = support.filter (fun x => cl x = q) := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_filter.mpr ⟨hSupport q hq hx, (Finset.mem_filter.mp hx).2⟩
    · intro hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hTotal : (∑ q ∈ S, (V q).card) ≤ support.card := by
    calc
      _ = ∑ q ∈ S, (support.filter (fun x => cl x = q)).card := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [hFiber q hq]
      _ ≤ ∑ q : Q, (support.filter (fun x => cl x = q)).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = _ := (Finset.card_eq_sum_card_fiberwise (f := cl) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _) (s := support)).symm
  have hBonus : (∑ q ∈ S, if (V q).card = 2 then 2 else 0) = 2 * B.card := by
    classical
    rw [← Finset.sum_filter (p := fun q => (V q).card = 2)]
    simp [B, Nat.mul_comm]
  have hSum := Finset.sum_le_sum (s := S) fun q hq => hSize q hq
  change 4 * S.card ≤ support.card + 2 * B.card
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hBonus] at hSum
  exact (show 4 * S.card ≤ _ by simpa [Nat.mul_comm] using hSum).trans (Nat.add_le_add_right hTotal _)

set_option maxHeartbeats 500000 in
/-- When both matchings orient their edges in increasing order, a
two-variable component of a consistent system uses the same equation
on both sides. -/
theorem parityMatching_twoCycles_le_common {X : Type*} [Fintype X] [Preorder X]
    (left right : Finset (X × X × Bool)) (hLeft : IsParityMatching left) (hRight : IsParityMatching right)
    (hOrderLeft : ∀ c ∈ left, c.1 < c.2.1) (hOrderRight : ∀ c ∈ right, c.1 < c.2.1)
    (ω : X → Bool) (hωLeft : satisfiesParity left ω) (hωRight : satisfiesParity right ω) :
    ((parityDoublySaturatedComponents left right).filter fun q =>
      (parityComponentVertices (left ∪ right) q).card = 2).card ≤ (left ∩ right).card := by
  let T := left ∪ right
  let cl := Quotient.mk (parityComponents T)
  have hEq (c : X × X × Bool) (hc : c ∈ T) : cl c.1 = cl c.2.1 :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨c.2.2, hc⟩)
  refine (Finset.card_le_card (t := (left ∩ right).image fun c => cl c.1) ?_).trans Finset.card_image_le
  intro q hq
  obtain ⟨hSat, hSize⟩ := Finset.mem_filter.mp hq
  let V := parityComponentVertices T q
  obtain ⟨x, hx⟩ : ∃ x, cl x = q := Quotient.mk_surjective q
  have hxV : x ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  obtain ⟨⟨c, hc, hcx⟩, ⟨d, hd, hdx⟩⟩ :=
    parityMatching_saturated_cover left right hLeft hRight hSat hxV
  have hLocal (a : X × X × Bool) (ha : a ∈ T) (hax : x = a.1 ∨ x = a.2.1) :
      cl a.1 = q ∧ cl a.2.1 = q := by
    rcases hax with h | h
    · exact ⟨h ▸ hx, (hEq a ha).symm.trans (h ▸ hx)⟩
    · exact ⟨(hEq a ha).trans (h ▸ hx), h ▸ hx⟩
  have hPair (a : X × X × Bool) (ha : a ∈ T) (hax : x = a.1 ∨ x = a.2.1)
      (hne : a.1 ≠ a.2.1) : ({a.1, a.2.1} : Finset X) = V := by
    have hA := hLocal a ha hax
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA.1⟩
      · obtain rfl := Finset.mem_singleton.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA.2⟩
    · change V.card = 2 at hSize
      rw [hSize, Finset.card_pair hne]
  have hC := hOrderLeft c hc
  have hD := hOrderRight d hd
  have hSame : ({c.1, c.2.1} : Finset X) = {d.1, d.2.1} :=
    (hPair c (Finset.mem_union_left _ hc) hcx hC.ne).trans (hPair d (Finset.mem_union_right _ hd) hdx hD.ne).symm
  have hFirst : c.1 = d.1 := by
    have hMem : c.1 ∈ ({d.1, d.2.1} : Finset X) := hSame ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hMem with h | h
    · exact h
    · have hc2 : c.2.1 ∈ ({d.1, d.2.1} : Finset X) := hSame ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have he := Finset.mem_singleton.mp h
      rcases Finset.mem_insert.mp hc2 with h' | h'
      · exact (lt_asymm hD (he ▸ h' ▸ hC)).elim
      · exact (hC.ne (he.trans (Finset.mem_singleton.mp h').symm)).elim
  have hSecond : c.2.1 = d.2.1 := by
    have hc2 : c.2.1 ∈ ({d.1, d.2.1} : Finset X) := hSame ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hc2).resolve_left (fun h => hC.ne (hFirst.trans h.symm)))
  have hcω := hωLeft c hc
  have hdω := hωRight d hd
  change ω c.2.1 = Bool.xor (ω c.1) c.2.2 at hcω
  change ω d.2.1 = Bool.xor (ω d.1) d.2.2 at hdω
  rw [hFirst, hSecond] at hcω
  have cancelXor (u v w : Bool) : Bool.xor u v = Bool.xor u w → v = w := by
    cases u <;> cases v <;> cases w <;> decide
  have hSign := cancelXor (ω d.1) c.2.2 d.2.2 (hcω.symm.trans hdω)
  have hSameEquation : c = d := Prod.ext hFirst (Prod.ext hSecond hSign)
  exact Finset.mem_image.mpr ⟨c, Finset.mem_inter.mpr ⟨hc, hSameEquation.symm ▸ hd⟩,
    (hLocal c (Finset.mem_union_left _ hc) hcx).1⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
