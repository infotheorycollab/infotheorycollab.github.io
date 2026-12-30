import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.ParityComponentRank

/-! Rank counting for the union of two parity matchings. -/

noncomputable section

open scoped BigOperators Classical ENNReal

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Nonloop constraints in a matching never use the same bit in distinct
constraints. Two such matchings may share edges. -/
def IsParityMatching {X : Type*} (tests : Finset (X × X × Bool)) : Prop :=
  (∀ c ∈ tests, c.1 ≠ c.2.1) ∧
    ∀ c ∈ tests, ∀ d ∈ tests, ∀ x : X,
      (x = c.1 ∨ x = c.2.1) → (x = d.1 ∨ x = d.2.1) → c = d

/-- Each equation of a parity matching uses two distinct variables. -/
theorem parityMatching_twice_card_le {X : Type*} (tests : Finset (X × X × Bool))
    (hMatching : IsParityMatching tests) (support : Finset X)
    (hSupport : ∀ c ∈ tests, c.1 ∈ support ∧ c.2.1 ∈ support) :
    2 * tests.card ≤ support.card := by
  let ends : tests × Bool → support := fun x =>
    if x.2 then ⟨x.1.val.2.1, (hSupport _ x.1.property).2⟩ else ⟨x.1.val.1, (hSupport _ x.1.property).1⟩
  have hEnds (c : tests) (b : Bool) :
      (ends (c, b)).val = c.val.1 ∨ (ends (c, b)).val = c.val.2.1 := by cases b <;> simp [ends]
  have hInjective : Function.Injective ends := by
    rintro ⟨c, b⟩ ⟨d, a⟩ he
    have h : (ends (c, b)).val = (ends (d, a)).val := congrArg Subtype.val he
    have hd' : (ends (c, b)).val = d.val.1 ∨ (ends (c, b)).val = d.val.2.1 := by
      rw [h]
      exact hEnds d a
    have hEq : c = d := Subtype.ext <| hMatching.2 _ c.property _ d.property _ (hEnds c b) hd'
    subst d
    have hn := hMatching.1 _ c.property
    cases b <;> cases a
    · rfl
    · exact (hn (by simpa [ends] using h)).elim
    · exact (hn (by simpa [ends] using h.symm)).elim
    · rfl
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Nat.mul_comm] using
    Fintype.card_le_of_injective ends hInjective

/-- Equality in the endpoint count leaves no unused variable. -/
theorem parityMatching_covers_of_twice_card_eq {X : Type*} (tests : Finset (X × X × Bool))
    (hMatching : IsParityMatching tests) (support : Finset X)
    (hSupport : ∀ c ∈ tests, c.1 ∈ support ∧ c.2.1 ∈ support)
    (hFull : 2 * tests.card = support.card) {x : X} (hx : x ∈ support) :
    ∃ c ∈ tests, x = c.1 ∨ x = c.2.1 := by
  by_contra hn
  have hBound := parityMatching_twice_card_le tests hMatching (support.erase x) (by
    intro c hc
    refine ⟨Finset.mem_erase.mpr ⟨?_, (hSupport c hc).1⟩,
      Finset.mem_erase.mpr ⟨?_, (hSupport c hc).2⟩⟩
    · exact fun h => hn ⟨c, hc, Or.inl h.symm⟩
    · exact fun h => hn ⟨c, hc, Or.inr h.symm⟩)
  exact (not_le_of_gt (Finset.card_erase_lt_of_mem hx)) (hFull ▸ hBound)

private def parityMatchingEquations {X : Type*} (tests side : Finset (X × X × Bool))
    (q : Quotient (parityComponents tests)) : Finset (X × X × Bool) :=
  side.filter (fun c => Quotient.mk (parityComponents tests) c.1 = q)

/-- A component can save an equation only when both matchings saturate it. -/
def parityDoublySaturatedComponents {X : Type*} [Fintype X] (left right : Finset (X × X × Bool)) :
    Finset (Quotient (parityComponents (left ∪ right))) :=
  let tests := left ∪ right
  Finset.univ.filter fun q =>
    2 * (parityMatchingEquations tests left q).card = (parityComponentVertices tests q).card ∧
    2 * (parityMatchingEquations tests right q).card = (parityComponentVertices tests q).card

private theorem parityMatching_component_data {X : Type*} [Fintype X]
    (tests side : Finset (X × X × Bool)) (hSub : side ⊆ tests)
    (hMatch : IsParityMatching side) (q : Quotient (parityComponents tests)) :
    IsParityMatching (parityMatchingEquations tests side q) ∧
      ∀ c ∈ parityMatchingEquations tests side q,
        c.1 ∈ parityComponentVertices tests q ∧ c.2.1 ∈ parityComponentVertices tests q := by
  have sideMem : parityMatchingEquations tests side q ⊆ side := Finset.filter_subset _ _
  constructor
  · refine ⟨fun c hc => hMatch.1 c (sideMem hc), ?_⟩
    intro c hc d hd x hcx hdx
    exact hMatch.2 c (sideMem hc) d (sideMem hd) x hcx hdx
  · intro c hc
    have hSource : Quotient.mk (parityComponents tests) c.1 = q := (Finset.mem_filter.mp hc).2
    have hPath : Quotient.mk (parityComponents tests) c.1 = Quotient.mk (parityComponents tests) c.2.1 :=
      Quotient.sound (Relation.EqvGen.rel _ _ ⟨c.2.2, hSub (sideMem hc)⟩)
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSource⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPath.symm.trans hSource⟩⟩

private theorem parityMatching_component_twice_card_le {X : Type*} [Fintype X]
    (tests side : Finset (X × X × Bool)) (hSub : side ⊆ tests)
    (hMatch : IsParityMatching side) (q : Quotient (parityComponents tests)) :
    2 * (parityMatchingEquations tests side q).card ≤ (parityComponentVertices tests q).card := by
  have h := parityMatching_component_data tests side hSub hMatch q
  exact parityMatching_twice_card_le _ h.1 _ h.2

/-- Every variable in a component that saves an equation lies in both matching supports. -/
theorem parityMatching_saturated_cover {X : Type*} [Fintype X] (left right : Finset (X × X × Bool))
    (hLeft : IsParityMatching left) (hRight : IsParityMatching right)
    {q : Quotient (parityComponents (left ∪ right))} (hq : q ∈ parityDoublySaturatedComponents left right)
    {x : X} (hx : x ∈ parityComponentVertices (left ∪ right) q) :
    (∃ c ∈ left, x = c.1 ∨ x = c.2.1) ∧ (∃ c ∈ right, x = c.1 ∨ x = c.2.1) := by
  have hFull := (Finset.mem_filter.mp hq).2
  have hl := parityMatching_component_data (left ∪ right) left Finset.subset_union_left hLeft q
  have hr := parityMatching_component_data (left ∪ right) right Finset.subset_union_right hRight q
  obtain ⟨c, hc, hcx⟩ := parityMatching_covers_of_twice_card_eq _ hl.1 _ hl.2 hFull.1 hx
  obtain ⟨d, hd, hdx⟩ := parityMatching_covers_of_twice_card_eq _ hr.1 _ hr.2 hFull.2 hx
  exact ⟨⟨c, (Finset.mem_filter.mp hc).1, hcx⟩, ⟨d, (Finset.mem_filter.mp hd).1, hdx⟩⟩

/-- Each component contributes one free bit, and the two matchings charge
their edges with multiplicity, even if both contain the same equation. -/
theorem parityMatching_rank_ge {X : Type*} [Fintype X] (left right : Finset (X × X × Bool))
    (hLeft : IsParityMatching left) (hRight : IsParityMatching right) :
    Fintype.card (Quotient (parityComponents (left ∪ right))) + left.card + right.card ≤
      Fintype.card X + (parityDoublySaturatedComponents left right).card := by
  let T := left ∪ right
  let Q := Quotient (parityComponents T)
  let V := parityComponentVertices T
  let L := parityMatchingEquations T left
  let R := parityMatchingEquations T right
  let S := parityDoublySaturatedComponents left right
  have hLocal (q : Q) : 1 + (L q).card + (R q).card ≤ (V q).card + if q ∈ S then 1 else 0 := by
    have hL := parityMatching_component_twice_card_le T left Finset.subset_union_left hLeft q
    have hR := parityMatching_component_twice_card_le T right Finset.subset_union_right hRight q
    have hSat : q ∈ S ↔ 2 * (L q).card = (V q).card ∧ 2 * (R q).card = (V q).card := by
      simp [S, parityDoublySaturatedComponents, L, R, V, T]
    change 2 * (L q).card ≤ (V q).card at hL
    change 2 * (R q).card ≤ (V q).card at hR
    by_cases hq : q ∈ S
    · rw [ite_eq_left hq]
      omega
    · rw [ite_eq_right hq]
      have hNo : ¬ (2 * (L q).card = (V q).card ∧ 2 * (R q).card = (V q).card) := fun h => hq (hSat.mpr h)
      by_cases hL' : 2 * (L q).card = (V q).card
      · have hR' : 2 * (R q).card ≠ (V q).card := fun hR' => hNo ⟨hL', hR'⟩
        omega
      · omega
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset Q)) fun q _ => hLocal q
  have hL : (∑ q : Q, (L q).card) = left.card :=
    (Finset.card_eq_sum_card_fiberwise (f := fun c : X × X × Bool => Quotient.mk (parityComponents T) c.1)
      (s := left) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have hR : (∑ q : Q, (R q).card) = right.card :=
    (Finset.card_eq_sum_card_fiberwise (f := fun c : X × X × Bool => Quotient.mk (parityComponents T) c.1)
      (s := right) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have hV : (∑ q : Q, (V q).card) = Fintype.card X := by
    rw [← Finset.card_univ (α := X)]
    exact (Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (parityComponents T))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have hS : (∑ q : Q, if q ∈ S then 1 else 0) = S.card := by
    rw [Finset.sum_boole]
    simp
  change Fintype.card Q + left.card + right.card ≤ Fintype.card X + S.card
  simp only [Finset.sum_add_distrib, hL, hR, hV, hS, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ] at hSum
  exact hSum

/-- For two matchings, count every equation from both, with one possible
discount per doubly saturated component. -/
theorem boolProb_satisfiesParity_pair_le {X : Type*} [Fintype X] (left right : Finset (X × X × Bool))
    (hLeft : IsParityMatching left) (hRight : IsParityMatching right) :
    boolProb X (fun ω => satisfiesParity left ω ∧ satisfiesParity right ω) ≤
      (2 : ℝ) ^ (parityDoublySaturatedComponents left right).card /
        (2 : ℝ) ^ (left.card + right.card) := by
  have hEvent : (fun ω => satisfiesParity left ω ∧ satisfiesParity right ω) =
      satisfiesParity (left ∪ right) := by
    funext ω
    apply propext
    simp only [satisfiesParity, Finset.mem_union, or_imp, forall_and]
  rw [hEvent]
  by_cases h : ∃ ω, satisfiesParity (left ∪ right) ω
  · obtain ⟨ω, hω⟩ := h
    rw [boolProb_satisfiesParity _ ω hω]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [← pow_add, ← pow_add]
    have hRank := parityMatching_rank_ge left right hLeft hRight
    rw [Nat.add_comm (Fintype.card X), Nat.add_assoc] at hRank
    exact pow_le_pow_right₀ (by norm_num) hRank
  · have hZero : boolProb X (satisfiesParity (left ∪ right)) = 0 := by
      unfold boolProb boolExpect
      simp [not_exists.mp h]
    rw [hZero]
    positivity

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
