import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.ParityConstraintCount

/-! Bounding the redundant equations of a partial injective parity system. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Components in which every vertex is the source of an equation. A component
that lacks a source has at least one distinct missing source to pay for its free bit. -/
def paritySaturatedComponents {X : Type*} [Fintype X] (tests : Finset (X × X × Bool)) :
    Finset (Quotient (parityComponents tests)) :=
  Finset.univ \ ((Finset.univ \ tests.image Prod.fst).image (Quotient.mk (parityComponents tests)))

/-- The finite set of bit variables in one parity component. -/
def parityComponentVertices {X : Type*} [Fintype X] (tests : Finset (X × X × Bool))
    (q : Quotient (parityComponents tests)) : Finset X :=
  Finset.univ.filter (fun x => Quotient.mk (parityComponents tests) x = q)

theorem parityComponentVertices_nonempty {X : Type*} [Fintype X] (tests : Finset (X × X × Bool))
    (q : Quotient (parityComponents tests)) : (parityComponentVertices tests q).Nonempty := by
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Disjointness of components turns individual lower bounds on their sizes
into a bound on the number of saturated components in the specified support. -/
theorem paritySaturatedComponents_weight_le {X : Type*} [Fintype X]
    (tests : Finset (X × X × Bool)) (support : Finset X)
    (weight : Quotient (parityComponents tests) → ℕ)
    (hSub : ∀ q ∈ paritySaturatedComponents tests, parityComponentVertices tests q ⊆ support)
    (hWeight : ∀ q ∈ paritySaturatedComponents tests, weight q ≤ (parityComponentVertices tests q).card) :
    (∑ q ∈ paritySaturatedComponents tests, weight q) ≤ support.card := by
  let key := Quotient.mk (parityComponents tests)
  calc
    _ ≤ ∑ q ∈ paritySaturatedComponents tests, (parityComponentVertices tests q).card :=
      Finset.sum_le_sum hWeight
    _ = ∑ q ∈ paritySaturatedComponents tests, (support.filter fun x => key x = q).card := by
      apply Finset.sum_congr rfl
      intro q hq
      congr 1
      ext x
      constructor
      · intro hx
        exact Finset.mem_filter.mpr ⟨hSub q hq hx, (Finset.mem_filter.mp hx).2⟩
      · intro hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    _ = (support.filter fun x => key x ∈ paritySaturatedComponents tests).card :=
      Finset.sum_card_fiberwise_eq_card_filter support (paritySaturatedComponents tests) key
    _ ≤ support.card := Finset.card_filter_le _ _

/-- The components with two or more variables each account for two distinct
variables. A singleton accounts for one. -/
theorem paritySaturatedComponents_twice_card_le {X : Type*} [Fintype X]
    (tests : Finset (X × X × Bool)) (support : Finset X)
    (hSub : ∀ q ∈ paritySaturatedComponents tests, parityComponentVertices tests q ⊆ support) :
    2 * (paritySaturatedComponents tests).card ≤ support.card +
      ((paritySaturatedComponents tests).filter (fun q => (parityComponentVertices tests q).card = 1)).card := by
  let S := paritySaturatedComponents tests
  let Q₁ := S.filter (fun q => (parityComponentVertices tests q).card = 1)
  let Q₂ := S \ Q₁
  have hSubset : Q₁ ⊆ S := Finset.filter_subset _ _
  have hCombined : Q₂.card + Q₁.card = S.card :=
    Finset.card_sdiff_add_card_eq_card hSubset
  have hBound := paritySaturatedComponents_weight_le tests support
    (fun q => if q ∈ Q₁ then 1 else 2) hSub (by
      intro q hq
      by_cases h : q ∈ Q₁
      · simpa [h] using (Finset.mem_filter.mp h).2.ge
      · have hPos := (parityComponentVertices_nonempty tests q).card_pos
        have hNe : (parityComponentVertices tests q).card ≠ 1 := fun he =>
          h (Finset.mem_filter.mpr ⟨hq, he⟩)
        rw [ite_eq_right h]
        omega)
  have hWeight : (∑ q ∈ S, if q ∈ Q₁ then 1 else 2) = 2 * Q₂.card + Q₁.card := by
    rw [← Finset.sum_sdiff hSubset]
    congr 1
    · change (∑ q ∈ Q₂, if q ∈ Q₁ then 1 else 2) = 2 * Q₂.card
      rw [show (∑ q ∈ Q₂, if q ∈ Q₁ then 1 else 2) = ∑ _q ∈ Q₂, 2 from
        Finset.sum_congr rfl fun q hq => ite_eq_right (Finset.mem_sdiff.mp hq).2]
      simp [Nat.mul_comm]
    · rw [show (∑ q ∈ Q₁, if q ∈ Q₁ then 1 else 2) = ∑ _q ∈ Q₁, 1 from
        Finset.sum_congr rfl fun q hq => ite_eq_left hq]
      simp
  change (∑ q ∈ S, if q ∈ Q₁ then 1 else 2) ≤ support.card at hBound
  rw [hWeight] at hBound
  change 2 * S.card ≤ support.card + Q₁.card
  omega

theorem mem_paritySaturatedComponents {X : Type*} [Fintype X] (tests : Finset (X × X × Bool))
    (q : Quotient (parityComponents tests)) :
    q ∈ paritySaturatedComponents tests ↔
      ∀ x : X, Quotient.mk (parityComponents tests) x = q → x ∈ tests.image Prod.fst := by
  rw [paritySaturatedComponents, Finset.mem_sdiff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h x hx
    by_contra hn
    exact h (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩, hx⟩)
  · intro h hx
    obtain ⟨x, hn, he⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_sdiff.mp hn).2 (h x he)

/-- Every vertex of a saturated component is also the target of an equation
when the two assignments of endpoints are injective. -/
theorem paritySaturatedComponents_mem_targets {X : Type*} [Fintype X]
    (tests : Finset (X × X × Bool))
    (hSource : Set.InjOn Prod.fst (↑tests : Set (X × X × Bool)))
    (hTarget : Set.InjOn (fun c => c.2.1) (↑tests : Set (X × X × Bool)))
    {q : Quotient (parityComponents tests)} (hSat : q ∈ paritySaturatedComponents tests)
    {x : X} (hx : Quotient.mk (parityComponents tests) x = q) :
    x ∈ tests.image (fun c => c.2.1) := by
  let key := Quotient.mk (parityComponents tests)
  let vertices := Finset.univ.filter (fun y : X => key y = q)
  let equations := tests.filter (fun c => key c.1 = q)
  have hSources : equations.image Prod.fst = vertices := by
    ext y
    simp only [vertices, equations, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, ⟨_, hc⟩, rfl⟩
      exact hc
    · intro hy
      obtain ⟨c, hc, he⟩ := Finset.mem_image.mp ((mem_paritySaturatedComponents tests q).mp hSat y hy)
      exact ⟨c, ⟨hc, he ▸ hy⟩, he⟩
  have hTargetsSub : equations.image (fun c => c.2.1) ⊆ vertices := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hcTest, hcComponent⟩ := Finset.mem_filter.mp hc
    have he : key c.1 = key c.2.1 := Quotient.sound (Relation.EqvGen.rel _ _ ⟨c.2.2, hcTest⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm.trans hcComponent⟩
  have hEquations : (↑equations : Set (X × X × Bool)) ⊆ ↑tests := by
    intro c hc
    exact (Finset.mem_filter.mp hc).1
  have hTargets : equations.image (fun c => c.2.1) = vertices := by
    apply Finset.eq_of_subset_of_card_le hTargetsSub
    rw [← hSources, Finset.card_image_of_injOn (hSource.mono hEquations),
      Finset.card_image_of_injOn (hTarget.mono hEquations)]
  have hm : x ∈ equations.image (fun c => c.2.1) :=
    hTargets ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hm
  exact Finset.mem_image.mpr ⟨c, hEquations hc, he⟩

/-- An injective source assignment gives one independent constraint per equation,
apart from at most one saved constraint per saturated component. -/
theorem parityComponents_rank_ge {X : Type*} [Fintype X] (tests : Finset (X × X × Bool))
    (hSource : Set.InjOn Prod.fst (↑tests : Set (X × X × Bool))) :
    Fintype.card (Quotient (parityComponents tests)) + tests.card ≤
      Fintype.card X + (paritySaturatedComponents tests).card := by
  let sources := tests.image Prod.fst
  let missing := (Finset.univ : Finset X) \ sources
  let missingComps := missing.image (Quotient.mk (parityComponents tests))
  have hSourceCard : sources.card = tests.card := Finset.card_image_of_injOn hSource
  have hMissing : missing.card + sources.card = Fintype.card X := by
    change (Finset.univ \ sources).card + sources.card = _
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hComp : (paritySaturatedComponents tests).card + missingComps.card =
      Fintype.card (Quotient (parityComponents tests)) := by
    change (Finset.univ \ missingComps).card + missingComps.card = _
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hLe : missingComps.card ≤ missing.card := Finset.card_image_le
  omega

/-- The probability bound applies also to inconsistent systems, which have
probability zero. -/
theorem boolProb_satisfiesParity_le_of_saturated {X : Type*} [Fintype X]
    (tests : Finset (X × X × Bool))
    (hSource : Set.InjOn Prod.fst (↑tests : Set (X × X × Bool))) :
    boolProb X (satisfiesParity tests) ≤
      (2 : ℝ) ^ (paritySaturatedComponents tests).card / (2 : ℝ) ^ tests.card := by
  by_cases h : ∃ ω, satisfiesParity tests ω
  · obtain ⟨ω, hω⟩ := h
    rw [boolProb_satisfiesParity tests ω hω]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [← pow_add, ← pow_add]
    have hRank := parityComponents_rank_ge tests hSource
    rw [Nat.add_comm (Fintype.card X)] at hRank
    exact pow_le_pow_right₀ (by norm_num) hRank
  · have hZero : boolProb X (satisfiesParity tests) = 0 := by
      unfold boolProb boolExpect
      simp [not_exists.mp h]
    rw [hZero]
    positivity

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
