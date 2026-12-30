import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCoverStars

/-! Canonical permutation restrictions determine residual degrees. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The assignments of a permutation tuple on a closed demand star. -/
def demandStarAssignments {n k : ℕ} (H : DiGraph (Fin n)) (v : Fin n)
    (π : Fin k → Equiv.Perm (Fin n)) : Finset (Fin k × Fin n × Fin n) :=
  (Finset.univ ×ˢ demandClosedStar H v).image fun a => (a.1, a.2, π a.1 a.2)

/-- Membership in the canonical atom means agreeing on every star coordinate. -/
theorem permCanonicalEvent_demandStarAssignments {n k : ℕ} (H : DiGraph (Fin n)) (v : Fin n)
    (π σ : Fin k → Equiv.Perm (Fin n)) :
    permCanonicalEvent (demandStarAssignments H v π) σ ↔
      ∀ i u, u ∈ demandClosedStar H v → σ i u = π i u := by
  constructor
  · intro hs i u hu
    exact hs (i, u, π i u) (Finset.mem_image.mpr ⟨(i, u),
      Finset.mem_product.mpr ⟨Finset.mem_univ i, hu⟩, rfl⟩)
  · intro h t ht
    obtain ⟨⟨i, u⟩, ha, rfl⟩ := Finset.mem_image.mp ht
    exact h i u (Finset.mem_product.mp ha).2

/-- The residual degree of a vertex depends on those assignments. -/
theorem residualDemand_degree_eq_of_starAgreement {V : Type*} [Fintype V] {k : ℕ}
    (T H : DiGraph V) (v : V) (π σ : Fin k → Equiv.Perm V)
    (h : ∀ i u, u ∈ demandClosedStar H v → σ i u = π i u) :
    demandIncidentDegree (residualDemand T H σ) v =
      demandIncidentDegree (residualDemand T H π) v := by
  have hv : v ∈ demandClosedStar H v := (mem_demandClosedStar_iff H v v).mpr (Or.inl rfl)
  have hEq (a b : V) (hab : H.edge a b → a ∈ demandClosedStar H v ∧ b ∈ demandClosedStar H v) :
      (residualDemand T H σ).edge a b ↔ (residualDemand T H π).edge a b := by
    by_cases hH : H.edge a b
    · have hs := hab hH
      have hImage (i : Fin k) : T.edge (σ i a) (σ i b) ↔ T.edge (π i a) (π i b) := by
        rw [h i a hs.1, h i b hs.2]
      simp only [residualDemand, hImage]
    · simp [residualDemand, hH]
  have hOut : Finset.univ.filter ((residualDemand T H σ).edge v) =
      Finset.univ.filter ((residualDemand T H π).edge v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hEq v u (fun hu => ⟨hv, (mem_demandClosedStar_iff H v u).mpr (Or.inr (Or.inl hu))⟩)
  have hIn : Finset.univ.filter (fun u => (residualDemand T H σ).edge u v) =
      Finset.univ.filter (fun u => (residualDemand T H π).edge u v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hEq u v (fun hu => ⟨(mem_demandClosedStar_iff H v u).mpr (Or.inr (Or.inr hu)), hv⟩)
  unfold demandIncidentDegree
  rw [hOut, hIn]


/-- All canonical atoms that make the residual degree at a center at least `t`. -/
def highDegreeStarAtoms {n k : ℕ} (T H : DiGraph (Fin n)) (v : Fin n) (t : ℕ) :
    Finset (Finset (Fin k × Fin n × Fin n)) :=
  (Finset.univ.filter (fun π : Fin k → Equiv.Perm (Fin n) =>
    t ≤ demandIncidentDegree (residualDemand T H π) v)).image (demandStarAssignments H v)

/-- The high residual-degree event is exactly the union of its canonical atoms. -/
theorem highDegree_iff_exists_starAtom {n k : ℕ} (T H : DiGraph (Fin n)) (v : Fin n) (t : ℕ)
    (σ : Fin k → Equiv.Perm (Fin n)) :
    t ≤ demandIncidentDegree (residualDemand T H σ) v ↔
      ∃ A ∈ highDegreeStarAtoms (k := k) T H v t, permCanonicalEvent A σ := by
  constructor
  · intro h
    refine ⟨demandStarAssignments H v σ, Finset.mem_image.mpr ⟨σ, ?_, rfl⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · exact (permCanonicalEvent_demandStarAssignments H v σ σ).mpr fun _ _ _ => rfl
  · rintro ⟨A, hA, hσ⟩
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hA
    have hEq := residualDemand_degree_eq_of_starAgreement T H v π σ
      ((permCanonicalEvent_demandStarAssignments H v π σ).mp hσ)
    rw [hEq]
    exact (Finset.mem_filter.mp hπ).2

/-- A permutation tuple triggers at most one atom associated with any fixed center. -/
theorem highDegreeStarAtoms_unique {n k : ℕ} (T H : DiGraph (Fin n)) (v : Fin n) (t : ℕ)
    (σ : Fin k → Equiv.Perm (Fin n)) {A B : Finset (Fin k × Fin n × Fin n)}
    (hA : A ∈ highDegreeStarAtoms T H v t) (hB : B ∈ highDegreeStarAtoms T H v t)
    (hσA : permCanonicalEvent A σ) (hσB : permCanonicalEvent B σ) : A = B := by
  obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hB
  have hπ := (permCanonicalEvent_demandStarAssignments H v π σ).mp hσA
  have hρ := (permCanonicalEvent_demandStarAssignments H v ρ σ).mp hσB
  unfold demandStarAssignments
  apply Finset.image_congr
  rintro ⟨i, u⟩ hiu
  have hu := (Finset.mem_product.mp hiu).2
  change (i, u, π i u) = (i, u, ρ i u)
  rw [← hπ i u hu, ← hρ i u hu]


/-- The probabilities of the disjoint atoms add up to the bad-star probability.
The same identity holds inside any additional event. -/
theorem highDegreeStarAtoms_sum_prob {n k : ℕ} (T H : DiGraph (Fin n)) (v : Fin n) (t : ℕ)
    (E : (Fin k → Equiv.Perm (Fin n)) → Prop) :
    (∑ A ∈ highDegreeStarAtoms (k := k) T H v t,
      permProb n k (fun π => permCanonicalEvent A π ∧ E π)) =
      permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v ∧ E π) := by
  let family := highDegreeStarAtoms (k := k) T H v t
  let samples (A : Finset (Fin k × Fin n × Fin n)) :=
    @Finset.filter _ (fun π => permCanonicalEvent A π ∧ E π)
      (fun π => Classical.propDecidable (permCanonicalEvent A π ∧ E π)) Finset.univ
  let bad (π : Fin k → Equiv.Perm (Fin n)) := t ≤ demandIncidentDegree (residualDemand T H π) v ∧ E π
  let badSamples := @Finset.filter _ bad (fun π => Classical.propDecidable (bad π)) Finset.univ
  have hSample (A : Finset (Fin k × Fin n × Fin n)) (π : Fin k → Equiv.Perm (Fin n)) :
      π ∈ samples A ↔ permCanonicalEvent A π ∧ E π := by
    exact (@Finset.mem_filter _ (fun π => permCanonicalEvent A π ∧ E π)
      (fun π => Classical.propDecidable (permCanonicalEvent A π ∧ E π)) Finset.univ π).trans (by simp)
  have hBad (π : Fin k → Equiv.Perm (Fin n)) : π ∈ badSamples ↔ bad π := by
    exact (@Finset.mem_filter _ bad (fun π => Classical.propDecidable (bad π)) Finset.univ π).trans (by simp)
  have hSet : family.biUnion samples = badSamples := by
    ext π
    constructor
    · intro h
      obtain ⟨A, hA, hπ⟩ := Finset.mem_biUnion.mp h
      have hEvent := (hSample A π).mp hπ
      exact (hBad π).mpr ⟨(highDegree_iff_exists_starAtom T H v t π).mpr ⟨A, hA, hEvent.1⟩, hEvent.2⟩
    · intro h
      have hEvent := (hBad π).mp h
      obtain ⟨A, hA, hπ⟩ := (highDegree_iff_exists_starAtom T H v t π).mp hEvent.1
      exact Finset.mem_biUnion.mpr ⟨A, hA, (hSample A π).mpr ⟨hπ, hEvent.2⟩⟩
  have hDisj : (family : Set _).PairwiseDisjoint samples := by
    intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro π hπA hπB
    exact hne (highDegreeStarAtoms_unique T H v t π hA hB
      ((hSample A π).mp hπA).1 ((hSample B π).mp hπB).1)
  have hCount : (∑ A ∈ family, (samples A).card) = badSamples.card := by
    rw [← Finset.card_biUnion hDisj, hSet]
  unfold permProb
  rw [← Finset.sum_div, ← Nat.cast_sum]
  apply congrArg (fun r : ℝ => r / (Fintype.card (Fin k → Equiv.Perm (Fin n)) : ℝ))
  exact_mod_cast hCount

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
