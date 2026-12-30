import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCoverStages

/-! Closed demand-star counts for the permutation local lemma. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The center and all vertices incident to the center's demand arcs. -/
def demandClosedStar {V : Type*} [Fintype V] (H : DiGraph V) (v : V) : Finset V :=
  insert v (Finset.univ.filter (fun u => H.edge v u ∨ H.edge u v))

theorem mem_demandClosedStar_iff {V : Type*} [Fintype V] (H : DiGraph V) (v u : V) :
    u ∈ demandClosedStar H v ↔ u = v ∨ H.edge v u ∨ H.edge u v := by
  simp [demandClosedStar]

theorem demandClosedStar_mem_comm {V : Type*} [Fintype V] (H : DiGraph V) (v u : V) :
    u ∈ demandClosedStar H v ↔ v ∈ demandClosedStar H u := by
  simp only [mem_demandClosedStar_iff]
  simp [eq_comm, or_comm]

/-- A star has at most one more vertex than the incident degree. -/
theorem demandClosedStar_card_le {V : Type*} [Fintype V] (H : DiGraph V) (v : V) :
    (demandClosedStar H v).card ≤ demandIncidentDegree H v + 1 := by
  have hUnion : Finset.univ.filter (fun u => H.edge v u ∨ H.edge u v) =
      Finset.univ.filter (H.edge v) ∪ Finset.univ.filter (fun u => H.edge u v) := by
    ext u
    simp
  unfold demandClosedStar demandIncidentDegree
  rw [hUnion]
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)

/-- At most `(d+1)²` other star centers have intersecting exposures with one star. -/
theorem demandClosedStar_intersecting_centers {V : Type*} [Fintype V]
    (H : DiGraph V) {d : ℕ} (hDeg : ∀ v, demandIncidentDegree H v ≤ d) (v : V) :
    (Finset.univ.filter (fun u => ((demandClosedStar H v) ∩ (demandClosedStar H u)).Nonempty)).card ≤
      (d + 1) ^ 2 := by
  let S := demandClosedStar H v
  let U := Finset.univ.filter (fun u => (S ∩ demandClosedStar H u).Nonempty)
  have hCov : U ⊆ S.biUnion (demandClosedStar H) := by
    intro u hu
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_biUnion.mpr ⟨x, hx₁, (demandClosedStar_mem_comm H u x).mp hx₂⟩
  have hCard (x : V) : (demandClosedStar H x).card ≤ d + 1 :=
    (demandClosedStar_card_le H x).trans (Nat.add_le_add_right (hDeg x) _)
  change U.card ≤ _
  calc
    _ ≤ (S.biUnion (demandClosedStar H)).card := Finset.card_le_card hCov
    _ ≤ ∑ x ∈ S, (demandClosedStar H x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, (d + 1) := Finset.sum_le_sum (fun x _ => hCard x)
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul, pow_two]
      exact Nat.mul_le_mul_right _ (hCard v)

/-- For the range-intersection count, there are at most `|V|(d+1)` choices of a
center and one exposed vertex in its closed star. -/
theorem demandClosedStar_center_vertex_pairs {V : Type*} [Fintype V]
    (H : DiGraph V) {d : ℕ} (hDeg : ∀ v, demandIncidentDegree H v ≤ d) :
    (Finset.univ.filter (fun p : V × V => p.2 ∈ demandClosedStar H p.1)).card ≤ Fintype.card V * (d + 1) := by
  let A := Finset.univ.filter (fun p : V × V => p.2 ∈ demandClosedStar H p.1)
  let fiber (v : V) := (demandClosedStar H v).image (Prod.mk v)
  have hA : A ⊆ Finset.univ.biUnion fiber := by
    rintro ⟨v, w⟩ hp
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_image.mpr ⟨w, (Finset.mem_filter.mp hp).2, rfl⟩⟩
  change A.card ≤ _
  calc
    _ ≤ (Finset.univ.biUnion fiber).card := Finset.card_le_card hA
    _ ≤ ∑ v, (fiber v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v : V, (d + 1) := by
      apply Finset.sum_le_sum
      intro v _
      exact Finset.card_image_le.trans ((demandClosedStar_card_le H v).trans (Nat.add_le_add_right (hDeg v) _))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
