import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.MatchingDefect

/-! Maximum matching numbers for the collision parity and defect bounds. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private def emptyOrientedMatching (G : SimpleGraph V) : OrientedMatching G where
  senders := ∅
  receivers := ∅
  disjoint := Finset.disjoint_empty_left _
  partner := Equiv.refl _
  adjacent s := (Finset.notMem_empty _ s.property).elim

private theorem emptyOrientedMatching_collisionFree (G : SimpleGraph V) :
    (emptyOrientedMatching G).CollisionFree := by
  intro s
  exact (Finset.notMem_empty _ s.property).elim

/-- Largest number of simultaneous directed transmissions under collision reception. -/
noncomputable def collisionMatchingNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ S : OrientedMatching G, S.CollisionFree ∧ S.senders.card = n}

/-- Largest number of pairwise vertex-disjoint undirected edges. Each edge may
be oriented arbitrarily to give its chosen sender and receiver. -/
noncomputable def ordinaryMatchingNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ S : OrientedMatching G, S.senders.card = n}

private theorem collisionCounts_bdd (G : SimpleGraph V) :
    BddAbove {n | ∃ S : OrientedMatching G, S.CollisionFree ∧ S.senders.card = n} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨S, _, rfl⟩
  have h := S.twice_card_le
  omega

private theorem ordinaryCounts_bdd (G : SimpleGraph V) :
    BddAbove {n | ∃ S : OrientedMatching G, S.senders.card = n} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨S, rfl⟩
  have h := S.twice_card_le
  omega

theorem collisionMatchingNumber_attained (G : SimpleGraph V) :
    ∃ S : OrientedMatching G, S.CollisionFree ∧ S.senders.card = collisionMatchingNumber G := by
  have hne : {n | ∃ S : OrientedMatching G, S.CollisionFree ∧ S.senders.card = n}.Nonempty :=
    ⟨0, emptyOrientedMatching G, emptyOrientedMatching_collisionFree G, rfl⟩
  exact Nat.sSup_mem hne (collisionCounts_bdd G)

theorem ordinaryMatchingNumber_attained (G : SimpleGraph V) :
    ∃ S : OrientedMatching G, S.senders.card = ordinaryMatchingNumber G := by
  have hne : {n | ∃ S : OrientedMatching G, S.senders.card = n}.Nonempty :=
    ⟨0, emptyOrientedMatching G, rfl⟩
  exact Nat.sSup_mem hne (ordinaryCounts_bdd G)

theorem cycle_matching_numbers {k : ℕ} (hk : 1 ≤ k) :
    collisionMatchingNumber (cycleGraph (4*k+2)) ≤ 2*k ∧
      ordinaryMatchingNumber (cycleGraph (4*k+2)) = 2*k+1 := by
  obtain ⟨S, hS, hcard⟩ := collisionMatchingNumber_attained (cycleGraph (4*k+2))
  obtain ⟨T, hT⟩ := ordinaryMatchingNumber_attained (cycleGraph (4*k+2))
  refine ⟨hcard ▸ cycle_collision_free_card_le hk S hS, le_antisymm ?_ ?_⟩
  · have h := T.twice_card_le
    simp only [Fintype.card_fin, hT] at h
    omega
  · exact le_csSup (ordinaryCounts_bdd _) (cycle_perfect_matching k)

theorem c6_collisionMatchingNumber : collisionMatchingNumber (cycleGraph 6) = 2 := by
  have h := (cycle_matching_numbers (k := 1) (by decide)).1
  exact le_antisymm h (le_csSup (collisionCounts_bdd _) ⟨c6Matching, c6Matching_collision_free, c6Matching_card⟩)

theorem collisionMatchingNumber_defect (G : SimpleGraph V) [DecidableRel G.Adj] :
    (collisionMatchingNumber G : ℝ) ≤
      ((Fintype.card V : ℝ) - (isolatedVertices G).card -
        (↑(∑ v, ((adjacentLeaves G v).card - 1)) : ℝ) -
        (shapeComponents G (pathGraph 5)).card) / 2 -
      (shapeComponents G (cycleGraph 6)).card := by
  obtain ⟨S, hS, hcard⟩ := collisionMatchingNumber_attained G
  have h := collision_matching_defect S hS
  rw [hcard] at h
  have hr : (↑((isolatedVertices G).card + (∑ v, ((adjacentLeaves G v).card - 1)) +
      (shapeComponents G (pathGraph 5)).card + 2*(shapeComponents G (cycleGraph 6)).card +
      2*collisionMatchingNumber G) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h
  push_cast at hr ⊢
  linarith

open Lean Elab Command in
run_cmd do
  for n in [``collisionMatchingNumber_attained, ``ordinaryMatchingNumber_attained,
      ``cycle_matching_numbers, ``c6_collisionMatchingNumber, ``collisionMatchingNumber_defect] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
