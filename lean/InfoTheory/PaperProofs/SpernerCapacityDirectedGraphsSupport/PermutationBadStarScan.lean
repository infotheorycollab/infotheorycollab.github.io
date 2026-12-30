import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCanonicalStars

/-! Detecting a violated canonical atom by scanning degree centers. -/

open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Test a demand using the current tuple of permutations. -/
def residualArcTest {n k : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge]
    (π : Fin k → Equiv.Perm (Fin n)) (u v : Fin n) : Bool :=
  decide (H.edge u v) &&
    (List.finRange k).all (fun i => !(decide (T.edge (π i u) (π i v))))

/-- Count the residual arcs incident to a center by scanning their other endpoints. -/
def residualDegreeScan {n k : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) (v : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun u => residualArcTest T H π v u = true).card +
    ((Finset.univ : Finset (Fin n)).filter fun u => residualArcTest T H π u v = true).card

theorem residualArcTest_correct {n k : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge]
    (π : Fin k → Equiv.Perm (Fin n)) (u v : Fin n) :
    residualArcTest T H π u v = true ↔ (residualDemand T H π).edge u v := by
  simp [residualArcTest, residualDemand, List.all_eq_true, List.mem_finRange]

theorem residualDegreeScan_correct {n k : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) (v : Fin n) :
    residualDegreeScan T H π v = demandIncidentDegree (residualDemand T H π) v := by
  classical
  unfold residualDegreeScan demandIncidentDegree
  congr 1 <;> apply congrArg Finset.card <;> ext u <;>
    simp only [Finset.mem_filter, residualArcTest_correct]

/-- The scanner searches only the vertices, even when the family of atoms
has many distinct assignments for each vertex. -/
def findBadStarCenter {n k : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) (t : ℕ) :
    Option (Fin n) :=
  (List.finRange n).find? fun v => decide (t ≤ residualDegreeScan T H π v)

theorem findBadStarCenter_none_iff {n k t : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) :
    findBadStarCenter T H π t = none ↔
      ∀ v, demandIncidentDegree (residualDemand T H π) v < t := by
  simp only [findBadStarCenter, List.find?_eq_none, List.mem_finRange, forall_const,
    decide_eq_true_eq, residualDegreeScan_correct, not_le]

/-- A returned center identifies a currently true canonical atom using the
actual images of its closed star. -/
theorem findBadStarCenter_some {n k t : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) {v : Fin n}
    (h : findBadStarCenter T H π t = some v) :
    demandStarAssignments H v π ∈ highDegreeStarAtoms T H v t ∧
      permCanonicalEvent (demandStarAssignments H v π) π := by
  have hDegree : t ≤ demandIncidentDegree (residualDemand T H π) v := by
    have hs := List.find?_some (p := fun w : Fin n => decide (t ≤ residualDegreeScan T H π w))
      (a := v) h
    exact (residualDegreeScan_correct T H π v) ▸ decide_eq_true_eq.mp hs
  refine ⟨Finset.mem_image.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDegree⟩, rfl⟩, ?_⟩
  exact (permCanonicalEvent_demandStarAssignments H v π π).mpr (fun _ _ _ => rfl)

/-- Build an atom from the permutations by reading a closed star, without
enumerating the other possible assignments on that star. -/
def demandStarAssignmentScan {n k : ℕ} (H : DiGraph (Fin n)) [DecidableRel H.edge]
    (v : Fin n) (π : Fin k → Equiv.Perm (Fin n)) : Finset (Fin k × Fin n × Fin n) :=
  ((Finset.univ : Finset (Fin k)) ×ˢ
    (Finset.univ.filter fun u => u = v ∨ H.edge v u ∨ H.edge u v)).image
    (fun a => (a.1, a.2, π a.1 a.2))

theorem demandStarAssignmentScan_correct {n k : ℕ} (H : DiGraph (Fin n)) [DecidableRel H.edge]
    (v : Fin n) (π : Fin k → Equiv.Perm (Fin n)) :
    demandStarAssignmentScan H v π = demandStarAssignments H v π := by
  have hStar : (Finset.univ.filter fun u => u = v ∨ H.edge v u ∨ H.edge u v) = demandClosedStar H v := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_demandClosedStar_iff]
  unfold demandStarAssignmentScan demandStarAssignments
  rw [hStar]

/-- A violation can be located by one scan over centers and one read of the
violating star, with at most one returned atom for the chosen center. -/
theorem findBadStarCenter_scan_some {n k t : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) {v : Fin n}
    (h : findBadStarCenter T H π t = some v) :
    demandStarAssignmentScan H v π ∈ highDegreeStarAtoms T H v t ∧
      permCanonicalEvent (demandStarAssignmentScan H v π) π := by
  rw [demandStarAssignmentScan_correct]
  exact findBadStarCenter_some T H π h

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
