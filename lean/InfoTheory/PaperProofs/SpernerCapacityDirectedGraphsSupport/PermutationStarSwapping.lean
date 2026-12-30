import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationBadStarScan
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationSwapBound
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationSwappingProcess

/-! Apply the swapping theorem to the actual high-degree selector. -/

noncomputable section

open scoped BigOperators Classical ENNReal
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The oracle returns the canonical assignment of the first bad star found
by the vertex scan. -/
def selectHighDegreeStarAtom {n k : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (t : ℕ)
    (π : Fin k → Equiv.Perm (Fin n)) : Option (HighDegreeAtomIndex k T H t) :=
  match h : findBadStarCenter T H π t with
  | none => none
  | some v => some ⟨v, ⟨demandStarAssignmentScan H v π,
      (findBadStarCenter_scan_some T H π h).1⟩⟩

theorem selectHighDegreeStarAtom_sound {n k t : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n))
    (a : HighDegreeAtomIndex k T H t) (ha : selectHighDegreeStarAtom T H t π = some a) :
    permCanonicalEvent a.2.1 π := by
  unfold selectHighDegreeStarAtom at ha
  split at ha
  · contradiction
  · rename_i v hv
    have he := Option.some.inj ha
    rw [← he]
    exact (findBadStarCenter_scan_some T H π hv).2

theorem selectHighDegreeStarAtom_complete {n k t : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n))
    (h : selectHighDegreeStarAtom T H t π = none) (a : HighDegreeAtomIndex k T H t) :
    ¬ permCanonicalEvent a.2.1 π := by
  unfold selectHighDegreeStarAtom at h
  split at h
  · rename_i hv
    have hDegree := (findBadStarCenter_none_iff T H π).mp hv a.1
    exact fun hπ => (not_le.mpr hDegree)
      ((highDegree_iff_exists_starAtom T H a.1 t π).mpr ⟨a.2.1, a.2.2, hπ⟩)
  · contradiction

/-- The actual high-degree swapping procedure uses at most four times the
sum of the centerwise degree-tail bounds in expectation. -/
theorem highDegreeStarSwapping_expectedIterations_le (hHS : HarrisSrinivasanSwapInput.{0})
    {n k t : ℕ} (T H : DiGraph (Fin n)) [DecidableRel T.edge] [DecidableRel H.edge]
    (hMass : ∀ a : HighDegreeAtomIndex k T H t,
      permClosedNhdMass (fun b : HighDegreeAtomIndex k T H t => b.2.1) a ≤ 1 / 2)
    {δ : ℝ} (hTail : ∀ v, permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v) ≤ δ) :
    permutationSwapExpectedIterations (fun a : HighDegreeAtomIndex k T H t => a.2.1)
        (selectHighDegreeStarAtom T H t) ≤ ENNReal.ofReal (4 * (n : ℝ) * δ) := by
  let P (a : HighDegreeAtomIndex k T H t) := a.2.1
  let x a := 2 * permProb n k (permCanonicalEvent (P a))
  have hWitness (a : HighDegreeAtomIndex k T H t) : ∃ π, permCanonicalEvent (P a) π := by
    obtain ⟨π, _, hπ⟩ := Finset.mem_image.mp a.2.2
    refine ⟨π, ?_⟩
    change permCanonicalEvent a.2.1 π
    rw [← hπ]
    exact (permCanonicalEvent_demandStarAssignments H a.1 π π).mpr (fun _ _ _ => rfl)
  have hWeight (a : HighDegreeAtomIndex k T H t) : 0 < x a ∧ x a < 1 :=
    ⟨mul_pos (by norm_num) (highDegreeStarAtom_probability_pos a),
      (permClosedNhdMass_product_criterion P hMass a).1.trans_lt (by norm_num)⟩
  exact (hHS.expectedIterations_le P (selectHighDegreeStarAtom T H t) x hWitness
    (selectHighDegreeStarAtom_sound T H) (selectHighDegreeStarAtom_complete T H) hWeight
    (fun a => (permClosedNhdMass_product_criterion P hMass a).2)).trans
    (ENNReal.ofReal_le_ofReal (highDegreeStarAtoms_swap_total_le T H hMass hTail))

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
