import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationOperationalCover
import Mathlib.Data.List.OfFn

/-! Compute residual adjacency from finite permutation tables. -/

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

def residualDemandTest {n k : ℕ} (T H : DiGraph (Fin n)) [DecidableRel T.edge] [DecidableRel H.edge]
    (π : Fin k → Equiv.Perm (Fin n)) (u v : Fin n) : Bool :=
  decide (H.edge u v) && (List.finRange k).all (fun i => !(decide (T.edge (π i u) (π i v))))

theorem residualDemandTest_correct {n k : ℕ} (T H : DiGraph (Fin n)) [DecidableRel T.edge]
    [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) (u v : Fin n) :
    residualDemandTest T H π u v = true ↔ (residualDemand T H π).edge u v := by
  simp [residualDemandTest, residualDemand]

/-- Store the residual demand as an explicit Boolean table. Constructing its
entries scans the given columns with early exit. -/
def residualDemandTable {n k : ℕ} (T H : DiGraph (Fin n)) [DecidableRel T.edge] [DecidableRel H.edge]
    (π : Fin k → Equiv.Perm (Fin n)) : List (List Bool) :=
  List.ofFn fun u : Fin n => List.ofFn fun v : Fin n => residualDemandTest T H π u v

theorem residualDemandTable_num_entries {n k : ℕ} (T H : DiGraph (Fin n)) [DecidableRel T.edge]
    [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) :
    ((residualDemandTable T H π).map List.length).sum = n ^ 2 := by
  simp [residualDemandTable, List.map_ofFn, Function.comp_def, List.ofFn_const, pow_two]

theorem residualDemandTable_get {n k : ℕ} (T H : DiGraph (Fin n)) [DecidableRel T.edge]
    [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) (u v : Fin n) :
    ((residualDemandTable T H π)[u.val]'(by simp [residualDemandTable]))[v.val]'(by
      simp [residualDemandTable]) = true ↔ (residualDemand T H π).edge u v := by
  simpa [residualDemandTable] using residualDemandTest_correct T H π u v

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
