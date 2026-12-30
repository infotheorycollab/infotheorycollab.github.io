import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationBadStarScan

/-! Lookup counts for the bad-star detection oracle. -/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Check a list of Boolean conditions, counting the tests performed before
the first failed condition. -/
def allWithLookupCount {V : Type*} (test : V → Bool) : List V → Bool × ℕ
  | [] => (true, 0)
  | x :: xs => if test x then
      let rest := allWithLookupCount test xs
      (rest.1, rest.2 + 1)
    else (false, 1)

theorem allWithLookupCount_correct {V : Type*} (test : V → Bool) (xs : List V) :
    (allWithLookupCount test xs).1 = xs.all test ∧
      (allWithLookupCount test xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [allWithLookupCount]
  | cons x xs ih =>
    cases h : test x
    · simp [allWithLookupCount, h]
    · simpa [allWithLookupCount, h] using ih

/-- The same residual-arc test, counting demand and tournament entries read. -/
def residualArcTestWithLookupCount {n k : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n))
    (u v : Fin n) : Bool × ℕ :=
  if decide (H.edge u v) then
    let rest := allWithLookupCount (fun i => !(decide (T.edge (π i u) (π i v)))) (List.finRange k)
    (rest.1, rest.2 + 1)
  else (false, 1)

theorem residualArcTestWithLookupCount_correct {n k : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) (u v : Fin n) :
    (residualArcTestWithLookupCount T H π u v).1 = residualArcTest T H π u v ∧
      (residualArcTestWithLookupCount T H π u v).2 ≤ k + 1 := by
  cases h : decide (H.edge u v)
  · simp [residualArcTestWithLookupCount, residualArcTest, h]
  · simpa [residualArcTestWithLookupCount, residualArcTest, h] using
      allWithLookupCount_correct (fun i => !(decide (T.edge (π i u) (π i v)))) (List.finRange k)

/-- A full scan counts both incidences of each ordered demand. A selector
that stops at the first violation performs at most these lookups. -/
def residualDegreeFullScanLookups {n k : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) : ℕ :=
  ∑ v : Fin n, ∑ u : Fin n,
    ((residualArcTestWithLookupCount T H π v u).2 + (residualArcTestWithLookupCount T H π u v).2)

theorem residualDegreeFullScanLookups_le {n k : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) :
    residualDegreeFullScanLookups T H π ≤ 2 * n ^ 2 * (k + 1) := by
  calc
    _ ≤ ∑ _v : Fin n, ∑ _u : Fin n, ((k + 1) + (k + 1)) := by
      exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ =>
        Nat.add_le_add (residualArcTestWithLookupCount_correct T H π v u).2
          (residualArcTestWithLookupCount_correct T H π u v).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]; ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
