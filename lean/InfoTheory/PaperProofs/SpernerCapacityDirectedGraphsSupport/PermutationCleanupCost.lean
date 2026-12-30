import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCleanupAlgorithm
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationScanCost

/-! Charges for the finite searches in the deterministic cleanup. -/

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Search until the first successful test and add the charges of the tests
that are actually evaluated. -/
def findWithTestCount {X : Type*} (test : X → Bool × ℕ) : List X → Option X × ℕ
  | [] => (none, 0)
  | x :: xs =>
    let tested := test x
    if tested.1 then (some x, tested.2) else
      let found := findWithTestCount test xs
      (found.1, tested.2 + found.2)

theorem findWithTestCount_correct {X : Type*} (test : X → Bool × ℕ) (xs : List X)
    {B : ℕ} (hCost : ∀ x ∈ xs, (test x).2 ≤ B) :
    (findWithTestCount test xs).1 = xs.find? (fun x => (test x).1) ∧
      (findWithTestCount test xs).2 ≤ xs.length * B := by
  induction xs with
  | nil => simp [findWithTestCount]
  | cons x xs ih =>
    have hX := hCost x (List.mem_cons_self (a := x) (l := xs))
    have hRest := ih (fun y hy => hCost y (List.mem_cons_of_mem _ hy))
    cases h : (test x).1
    · simpa [findWithTestCount, h, Nat.add_mul, Nat.add_comm, hRest.1] using Nat.add_le_add hX hRest.2
    · simpa [findWithTestCount, h, Nat.add_mul] using hX.trans (Nat.le_add_left _ _)

/-- At most one check for each prior arc is needed to test any candidate
color. The whole color search is therefore bounded by the product of the
number of colors and the number of prior arcs. -/
theorem cleanupColorSearch_checks_le {X C : Type*} (arcs : List X) (colors : List C)
    (accept : C → X → Bool) :
    let search := findWithTestCount (fun c => allWithLookupCount (accept c) arcs) colors
    search.1 = colors.find? (fun c => arcs.all (accept c)) ∧ search.2 ≤ colors.length * arcs.length := by
  have h := findWithTestCount_correct (fun c => allWithLookupCount (accept c) arcs) colors
    (fun c _ => (allWithLookupCount_correct (accept c) arcs).2)
  simpa only [(allWithLookupCount_correct _ arcs).1] using h

/-- Summing the per-insertion bound over the arc list gives a quadratic bound
in the number of arcs, multiplied by the fixed cleanup color count. -/
def cleanupColorBudget (colors : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => colors * m + cleanupColorBudget colors m

theorem cleanupColorBudget_le (colors m : ℕ) : cleanupColorBudget colors m ≤ colors * m ^ 2 := by
  induction m with
  | zero => simp [cleanupColorBudget]
  | succ m ih =>
    rw [cleanupColorBudget]
    have h : m + m ^ 2 ≤ (m + 1) ^ 2 := by nlinarith
    calc
      _ ≤ colors * m + colors * m ^ 2 := Nat.add_le_add_left ih _
      _ = colors * (m + m ^ 2) := by rw [Nat.mul_add]
      _ ≤ _ := Nat.mul_le_mul_left colors h

/-- Evaluate the actual greedy coloring, accumulating its endpoint and color
tests. The color function is stored as a chain of updates. -/
def demandCleanupColorWithCount {n : ℕ} (d : ℕ) :
    List (Fin n × Fin n) → ((Fin n × Fin n) → Fin (2 * d + 1)) × ℕ
  | [] => (fun _ => 0, 0)
  | a :: rest =>
    let previous := demandCleanupColorWithCount d rest
    let search := findWithTestCount (fun j => allWithLookupCount
      (fun b => !(decide ((b.1 = a.1 ∨ b.2 = a.1) ∨ (b.1 = a.2 ∨ b.2 = a.2)) &&
        decide (previous.1 b = j))) rest) (List.finRange (2 * d + 1))
    (Function.update previous.1 a (search.1.getD 0), search.2 + previous.2)

theorem demandCleanupColorWithCount_correct {n : ℕ} (d : ℕ) (arcs : List (Fin n × Fin n)) :
    (demandCleanupColorWithCount d arcs).1 = demandCleanupColor d arcs ∧
      (demandCleanupColorWithCount d arcs).2 ≤ cleanupColorBudget (2 * d + 1) arcs.length := by
  induction arcs with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons a rest ih =>
    let previous := demandCleanupColorWithCount d rest
    let accept (j : Fin (2 * d + 1)) (b : Fin n × Fin n) :=
      !(decide ((b.1 = a.1 ∨ b.2 = a.1) ∨ (b.1 = a.2 ∨ b.2 = a.2)) && decide (previous.1 b = j))
    let colors := List.finRange (2 * d + 1)
    let search := findWithTestCount (fun j => allWithLookupCount (accept j) rest) colors
    have hSearch := cleanupColorSearch_checks_le rest colors accept
    change search.1 = colors.find? (fun j => rest.all (accept j)) ∧ search.2 ≤ colors.length * rest.length at hSearch
    constructor
    · change Function.update previous.1 a (search.1.getD 0) = demandCleanupColor d (a :: rest)
      rw [hSearch.1]
      have he : previous.1 = demandCleanupColor d rest := ih.1
      unfold accept colors
      rw [he]
      rfl
    · change search.2 + previous.2 ≤ (2 * d + 1) * rest.length + cleanupColorBudget (2 * d + 1) rest.length
      exact Nat.add_le_add (by simpa [colors] using hSearch.2) ih.2

/-- With demand arcs enumerated from the adjacency table, the number of
greedy color tests is bounded by a fixed polynomial in the input order. -/
theorem demandCleanupColorWithCount_graph_le {n : ℕ} (H : InfoTheory.DiGraph (Fin n)) [DecidableRel H.edge]
    (d : ℕ) :
    (demandCleanupColorWithCount d (demandArcList H)).2 ≤ (2 * d + 1) * n ^ 4 := by
  have h := (demandCleanupColorWithCount_correct d (demandArcList H)).2
  have hBound' : (demandArcList H).length ^ 2 ≤ n ^ 4 := by
    calc
      _ ≤ (n ^ 2) ^ 2 := Nat.pow_le_pow_left (demandArcList_length_le H) 2
      _ = _ := by rw [← pow_mul]
  exact h.trans ((cleanupColorBudget_le _ _).trans (Nat.mul_le_mul_left _ hBound'))

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
