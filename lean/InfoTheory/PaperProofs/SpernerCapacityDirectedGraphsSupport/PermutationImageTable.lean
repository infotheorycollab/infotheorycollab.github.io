import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationSwappingProcess
import Mathlib.Data.List.OfFn

/-! Materialize permutation updates with a bounded-size image table. -/

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A table of one entry per vertex. -/
def permutationImageTable {n : ℕ} (π : Equiv.Perm (Fin n)) : List (Fin n) :=
  List.ofFn π

@[simp] theorem permutationImageTable_length {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permutationImageTable π).length = n := List.length_ofFn

@[simp] theorem permutationImageTable_get {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (permutationImageTable π)[i.val]'(by simpa only [permutationImageTable_length] using i.isLt) = π i := by
  simp [permutationImageTable]

/-- Materialize a swap by reading the previous table once for each output
position. Its table size is independent of the number of previous swaps. -/
def swapPermutationImageTable {n : ℕ} (table : List (Fin n)) (hLen : table.length = n) (x y : Fin n) :
    List (Fin n) :=
  List.ofFn fun i : Fin n =>
    let j := Equiv.swap x y i
    table[j.val]'(hLen.symm ▸ j.isLt)

@[simp] theorem swapPermutationImageTable_length {n : ℕ} (table : List (Fin n)) (hLen : table.length = n)
    (x y : Fin n) : (swapPermutationImageTable table hLen x y).length = n := List.length_ofFn

theorem swapPermutationImageTable_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n) :
    swapPermutationImageTable (permutationImageTable π) (permutationImageTable_length π) x y =
      permutationImageTable ((Equiv.swap x y).trans π) := by
  unfold swapPermutationImageTable
  simp only [permutationImageTable] at ⊢
  congr 1
  funext i
  simp [Equiv.trans_apply]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
