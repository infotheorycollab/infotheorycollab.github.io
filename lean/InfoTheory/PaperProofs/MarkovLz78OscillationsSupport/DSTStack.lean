import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ParserAndProfile

/-! Finite independent-string stacks and the deterministic split at the root. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem dstInsertDepth_spec {s : ℕ} (D : Finset (List (Fin s))) (x : ℕ → Fin s) :
    1 ≤ dstInsertDepth D x ∧ stringPrefix x (dstInsertDepth D x) ∉ D := by
  unfold dstInsertDepth
  exact Nat.find_spec (p := fun k : ℕ => 1 ≤ k ∧ stringPrefix x k ∉ D) _

private theorem dstInsertDepth_le {s : ℕ} (D : Finset (List (Fin s))) (x : ℕ → Fin s)
    {k : ℕ} (hk : 1 ≤ k) (hMissing : stringPrefix x k ∉ D) : dstInsertDepth D x ≤ k := by
  unfold dstInsertDepth
  exact Nat.find_min' _ ⟨hk, hMissing⟩

private theorem stringPrefix_succ_tail {s : ℕ} (x : ℕ → Fin s) (k : ℕ) :
    stringPrefix x (k + 1) = x 0 :: stringPrefix (fun j => x (j + 1)) k := by
  simp [stringPrefix, List.ofFn_succ]

private def prefixLetter {s : ℕ} (i : Fin s) : List (Fin s) ↪ List (Fin s) :=
  ⟨List.cons i, fun _ _ h => (List.cons.inj h).2⟩

/-- The disjoint union of all child dictionaries, with their root letter prepended. -/
def dstForest {s : ℕ} (children : Fin s → Finset (List (Fin s))) : Finset (List (Fin s)) :=
  univ.biUnion fun i => (children i).map (prefixLetter i)

@[simp] theorem cons_mem_dstForest {s : ℕ} (children : Fin s → Finset (List (Fin s)))
    (i : Fin s) (w : List (Fin s)) : i :: w ∈ dstForest children ↔ w ∈ children i := by
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
    obtain ⟨v, hv, hEq⟩ := Finset.mem_map.mp hj
    change j :: v = i :: w at hEq
    obtain ⟨rfl, rfl⟩ := List.cons.inj hEq
    exact hv
  · intro hw
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩

/-- A nonempty stack's root together with the child dictionaries. -/
def rootedDST {s : ℕ} (i : Fin s) (children : Fin s → Finset (List (Fin s))) :
    Finset (List (Fin s)) :=
  insert [i] ((dstForest children).map (prefixLetter i))

private theorem rootedDST_mem_long {s : ℕ} (i j : Fin s)
    (children : Fin s → Finset (List (Fin s))) (w : List (Fin s)) :
    i :: j :: w ∈ rootedDST i children ↔ w ∈ children j := by
  simp only [rootedDST, Finset.mem_insert, List.cons.injEq, List.cons_ne_nil, and_false, false_or,
    Finset.mem_map, prefixLetter]
  constructor
  · rintro ⟨v, hv, hEq⟩
    change i :: v = i :: j :: w at hEq
    have hvEq : v = j :: w := (List.cons.inj hEq).2
    subst v
    exact (cons_mem_dstForest children j w).mp hv
  · intro hw
    exact ⟨j :: w, (cons_mem_dstForest children j w).mpr hw, rfl⟩

/-- The first stack string stores its first letter at depth one. -/
theorem dstInsertDepth_empty {s : ℕ} (x : ℕ → Fin s) : dstInsertDepth ∅ x = 1 :=
  le_antisymm (dstInsertDepth_le ∅ x le_rfl (Finset.notMem_empty _))
    (dstInsertDepth_spec ∅ x).1

/-- After the root is occupied, the insertion depth is one plus the depth
of the shifted string in the appropriate branch of the forest. -/
theorem dstInsertDepth_rooted {s : ℕ} (x : ℕ → Fin s)
    (children : Fin s → Finset (List (Fin s))) :
    dstInsertDepth (rootedDST (x 0) children) x =
      1 + dstInsertDepth (dstForest children) (fun j => x (j + 1)) := by
  let D := rootedDST (x 0) children
  let T := dstForest children
  let y : ℕ → Fin s := fun j => x (j + 1)
  have hRoot : stringPrefix x 1 ∈ D := by
    simp [D, stringPrefix, rootedDST]
  have hMem (k : ℕ) (hk : 1 ≤ k) :
      stringPrefix x (k + 1) ∈ D ↔ stringPrefix y k ∈ T := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [stringPrefix_succ_tail]
    change x 0 :: stringPrefix y (l + 1) ∈ D ↔ _
    rw [stringPrefix_succ_tail]
    exact (rootedDST_mem_long _ _ _ _).trans (cons_mem_dstForest _ _ _).symm
  have hd := dstInsertDepth_spec D x
  have hd₂ : 2 ≤ dstInsertDepth D x := by
    by_contra! h
    have heq : dstInsertDepth D x = 1 := by omega
    exact hd.2 (by simpa only [heq] using hRoot)
  have hTail := dstInsertDepth_spec T y
  have hHi := dstInsertDepth_le D x (by omega : 1 ≤ dstInsertDepth T y + 1)
    (fun h => hTail.2 ((hMem _ hTail.1).mp h))
  have hDiff : dstInsertDepth D x - 1 + 1 = dstInsertDepth D x := by omega
  have hLo := dstInsertDepth_le T y (by omega : 1 ≤ dstInsertDepth D x - 1)
    (fun h => hd.2 (hDiff ▸ (hMem _ (by omega)).mpr h))
  change dstInsertDepth D x = 1 + dstInsertDepth T y
  omega

/-- Every insertion into a forest is made in the branch picked by the first letter. -/
theorem dstInsertDepth_forest {s : ℕ} (x : ℕ → Fin s)
    (children : Fin s → Finset (List (Fin s))) (hRoot : [] ∈ children (x 0)) :
    dstInsertDepth (dstForest children) x =
      1 + dstInsertDepth (children (x 0)) (fun j => x (j + 1)) := by
  let D := dstForest children
  let y : ℕ → Fin s := fun j => x (j + 1)
  let T := children (x 0)
  have hMem (k : ℕ) : stringPrefix x (k + 1) ∈ D ↔ stringPrefix y k ∈ T := by
    rw [stringPrefix_succ_tail]
    exact cons_mem_dstForest _ _ _
  have hd := dstInsertDepth_spec D x
  have hd₂ : 2 ≤ dstInsertDepth D x := by
    by_contra! h
    have heq : dstInsertDepth D x = 1 := by omega
    exact hd.2 (by rw [heq]; exact (hMem 0).mpr (by simpa [stringPrefix] using hRoot))
  have hTail := dstInsertDepth_spec T y
  have hHi := dstInsertDepth_le D x (by omega : 1 ≤ dstInsertDepth T y + 1)
    (fun h => hTail.2 ((hMem _).mp h))
  have hDiff : dstInsertDepth D x - 1 + 1 = dstInsertDepth D x := by omega
  have hLo := dstInsertDepth_le T y (by omega : 1 ≤ dstInsertDepth D x - 1)
    (fun h => hd.2 (hDiff ▸ (hMem _).mpr h))
  change dstInsertDepth D x = 1 + dstInsertDepth T y
  omega


private theorem nil_not_mem_dstForest {s : ℕ} (children : Fin s → Finset (List (Fin s))) :
    [] ∉ dstForest children := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
  obtain ⟨w, _, hEq⟩ := Finset.mem_map.mp hj
  change j :: w = [] at hEq
  exact List.cons_ne_nil _ _ hEq

private theorem dstForest_update_insert {s : ℕ} (children : Fin s → Finset (List (Fin s)))
    (i : Fin s) (w : List (Fin s)) :
    dstForest (Function.update children i (insert w (children i))) =
      insert (i :: w) (dstForest children) := by
  ext v
  cases v with
  | nil => simp [nil_not_mem_dstForest]
  | cons j v =>
    by_cases h : j = i
    · subst j
      simp [List.cons.injEq, cons_mem_dstForest]
    · simp [List.cons.injEq, h, cons_mem_dstForest]

/-- A child stores its root before applying ordinary nonempty-prefix insertions. -/
def dstSubtreeInsert {s : ℕ} (D : Finset (List (Fin s))) (x : ℕ → Fin s) :
    Finset (List (Fin s)) :=
  if [] ∈ D then dstInsert D x else insert [] D

/-- Insertion into a forest updates exactly its selected child. -/
theorem dstInsert_forest {s : ℕ} (x : ℕ → Fin s)
    (children : Fin s → Finset (List (Fin s))) :
    dstInsert (dstForest children) x = dstForest (Function.update children (x 0)
      (dstSubtreeInsert (children (x 0)) (fun j => x (j + 1)))) := by
  by_cases hRoot : [] ∈ children (x 0)
  · rw [dstSubtreeInsert, ite_eq_left hRoot, dstInsert, dstInsertDepth_forest x children hRoot]
    rw [Nat.add_comm 1, stringPrefix_succ_tail, ← dstForest_update_insert, dstInsert]
  · have hMiss : stringPrefix x 1 ∉ dstForest children := by
      simpa [stringPrefix_succ_tail, stringPrefix, cons_mem_dstForest] using hRoot
    have hDepth : dstInsertDepth (dstForest children) x = 1 :=
      le_antisymm (dstInsertDepth_le _ x le_rfl hMiss) (dstInsertDepth_spec _ x).1
    rw [dstSubtreeInsert, ite_eq_right hRoot, dstInsert, hDepth, dstForest_update_insert]
    simp [stringPrefix]

/-- Once the first string has been stored, another stack insertion updates
only the subtree selected by the second letter. -/
theorem dstInsert_rooted {s : ℕ} (x : ℕ → Fin s)
    (children : Fin s → Finset (List (Fin s))) :
    dstInsert (rootedDST (x 0) children) x = rootedDST (x 0)
      (Function.update children (x 1)
        (dstSubtreeInsert (children (x 1)) (fun j => x (j + 2)))) := by
  let y : ℕ → Fin s := fun j => x (j + 1)
  have h := dstInsert_forest y children
  change dstInsert (dstForest children) y = dstForest (Function.update children (x 1)
        (dstSubtreeInsert (children (x 1)) (fun j => x (j + 2)))) at h
  rw [dstInsert, dstInsertDepth_rooted, Nat.add_comm 1, stringPrefix_succ_tail]
  unfold rootedDST
  rw [← h, dstInsert, Finset.map_insert]
  exact Finset.insert_comm _ _ _

/-- The mark survives the deletion of the shared initial letter. -/
theorem dstInsertMark_rooted {s : ℕ} (x : ℕ → Fin s)
    (children : Fin s → Finset (List (Fin s))) :
    x (dstInsertDepth (rootedDST (x 0) children) x) =
      (fun j => x (j + 1)) (dstInsertDepth (dstForest children) (fun j => x (j + 1))) := by
  rw [dstInsertDepth_rooted, Nat.add_comm]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
