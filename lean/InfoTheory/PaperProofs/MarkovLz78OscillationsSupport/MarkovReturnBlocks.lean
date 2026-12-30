import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovRenewalPaths

/-! Decomposition of a Markov walk at its visits to a specified state. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Add the ending state to each interior block and concatenate. The first
block can start anywhere and each subsequent block starts at the ending state. -/
def joinReturnBlocks {s : ℕ} (j : Fin s) (blocks : List (List (Fin s))) : List (Fin s) :=
  blocks.flatMap (· ++ [j])

private theorem joinReturnBlocks_cons {s : ℕ} (j : Fin s) (w : List (Fin s))
    (ws : List (List (Fin s))) :
    joinReturnBlocks j (w :: ws) = (w ++ [j]) ++ joinReturnBlocks j ws := rfl

/-- The initial block and all later blocks obtained by cutting at visits.
The trailing fragment is kept, even when it is empty. -/
def splitReturnBlocks {s : ℕ} (j : Fin s) : List (Fin s) → List (Fin s) × List (List (Fin s))
  | [] => ([], [])
  | x :: xs =>
    let p := splitReturnBlocks j xs
    if x = j then ([], p.1 :: p.2) else (x :: p.1, p.2)

/-- Each of the returned blocks avoids the splitting state. -/
theorem splitReturnBlocks_avoids {s : ℕ} (j : Fin s) (w : List (Fin s)) :
    j ∉ (splitReturnBlocks j w).1 ∧ ∀ v ∈ (splitReturnBlocks j w).2, j ∉ v := by
  induction w with
  | nil => simp [splitReturnBlocks]
  | cons x xs ih =>
    by_cases hx : x = j
    · simpa [splitReturnBlocks, hx, ih.1] using ih.2
    · simpa [splitReturnBlocks, hx, Ne.symm hx, ih.1] using ih.2

private theorem head_split_snoc_join {s : ℕ} (j : Fin s) (w : List (Fin s)) :
    joinReturnBlocks j ((splitReturnBlocks j w).1 :: (splitReturnBlocks j w).2) = w ++ [j] := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = j
    · simp only [splitReturnBlocks, hx, ite_true, joinReturnBlocks_cons, List.nil_append,
        ih, List.cons_append]
    · simp only [splitReturnBlocks, hx, ite_false, joinReturnBlocks_cons, List.cons_append] at *
      rw [ih]

private theorem splitReturnBlocks_append_hit {s : ℕ} (j : Fin s) (w v : List (Fin s))
    (h : j ∉ w) : splitReturnBlocks j (w ++ j :: v) =
      (w, (splitReturnBlocks j v).1 :: (splitReturnBlocks j v).2) := by
  induction w with
  | nil => simp [splitReturnBlocks]
  | cons x xs ih =>
    obtain ⟨hNe, hTail⟩ : j ≠ x ∧ j ∉ xs := by simpa using h
    simp [splitReturnBlocks, Ne.symm hNe, ih hTail]

private theorem splitReturnBlocks_of_avoids {s : ℕ} (j : Fin s) (w : List (Fin s))
    (h : j ∉ w) : splitReturnBlocks j w = (w, []) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hNe, hRest⟩ : j ≠ x ∧ j ∉ xs := by simpa using h
    simp [splitReturnBlocks, Ne.symm hNe, ih hRest]

/-- A nonempty list of root-avoiding interior blocks is recovered by
splitting their joined walk after removing the final endpoint. -/
theorem splitReturnBlocks_join_dropLast {s : ℕ} (j : Fin s) (blocks : List (List (Fin s)))
    (h : ∀ v ∈ blocks, j ∉ v) (hNonempty : blocks ≠ []) :
    (splitReturnBlocks j (joinReturnBlocks j blocks).dropLast).1 ::
      (splitReturnBlocks j (joinReturnBlocks j blocks).dropLast).2 = blocks := by
  induction blocks with
  | nil => exact (hNonempty rfl).elim
  | cons w ws ih =>
    have hHead := h w List.mem_cons_self
    have hTail : ∀ v ∈ ws, j ∉ v := fun v hv => h v (List.mem_cons_of_mem _ hv)
    cases ws with
    | nil => simp [joinReturnBlocks, splitReturnBlocks_of_avoids j w hHead]
    | cons v vs =>
      have hJoin : joinReturnBlocks j (v :: vs) ≠ [] := by simp [joinReturnBlocks_cons]
      rw [joinReturnBlocks_cons, List.dropLast_append_of_ne_nil hJoin, List.append_assoc,
        List.singleton_append, splitReturnBlocks_append_hit j _ _ hHead, ih hTail (by simp)]

/-- Any walk written with its final visit separated has a unique
nonempty list of visit blocks, each with no interior visit to that state. -/
theorem existsUnique_returnBlocks {s : ℕ} (j : Fin s) (w : List (Fin s)) :
    ∃! blocks : List (List (Fin s)), blocks ≠ [] ∧ (∀ v ∈ blocks, j ∉ v) ∧
      joinReturnBlocks j blocks = w ++ [j] := by
  let p := splitReturnBlocks j w
  refine ⟨p.1 :: p.2, ⟨by simp, ?_, head_split_snoc_join j w⟩, ?_⟩
  · simp only [List.mem_cons, forall_eq_or_imp]
    exact splitReturnBlocks_avoids j w
  · intro blocks hb
    have hBlocks := splitReturnBlocks_join_dropLast j blocks hb.2.1 hb.1
    rwa [hb.2.2, List.dropLast_concat, eq_comm] at hBlocks

/-- A closed walk has the product of the weights of its actual return
blocks and the sum of their costs. -/
theorem joinReturnBlocks_products {s : ℕ} (M : PosMarkov s) (j : Fin s)
    (blocks : List (List (Fin s))) :
    transitionPathProduct M j (joinReturnBlocks j blocks) =
      (blocks.map (fun w => transitionPathProduct M j (w ++ [j]))).prod ∧
    markovWalkCost M j (joinReturnBlocks j blocks) =
      (blocks.map (fun w => markovWalkCost M j (w ++ [j]))).sum := by
  induction blocks with
  | nil => simp [joinReturnBlocks, transitionPathProduct, markovWalkCost]
  | cons w ws ih =>
    simp only [joinReturnBlocks_cons, transitionPathProduct_append, markovWalkCost_append,
      List.getLastD_concat, List.map_cons, List.prod_cons, List.sum_cons, ih.1, ih.2, and_self]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
