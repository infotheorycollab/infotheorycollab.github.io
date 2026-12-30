import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovReturnBlocks

/-! Reindexing of positive-length paths ending at one state by one
first hit followed by any finite number of first-return blocks. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Nonempty lists of interior blocks, each avoiding the ending state. -/
abbrev CompleteReturnBlocks {s : ℕ} (j : Fin s) :=
  {blocks : List (List (Fin s)) // blocks ≠ [] ∧ ∀ w ∈ blocks, j ∉ w}

/-- Positive-length paths ending at `j`, with their final `j` removed,
are in bijection with admissible lists of visit blocks. -/
def positiveReturnWalkEquiv {s : ℕ} (j : Fin s) : CompleteReturnBlocks j ≃ List (Fin s) :=
  Equiv.ofBijective (fun u => (joinReturnBlocks j u.1).dropLast) (by
    refine ⟨?_, ?_⟩
    · intro u v hEq
      change (joinReturnBlocks j u.val).dropLast = (joinReturnBlocks j v.val).dropLast at hEq
      apply Subtype.ext
      calc
        u.val = (splitReturnBlocks j (joinReturnBlocks j u.val).dropLast).1 ::
            (splitReturnBlocks j (joinReturnBlocks j u.val).dropLast).2 :=
          (splitReturnBlocks_join_dropLast j u.val u.2.2 u.2.1).symm
        _ = (splitReturnBlocks j (joinReturnBlocks j v.val).dropLast).1 ::
            (splitReturnBlocks j (joinReturnBlocks j v.val).dropLast).2 := by rw [hEq]
        _ = v.val := splitReturnBlocks_join_dropLast j v.val v.2.2 v.2.1
    · intro w
      obtain ⟨u, hu, _⟩ := existsUnique_returnBlocks j w
      exact ⟨⟨u, hu.1, hu.2.1⟩, by simp [hu.2.2]⟩)

/-- With an arbitrary initial state, the first block has the first-hit
weight and cost. All subsequent blocks start at the return state. -/
theorem firstHitBlocks_products {s : ℕ} (M : PosMarkov s) (i j : Fin s)
    (head : List (Fin s)) (tail : List (List (Fin s))) :
    transitionPathProduct M i (joinReturnBlocks j (head :: tail)) =
      transitionPathProduct M i (head ++ [j]) *
        (tail.map (fun w => transitionPathProduct M j (w ++ [j]))).prod ∧
    markovWalkCost M i (joinReturnBlocks j (head :: tail)) =
      markovWalkCost M i (head ++ [j]) +
        (tail.map (fun w => markovWalkCost M j (w ++ [j]))).sum := by
  change transitionPathProduct M i ((head ++ [j]) ++ joinReturnBlocks j tail) = _ ∧
    markovWalkCost M i ((head ++ [j]) ++ joinReturnBlocks j tail) = _
  have hTail := joinReturnBlocks_products M j tail
  simp only [transitionPathProduct_append, markovWalkCost_append, List.getLastD_concat,
    hTail.1, hTail.2, and_self]

/-- A visit block before adjoining its terminal return letter. -/
abbrev ReturnInterior {s : ℕ} (j : Fin s) := {w : List (Fin s) // j ∉ w}

private def packHitReturnBlocks {s : ℕ} (j : Fin s) (u : ReturnInterior j × List (ReturnInterior j)) :
    CompleteReturnBlocks j :=
  ⟨u.1.val :: u.2.map Subtype.val, List.cons_ne_nil _ _, by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact u.1.property
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
      exact v.property⟩

/-- A first-hit block and a list of return blocks determine the entire
admissible sequence of visit blocks. -/
def hitReturnBlocksEquiv {s : ℕ} (j : Fin s) :
    (ReturnInterior j × List (ReturnInterior j)) ≃ CompleteReturnBlocks j :=
  Equiv.ofBijective (packHitReturnBlocks j) (by
    refine ⟨?_, ?_⟩
    · intro a b h
      have hLists := congrArg Subtype.val h
      change a.1.val :: a.2.map Subtype.val = b.1.val :: b.2.map Subtype.val at hLists
      obtain ⟨hHead, hTail⟩ := List.cons.inj hLists
      exact Prod.ext (Subtype.ext hHead) (List.map_injective_iff.mpr Subtype.val_injective hTail)
    · rintro ⟨blocks, hNe, hAvoid⟩
      cases blocks with
      | nil => exact (hNe rfl).elim
      | cons w ws =>
        let hTail : ∀ v ∈ ws, j ∉ v := fun v hv => hAvoid v (List.mem_cons_of_mem _ hv)
        refine ⟨(⟨w, hAvoid w List.mem_cons_self⟩, ws.attachWith (fun v => j ∉ v) hTail),
          Subtype.ext ?_⟩
        change w :: (ws.attachWith (fun v => j ∉ v) hTail).map Subtype.val = w :: ws
        rw [List.attachWith_map_subtype_val hTail])

private theorem joinReturnBlocks_last {s : ℕ} (j : Fin s) (blocks : List (List (Fin s)))
    (h : blocks ≠ []) : (joinReturnBlocks j blocks).dropLast ++ [j] = joinReturnBlocks j blocks := by
  induction blocks with
  | nil => exact (h rfl).elim
  | cons w ws ih =>
    cases ws with
    | nil => simp [joinReturnBlocks]
    | cons v vs =>
      have hn : joinReturnBlocks j (v :: vs) ≠ [] := by
        change (v ++ [j]) ++ joinReturnBlocks j vs ≠ []
        simp
      change ((w ++ [j]) ++ joinReturnBlocks j (v :: vs)).dropLast ++ [j] = _
      rw [List.dropLast_append_of_ne_nil hn, List.append_assoc, ih (List.cons_ne_nil _ _)]
      rfl

/-- Reindexing the positive endpoint reward sum by its first hit and
subsequent returns preserves the exact probabilities and cost shifts. -/
theorem positivePathReward_tsum_eq_hitReturn {s : ℕ} (M : PosMarkov s) (i j : Fin s)
    (x : ℝ) (f : ℝ → ℝ) :
    (∑' w : List (Fin s), transitionPathProduct M i (w ++ [j]) *
      f (x - markovWalkCost M i (w ++ [j]))) =
      ∑' u : ReturnInterior j × List (ReturnInterior j),
        (transitionPathProduct M i (u.1.val ++ [j]) *
          (u.2.map (fun w => transitionPathProduct M j (w.val ++ [j]))).prod) *
        f (x - (markovWalkCost M i (u.1.val ++ [j]) +
          (u.2.map (fun w => markovWalkCost M j (w.val ++ [j]))).sum)) := by
  let e := (hitReturnBlocksEquiv j).trans (positiveReturnWalkEquiv j)
  let g (w : List (Fin s)) := transitionPathProduct M i (w ++ [j]) *
    f (x - markovWalkCost M i (w ++ [j]))
  change (∑' w, g w) = _
  rw [← Equiv.tsum_eq e g]
  refine tsum_congr fun u => ?_
  have hLast : e u ++ [j] = joinReturnBlocks j (u.1.val :: u.2.map Subtype.val) :=
    joinReturnBlocks_last j _ (List.cons_ne_nil _ _)
  dsimp only [g]
  rw [hLast]
  have hProd := firstHitBlocks_products M i j u.1.val (u.2.map Subtype.val)
  simp only [hProd.1, hProd.2, List.map_map, Function.comp_def]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
