import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropySourceFold

/-! # The timed cut-set register from the original probability words -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyLayout

open RationalRegisters
open scoped BigOperators
open ReducerEntropyQueries (Query joint columns rows)
open ReducerEntropyMassVisit (RoundField)

def cutSetQueries (k l : ℕ) : List (Query k l) := joint k l ++ columns k l ++ rows k l

private theorem intervalKind_joint {k l : ℕ} {q : Query k l} (h : q ∈ joint k l) :
    sumIndex q = 0 ∧ outward q = true := by
  rw [joint, List.mem_ofFn'] at h
  obtain ⟨_, rfl⟩ := h
  exact ⟨rfl, rfl⟩

private theorem intervalKind_columns {k l : ℕ} {q : Query k l} (h : q ∈ columns k l) :
    sumIndex q = 1 ∧ outward q = false := by
  rw [columns, List.mem_ofFn'] at h
  obtain ⟨_, rfl⟩ := h
  exact ⟨rfl, rfl⟩

private theorem intervalKind_rows {k l : ℕ} {q : Query k l} (h : q ∈ rows k l) :
    sumIndex q = 2 ∧ outward q = false := by
  rw [rows, List.mem_ofFn'] at h
  obtain ⟨_, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem cutSetQueries_nodup (k l : ℕ) : (cutSetQueries k l).Nodup := by
  have dj : (joint k l).Nodup := List.nodup_ofFn.mpr (fun _ _ h => finProdFinEquiv.symm.injective (Query.joint.inj h))
  have dc : (columns k l).Nodup := List.nodup_ofFn.mpr (fun _ _ h => Query.col.inj h)
  have dr : (rows k l).Nodup := List.nodup_ofFn.mpr (fun _ _ h => Query.row.inj h)
  rw [cutSetQueries, List.nodup_append', List.nodup_append']
  refine ⟨⟨dj, dc, ?_⟩, dr, ?_⟩
  · rw [List.disjoint_left]
    intro q hJ hC
    exact (by decide : (0 : Fin 3) ≠ 1) ((intervalKind_joint hJ).1.symm.trans (intervalKind_columns hC).1)
  · rw [List.disjoint_left]
    intro q h hR
    rcases List.mem_append.mp h with hJ | hC
    · exact (by decide : (0 : Fin 3) ≠ 2) ((intervalKind_joint hJ).1.symm.trans (intervalKind_rows hR).1)
    · exact (by decide : (1 : Fin 3) ≠ 2) ((intervalKind_columns hC).1.symm.trans (intervalKind_rows hR).1)

private theorem filterKind {α : Type} (s : List α) (f : α → Fin 3) (j k : Fin 3)
    (h : ∀ a ∈ s, f a = k) :
    s.filter (fun a => f a = j) = if k = j then s else [] := by
  induction s with
  | nil => split <;> rfl
  | cons hd rest ih =>
    have hh := h hd (List.mem_cons_self ..)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    by_cases htj : k = j <;> simp [hh, ht, htj]

private theorem joint_exact (I : RationalTwoWayInput) :
    (((cutSetQueries I.k I.l).filter (fun q => sumIndex q = 0)).map (stamp I)).sum =
      finiteEntropyUpper (truncationBits I) (rationalJoint (uniformRationalJoint I.p)) := by
  simp only [cutSetQueries, List.filter_append, filterKind _ _ 0 0 (fun _ h => (intervalKind_joint h).1),
    filterKind _ _ 0 1 (fun _ h => (intervalKind_columns h).1),
    filterKind _ _ 0 2 (fun _ h => (intervalKind_rows h).1), ite_true,
    ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_eq_right (by decide : (2 : Fin 3) ≠ 0), List.append_nil]
  have hMap : (joint I.k I.l).map (stamp I) =
      (joint I.k I.l).map (ReducerEntropyQueries.contribution I.p (truncationBits I) true) := by
    apply List.map_congr_left
    intro q h
    simp only [stamp, (intervalKind_joint h).2]
  rw [hMap]
  exact ReducerEntropyQueries.joint_contribution_sum I.p (truncationBits I)

private theorem columns_exact (I : RationalTwoWayInput) :
    (((cutSetQueries I.k I.l).filter (fun q => sumIndex q = 1)).map (stamp I)).sum =
      finiteEntropyLower (truncationBits I) (rationalCol (uniformRationalJoint I.p)) := by
  simp only [cutSetQueries, List.filter_append, filterKind _ _ 1 0 (fun _ h => (intervalKind_joint h).1),
    filterKind _ _ 1 1 (fun _ h => (intervalKind_columns h).1),
    filterKind _ _ 1 2 (fun _ h => (intervalKind_rows h).1), ite_true,
    ite_eq_right (by decide : (0 : Fin 3) ≠ 1), ite_eq_right (by decide : (2 : Fin 3) ≠ 1), List.nil_append, List.append_nil]
  have hMap : (columns I.k I.l).map (stamp I) =
      (columns I.k I.l).map (ReducerEntropyQueries.contribution I.p (truncationBits I) false) := by
    apply List.map_congr_left
    intro q h
    simp only [stamp, (intervalKind_columns h).2]
  rw [hMap]
  exact ReducerEntropyQueries.columns_contribution_sum I.p (truncationBits I)

private theorem rows_exact (I : RationalTwoWayInput) :
    (((cutSetQueries I.k I.l).filter (fun q => sumIndex q = 2)).map (stamp I)).sum =
      finiteEntropyLower (truncationBits I) (rationalRow (uniformRationalJoint I.p)) := by
  simp only [cutSetQueries, List.filter_append, filterKind _ _ 2 0 (fun _ h => (intervalKind_joint h).1),
    filterKind _ _ 2 1 (fun _ h => (intervalKind_columns h).1),
    filterKind _ _ 2 2 (fun _ h => (intervalKind_rows h).1), ite_true,
    ite_eq_right (by decide : (0 : Fin 3) ≠ 2), ite_eq_right (by decide : (1 : Fin 3) ≠ 2), List.nil_append]
  have hMap : (rows I.k I.l).map (stamp I) =
      (rows I.k I.l).map (ReducerEntropyQueries.contribution I.p (truncationBits I) false) := by
    apply List.map_congr_left
    intro q h
    simp only [stamp, (intervalKind_rows h).2]
  rw [hMap]
  exact ReducerEntropyQueries.rows_contribution_sum I.p (truncationBits I)

variable {k l : ℕ}

/-- After the last logarithm, its common width register can hold the cut-set word. -/
def cutSetFinishFields : ReducerEntropyAccumulate.FinishField ↪ Register k l where
  toFun
    | .output => constant 5
    | .two => constant 2
    | .alphabetSize => constant 3
    | .joint => sum 0
    | .col => sum 1
    | .row => sum 2
  inj' := by intro a b h; cases a <;> cases b <;> cases h <;> rfl

def cutSetRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (Alphabet solver (Register k l)) :=
  (sourceTraversal solver (cutSetQueries k l)).followedBy
    (routine solver (ReducerEntropyAccumulate.finishCutSet cutSetFinishFields))

noncomputable def cutSetResult (I : RationalTwoWayInput) (s : RegisterState (Register I.k I.l)) :
    RegisterState (Register I.k I.l) :=
  sequenceResult (ReducerEntropyAccumulate.finishCutSet cutSetFinishFields)
    (sourceTraversalResult I (cutSetQueries I.k I.l) s)

/-- Compute the manuscript estimator's canonical cut-set word with a finite
timed routine for the fixed alphabets. Inputs include the measured-width
settings and the original binary-source probability words. -/
noncomputable def cutSetInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (s : RegisterState (Register I.k I.l)) {C : ℕ}
    (hk : 0 < I.k) (hl : 0 < I.l) (hγ : 0 < I.tolerance)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (loaded : SourceWords I s) (fit : BankFits C s) (zero : ∀ j, s.bank (sum j) = 0)
    (fresh : ∀ q ∈ cutSetQueries I.k I.l, ∀ f : RoundField, s.bank (localAt q (.inr (.inl f))) = 0) :
    let time := traversalBudget solver I.cutSetWordHeight (truncationBits I) (cutSetQueries I.k I.l) C
    (cutSetRoutine solver I.k I.l).Runs (memory solver s) (memory solver (cutSetResult I s))
      (time.1 + (4 * stepBudget solver (16 * (time.2 + 1)) + 1)) ×
    PLift (memory solver (cutSetResult I s) (slot (constant 5)) = encodeRational (cutSetApproximation I.tolerance I.p)) := by
  let queries := cutSetQueries I.k I.l
  let finish := sourceTraversalResult I queries s
  have run := traversalInTime solver I queries s hk hl hγ hP0 hP1 loaded fit (cutSetQueries_nodup _ _) fresh
  have checked := ReducerEntropyAccumulate.finishCutSetInTime solver cutSetFinishFields finish
    run.finalWidth.values run.finalWidth.held
  refine ⟨Routine.followedByInTime _ _ run.run checked, ⟨?_⟩⟩
  have hJ := run.accumulator 0
  have hC := run.accumulator 1
  have hR := run.accumulator 2
  change finish.bank (sum 0) = s.bank (sum 0) + _ at hJ
  change finish.bank (sum 1) = s.bank (sum 1) + _ at hC
  change finish.bank (sum 2) = s.bank (sum 2) + _ at hR
  rw [zero 0, zero_add, joint_exact] at hJ
  rw [zero 1, zero_add, columns_exact] at hC
  rw [zero 2, zero_add, rows_exact] at hR
  have h := ReducerEntropyAccumulate.finishCutSet_exact cutSetFinishFields I finish
    run.source.alphabetWord run.source.twoWord hJ hC hR
  rw [memory_slot]
  exact congrArg encodeRational h

theorem cutSetResult_fits (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (s : RegisterState (Register I.k I.l)) {C : ℕ}
    (hk : 0 < I.k) (hl : 0 < I.l) (hγ : 0 < I.tolerance)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (loaded : SourceWords I s) (fit : BankFits C s)
    (fresh : ∀ q ∈ cutSetQueries I.k I.l, ∀ f : RoundField, s.bank (localAt q (.inr (.inl f))) = 0) :
    let budget := traversalBudget solver I.cutSetWordHeight (truncationBits I) (cutSetQueries I.k I.l) C
    BankFits (16 * (budget.2 + 1)) (cutSetResult I s) := by
  have hRun := traversalInTime solver I (cutSetQueries I.k I.l) s hk hl hγ hP0 hP1 loaded fit
    (cutSetQueries_nodup _ _) fresh
  simpa only [cutSetResult, listHeight, ReducerEntropyAccumulate.finishCutSet_length,
    show (2 : ℕ) ^ 4 = 16 by decide] using
      (fixedList_bounds (ReducerEntropyAccumulate.finishCutSet cutSetFinishFields) _ hRun.finalWidth).2

theorem cutSetResult_other (I : RationalTwoWayInput) (s : RegisterState (Register I.k I.l)) {f : Register I.k I.l}
    (hOutput : f ≠ constant 5)
    (hQueries : ∀ q ∈ cutSetQueries I.k I.l, f ≠ sum (sumIndex q) ∧ ∀ g, f ≠ localAt q g) :
    (cutSetResult I s).bank f = s.bank f := by
  unfold cutSetResult
  rw [sequenceResult_other _ _ _ (by
    intro i hi
    simp only [ReducerEntropyAccumulate.finishCutSet, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> exact hOutput)]
  exact sourceTraversal_other I (cutSetQueries I.k I.l) s hQueries

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyLayout
