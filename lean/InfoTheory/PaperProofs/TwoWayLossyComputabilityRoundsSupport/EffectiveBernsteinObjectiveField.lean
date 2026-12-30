import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinColumnField
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTensorFrames

/-! # A timed objective field from its decoded column rank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFields

variable {R : Type} {d k l : ℕ}

/-- The tensor routine consumes the column digits in their unrank output slots. -/
structure ObjectiveLayout (d : ℕ) (R : Type) where
  column : ColumnView d R
  tensor : BernsteinTensorWeight.Register d ↪ R
  shared_digit : ∀ i, tensor (BernsteinTensorWeight.columnDigit i) = columnDigit column i
  degree_other : tensor (.inl .degree) ∉ Set.range column
  one_other : tensor (.inl .one) ∉ Set.range column
  point_other : ∀ i, tensor (BernsteinTensorWeight.coordinate i) ∉ Set.range column
  rank_other : columnRank column ∉ Set.range tensor

abbrev ObjectiveLayout.output (L : ObjectiveLayout d R) : R := L.tensor BernsteinTensorWeight.product

variable [DecidableEq R] [Fintype R]

/-- The uniform coordinates and the tensor degree are persistent canonical input words. -/
structure ObjectiveLoaded (L : ObjectiveLayout ((k - 1) + (l - 1)) R) (s : RegisterState R)
    {n : ℕ} (c : Fin ((n + 1) ^ ((k - 1) + (l - 1)))) (B : ℕ) : Prop where
  column : ColumnLoaded L.column s c B
  degree : s.bank (L.tensor (.inl .degree)) = (n : ℚ)
  one : s.bank (L.tensor (.inl .one)) = 1
  point : ∀ i, s.bank (L.tensor (BernsteinTensorWeight.coordinate i)) = bernsteinUniformPoint k l i

private def initObjective (d : ℕ) : List (Instruction (BernsteinTensorWeight.Register d)) :=
  [⟨.mul, .inl .one, .inl .one, BernsteinTensorWeight.product⟩]

private theorem init_other (s : RegisterState (BernsteinTensorWeight.Register d))
    {r : BernsteinTensorWeight.Register d} (h : r ≠ BernsteinTensorWeight.product) :
    (sequenceResult (initObjective d) s).bank r = s.bank r := by
  simp [initObjective, sequenceResult_bank, Instruction.execute, h]

private theorem init_product (s : RegisterState (BernsteinTensorWeight.Register d)) (h : s.bank (.inl .one) = 1) :
    (sequenceResult (initObjective d) s).bank BernsteinTensorWeight.product = 1 := by
  simp [initObjective, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, h]

private def tensorInput (L : ObjectiveLayout d R) (s : RegisterState R) (B : ℕ) :
    RegisterState (BernsteinTensorWeight.Register d) :=
  sequenceResult (initObjective d) (readView L.tensor (columnResult L.column s B))

private theorem tensorInput_exact {L : ObjectiveLayout ((k - 1) + (l - 1)) R} {s : RegisterState R}
    {n B : ℕ} {c : Fin ((n + 1) ^ ((k - 1) + (l - 1)))} (h : ObjectiveLoaded L s c B) :
    BernsteinTensorWeight.InputFits (tensorInput L s B) (finFunctionFinEquiv.symm c) (bernsteinUniformPoint k l) ∧
      (tensorInput L s B).bank BernsteinTensorWeight.product = 1 := by
  let next := columnResult L.column s B
  let input := readView L.tensor next
  have hDegree : input.bank (.inl .degree) = (n : ℚ) :=
    (column_preservesOutside h.column L.degree_other).trans h.degree
  have hOne : input.bank (.inl .one) = 1 := (column_preservesOutside h.column L.one_other).trans h.one
  have hPoint (i : Fin ((k - 1) + (l - 1))) : input.bank (BernsteinTensorWeight.coordinate i) = bernsteinUniformPoint k l i :=
    (column_preservesOutside h.column (L.point_other i)).trans (h.point i)
  have hDigit (i : Fin ((k - 1) + (l - 1))) : input.bank (BernsteinTensorWeight.columnDigit i) =
      ((finFunctionFinEquiv.symm c i).val : ℚ) := by
    change next.bank (L.tensor (BernsteinTensorWeight.columnDigit i)) = _
    rw [L.shared_digit]
    exact column_value h.column i
  exact ⟨⟨(init_other input Sum.inl_ne_inr).trans hDegree, (init_other input Sum.inl_ne_inr).trans hOne,
    fun i => (init_other input (fun he => Sum.inr_ne_inl (Sum.inr.inj he))).trans (hDigit i),
    fun i => (init_other input (fun he => Sum.inr_ne_inl (Sum.inr.inj he))).trans (hPoint i)⟩,
    init_product input hOne⟩

private def tensorRoutine (solver : KhachiyanBinarySolver) (d : ℕ) : Routine (Alphabet solver (BernsteinTensorWeight.Register d)) :=
  (routine solver (initObjective d)).followedBy (BernsteinTensorWeight.signedRoutine solver false)

private def tensorResult (L : ObjectiveLayout d R) (s : RegisterState R) (B : ℕ) :
    RegisterState (BernsteinTensorWeight.Register d) :=
  BernsteinTensorWeight.signedResult false (tensorInput L s B)

noncomputable def objectiveResult (L : ObjectiveLayout d R) (s : RegisterState R) (B : ℕ) : RegisterState R :=
  installed L.tensor (columnResult L.column s B).bank (tensorResult L s B)

def objectiveRoutine (solver : KhachiyanBinarySolver) (L : ObjectiveLayout d R) : Routine (Alphabet solver R) :=
  (columnRoutine solver L.column).followedBy
    (RoutineTapeEmbedding.routine (registerWiring solver L.tensor) (tensorRoutine solver d))

def objectiveTime (solver : KhachiyanBinarySolver) (d n B : ℕ) : ℕ :=
  BernsteinUnrankExecution.budget solver d B +
    ((stepBudget solver (listHeight 1 B) + 1) + BernsteinTensorWeight.signedTime solver d n (listHeight 1 B) false)

def objectiveWidth (d n B : ℕ) : ℕ := B + BernsteinTensorWeight.signedWidth d n (listHeight 1 B) false

private theorem tensorInput_fits {L : ObjectiveLayout ((k - 1) + (l - 1)) R} {s : RegisterState R}
    {n B : ℕ} {c : Fin ((n + 1) ^ ((k - 1) + (l - 1)))} (h : ObjectiveLoaded L s c B) :
    BankFits (listHeight 1 B) (tensorInput L s B) :=
  (fixedList_bounds (initObjective _) _ (readView_fits L.tensor (column_fits h.column))).2

/-- The decoded column's objective coefficient is evaluated using its shared unrank output. -/
noncomputable def objectiveInTime (solver : KhachiyanBinarySolver) (L : ObjectiveLayout ((k - 1) + (l - 1)) R)
    (s : RegisterState R) {n B : ℕ} {c : Fin ((n + 1) ^ ((k - 1) + (l - 1)))} (h : ObjectiveLoaded L s c B) :
    (objectiveRoutine solver L).Runs (memory solver s) (memory solver (objectiveResult L s B))
      (objectiveTime solver ((k - 1) + (l - 1)) n B) := by
  let next := columnResult L.column s B
  let input := readView L.tensor next
  have prep : (routine solver (initObjective ((k - 1) + (l - 1)))).Runs (memory solver input)
      (memory solver (tensorInput L s B)) (stepBudget solver (listHeight 1 B) + 1) := by
    simpa [initObjective, tensorInput, input, next] using
      runWithDecider (second := BernsteinTensorWeight.tensorStackDecidableEq solver _)
        (fixedListInTime solver (initObjective ((k - 1) + (l - 1))) input (readView_fits L.tensor (column_fits h.column)))
  have run := BernsteinTensorWeight.signedInTime solver false (tensorInput L s B) (finFunctionFinEquiv.symm c)
    (bernsteinUniformPoint k l) (tensorInput_exact h).1 (tensorInput_fits h)
  exact Routine.followedByInTime _ _ (columnInTime solver L.column s h.column)
    (viewInTime solver L.tensor (tensorRoutine solver _) next (Routine.followedByInTime _ _ prep run))

theorem objective_fits (solver : KhachiyanBinarySolver) {L : ObjectiveLayout ((k - 1) + (l - 1)) R}
    {s : RegisterState R} {n B : ℕ} {c : Fin ((n + 1) ^ ((k - 1) + (l - 1)))} (h : ObjectiveLoaded L s c B) :
    BankFits (objectiveWidth ((k - 1) + (l - 1)) n B) (objectiveResult L s B) := by
  have hw := BernsteinTensorWeight.signedFits solver false (tensorInput L s B) (finFunctionFinEquiv.symm c)
    (bernsteinUniformPoint k l) (tensorInput_exact h).1 (tensorInput_fits h)
  exact installed_fits L.tensor ((column_fits h.column).mono (Nat.le_add_right _ _))
    (hw.mono (Nat.le_add_left _ _))

theorem objective_exact {L : ObjectiveLayout ((k - 1) + (l - 1)) R} {s : RegisterState R} {n N J B : ℕ}
    {c : Fin ((n + 1) ^ ((k - 1) + (l - 1)))} (h : ObjectiveLoaded L s c B) (hn : 2 ≤ n) (M ε : ℚ)
    (F : BernsteinSimplexNumerators k l N → ℚ) :
    (objectiveResult L s B).bank L.output = (mkRationalBernsteinLP k l n N J hn M ε F).toEncoded.objective c := by
  rw [objectiveResult, ObjectiveLayout.output, installed_at]
  exact BernsteinTensorWeight.objective_exact (J := J) hn M ε F (tensorInput L s B) (finFunctionFinEquiv.symm c)
    (tensorInput_exact h).1 (tensorInput_exact h).2

/-- The result still contains the fixed uniform point, degree, and exact unranked digits. -/
theorem objective_retains_tensorInputs {L : ObjectiveLayout ((k - 1) + (l - 1)) R} {s : RegisterState R}
    {n B : ℕ} {c : Fin ((n + 1) ^ ((k - 1) + (l - 1)))} (h : ObjectiveLoaded L s c B) :
    BernsteinTensorWeight.InputFits (readView L.tensor (objectiveResult L s B))
      (finFunctionFinEquiv.symm c) (bernsteinUniformPoint k l) := by
  have ht : BernsteinTensorWeight.InputFits (tensorResult L s B) (finFunctionFinEquiv.symm c)
      (bernsteinUniformPoint k l) := BernsteinTensorWeight.signedRetainsInputs false _ (tensorInput_exact h).1
  have keep (r : BernsteinTensorWeight.Register ((k - 1) + (l - 1))) :
      (readView L.tensor (objectiveResult L s B)).bank r = (tensorResult L s B).bank r := installed_at _ _ _ _
  exact ⟨(keep _).trans ht.degree, (keep _).trans ht.one,
    fun i => (keep _).trans (ht.columns i), fun i => (keep _).trans (ht.points i)⟩

theorem objective_preservesOutside {L : ObjectiveLayout ((k - 1) + (l - 1)) R} {s : RegisterState R} {n B : ℕ}
    {c : Fin ((n + 1) ^ ((k - 1) + (l - 1)))} (h : ObjectiveLoaded L s c B) {r : R}
    (hc : r ∉ Set.range L.column) (ht : r ∉ Set.range L.tensor) : (objectiveResult L s B).bank r = s.bank r :=
  (installed_other L.tensor _ _ ht).trans (column_preservesOutside h.column hc)

theorem objective_retains_column {L : ObjectiveLayout ((k - 1) + (l - 1)) R} {s : RegisterState R} {n B : ℕ}
    {c : Fin ((n + 1) ^ ((k - 1) + (l - 1)))} (h : ObjectiveLoaded L s c B) :
    (objectiveResult L s B).bank (columnRank L.column) = (c.val : ℚ) :=
  (installed_other L.tensor _ _ L.rank_other).trans (BernsteinUnrankExecution.result_rank h.column)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFields
