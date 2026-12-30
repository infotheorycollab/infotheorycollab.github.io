import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldRowView

/-! # Scratch footprint and preserved source slots of the shared field bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank

variable {k l : ℕ} {R Extra : Type}

abbrev workspaceHeight (e : Register k l ↪ R) (owner : Workspace) : R := workspace e owner DyadicRounding.heightField
abbrev workspacePrecision (e : Register k l ↪ R) (owner : Workspace) : R := workspace e owner DyadicRounding.precisionField
abbrev workspaceZero (e : Register k l ↪ R) (owner : Workspace) : R := workspace e owner (.inl (.inl .zero))
abbrev workspaceOne (e : Register k l ↪ R) (owner : Workspace) : R := workspace e owner (.inl (.inl .one))
abbrev workspaceTwo (e : Register k l ↪ R) (owner : Workspace) : R := workspace e owner (.inl (.inl .two))

private def workSlot (owner : Workspace) : BernsteinIndexExecution.IndexField → Option (Register k l)
  | .inl f => some (.workspace owner f)
  | .inr _ => none

private def workspaceScratch (k l : ℕ) (owner : Workspace) : List (Register k l) :=
  BernsteinIndexExecution.resetFields.filterMap (workSlot owner)

private theorem workspaceScratch_shape {r : Register k l} {owner : Workspace}
    (h : r ∈ workspaceScratch k l owner) :
    ∃ f : DyadicRounding.InputField, (Sum.inl f : BernsteinIndexExecution.IndexField) ∈ BernsteinIndexExecution.resetFields ∧
      r = .workspace owner f := by
  obtain ⟨f | i, hf, he⟩ := List.mem_filterMap.mp h
  · exact ⟨f, hf, (Option.some.inj he).symm⟩
  · cases he

private def tensorScratch : List TensorTemp :=
  [⟨.index, by decide⟩, ⟨.complementIndex, by decide⟩, ⟨.point, by decide⟩, ⟨.complementPoint, by decide⟩,
   ⟨.counter, by decide⟩, ⟨.base, by decide⟩, ⟨.accumulator, by decide⟩, ⟨.degreeFactorial, by decide⟩,
   ⟨.indexFactorial, by decide⟩, ⟨.complementFactorial, by decide⟩, ⟨.leftPower, by decide⟩,
   ⟨.rightPower, by decide⟩, ⟨.denominator, by decide⟩, ⟨.binomial, by decide⟩, ⟨.coefficient, by decide⟩]

private def localScratch (k l : ℕ) : List (Register k l) :=
  ([.offset, .stride, .row, .column, .tag, .columnOffset, .reverseOffset] : List FlatTemp).map Register.flat ++
  ([.offset, .dividend, .divisor, .quotient, .remainder, .tag, .directionRank, .leftOffset, .rightOffset] : List RowTemp).map Register.row ++
  ([.maxDigit, .leftTotal, .rightTotal, .factor, .product, .leftSlack, .rightSlack, .verdict] : List ValidationTemp).map Register.validation ++
  (List.finRange 4).map Register.dispatchGuard ++ (List.finRange 3).map Register.rowGuard ++
  (List.finRange (dimension k l)).flatMap
    (fun i => [.simplexResidual i, .simplexDigit i, .columnResidual i, .columnDigit i]) ++
  (List.finRange (directionDimension k l)).flatMap (fun i => [.directionResidual i, .directionDigit i]) ++
  tensorScratch.map Register.tensor ++
  ([.rankDifference, .reward, .joint, .columnEntropy, .rowEntropy, .loss₁, .loss₂, .productWork] : List BoxTemp).map Register.box ++
  [.output]

private def scratchCore (k l : ℕ) : List (Register k l) :=
  ([.flat, .row, .simplex, .direction, .column] : List Workspace).flatMap (workspaceScratch k l) ++ localScratch k l

/-- Concrete scratch slots, including the current field output and dispatch guards. -/
def scratch (e : Register k l ↪ R) : List R := (scratchCore k l).map e

private theorem local_mem_scratch (e : Register k l ↪ R) {r : Register k l}
    (h : r ∈ localScratch k l) : e r ∈ scratch e :=
  List.mem_map.mpr ⟨r, List.mem_append_right _ h, rfl⟩

/-- Every cell cleared by a quotient workspace reset belongs to the field reset list. -/
theorem workspace_mem_scratch (e : Register k l ↪ R) (w : Workspace) {f : DyadicRounding.InputField}
    (hf : (Sum.inl f : BernsteinIndexExecution.IndexField) ∈ BernsteinIndexExecution.resetFields) :
    workspace e w f ∈ scratch e := by
  have owner : w ∈ ([.flat, .row, .simplex, .direction, .column] : List Workspace) := by
    cases w <;> decide
  have localMem : (Register.workspace w f : Register k l) ∈ workspaceScratch k l w :=
    List.mem_filterMap.mpr ⟨.inl f, hf, rfl⟩
  exact List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨w, owner, localMem⟩), rfl⟩

theorem flat_mem_scratch (e : Register k l ↪ R) (r : FlatTemp) : e (.flat r) ∈ scratch e := by
  apply local_mem_scratch
  cases r <;> simp [localScratch]

theorem row_mem_scratch (e : Register k l ↪ R) (r : RowTemp) : e (.row r) ∈ scratch e := by
  apply local_mem_scratch
  cases r <;> simp [localScratch]

theorem validation_mem_scratch (e : Register k l ↪ R) (r : ValidationTemp) : e (.validation r) ∈ scratch e := by
  apply local_mem_scratch
  cases r <;> simp [localScratch]

theorem dispatchGuard_mem_scratch (e : Register k l ↪ R) (i : Fin 4) : e (.dispatchGuard i) ∈ scratch e := by
  apply local_mem_scratch
  simp [localScratch, List.mem_map]

theorem rowGuard_mem_scratch (e : Register k l ↪ R) (i : Fin 3) : e (.rowGuard i) ∈ scratch e := by
  apply local_mem_scratch
  simp [localScratch, List.mem_map]

theorem simplexResidual_mem_scratch (e : Register k l ↪ R) (i : Fin (dimension k l)) :
    e (.simplexResidual i) ∈ scratch e := by
  apply local_mem_scratch
  simp [localScratch, List.mem_flatMap]

theorem simplexDigit_mem_scratch (e : Register k l ↪ R) (i : Fin (dimension k l)) :
    e (.simplexDigit i) ∈ scratch e := by
  apply local_mem_scratch
  simp [localScratch, List.mem_flatMap]

theorem directionResidual_mem_scratch (e : Register k l ↪ R) (i : Fin (directionDimension k l)) :
    e (.directionResidual i) ∈ scratch e := by
  apply local_mem_scratch
  simp [localScratch, List.mem_flatMap]

theorem directionDigit_mem_scratch (e : Register k l ↪ R) (i : Fin (directionDimension k l)) :
    e (.directionDigit i) ∈ scratch e := by
  apply local_mem_scratch
  simp [localScratch, List.mem_flatMap]

theorem columnResidual_mem_scratch (e : Register k l ↪ R) (i : Fin (dimension k l)) :
    e (.columnResidual i) ∈ scratch e := by
  apply local_mem_scratch
  simp [localScratch, List.mem_flatMap]

theorem columnDigit_mem_scratch (e : Register k l ↪ R) (i : Fin (dimension k l)) :
    e (.columnDigit i) ∈ scratch e := by
  apply local_mem_scratch
  simp [localScratch, List.mem_flatMap]

theorem tensor_mem_scratch (e : Register k l ↪ R) (r : TensorTemp) : e (.tensor r) ∈ scratch e := by
  apply local_mem_scratch
  obtain ⟨r, hr⟩ := r
  cases r <;> simp_all [localScratch, tensorScratch]
  all_goals first | exact hr.1 rfl | exact hr.2 rfl

theorem box_mem_scratch (e : Register k l ↪ R) (r : BoxTemp) : e (.box r) ∈ scratch e := by
  apply local_mem_scratch
  cases r <;> simp [localScratch]

private theorem localScratch_not_persistent (p : Persistent) :
    (Register.persistent p : Register k l) ∉ localScratch k l := by
  simp [localScratch, List.mem_flatMap, List.mem_map]

private theorem localScratch_not_uniform (i : Fin (dimension k l)) :
    Register.uniform i ∉ localScratch k l := by
  simp [localScratch, List.mem_flatMap, List.mem_map]

private theorem localScratch_not_workspace (owner : Workspace) (f : DyadicRounding.InputField) :
    (Register.workspace owner f : Register k l) ∉ localScratch k l := by
  simp [localScratch, List.mem_flatMap, List.mem_map]

theorem persistent_outside_scratch (e : Register k l ↪ R) (p : Persistent) : persistent e p ∉ scratch e := by
  intro h
  obtain ⟨r, hr, he⟩ := List.mem_map.mp h
  have hEq : r = .persistent p := e.injective he
  subst r
  rcases List.mem_append.mp hr with hWork | hLocal
  · obtain ⟨owner, _, ho⟩ := List.mem_flatMap.mp hWork
    obtain ⟨f, _, hf⟩ := workspaceScratch_shape ho
    cases hf
  · exact localScratch_not_persistent p hLocal

theorem uniform_outside_scratch (e : Register k l ↪ R) (i : Fin (dimension k l)) : uniform e i ∉ scratch e := by
  intro h
  obtain ⟨r, hr, he⟩ := List.mem_map.mp h
  have hEq : r = .uniform i := e.injective he
  subst r
  rcases List.mem_append.mp hr with hWork | hLocal
  · obtain ⟨owner, _, ho⟩ := List.mem_flatMap.mp hWork
    obtain ⟨f, _, hf⟩ := workspaceScratch_shape ho
    cases hf
  · exact localScratch_not_uniform i hLocal

theorem workspace_outside_scratch (e : Register k l ↪ R) (owner : Workspace) {f : DyadicRounding.InputField}
    (hf : (Sum.inl f : BernsteinIndexExecution.IndexField) ∉ BernsteinIndexExecution.resetFields) :
    workspace e owner f ∉ scratch e := by
  intro h
  obtain ⟨r, hr, he⟩ := List.mem_map.mp h
  have hEq : r = .workspace owner f := e.injective he
  subst r
  rcases List.mem_append.mp hr with hWork | hLocal
  · obtain ⟨other, _, hw⟩ := List.mem_flatMap.mp hWork
    obtain ⟨g, hg, hEq⟩ := workspaceScratch_shape hw
    exact hf ((Register.workspace.inj hEq).2.symm ▸ hg)
  · exact localScratch_not_workspace owner f hLocal

@[simp] theorem workspaceHeight_outside_scratch (e : Register k l ↪ R) (w : Workspace) :
    workspaceHeight e w ∉ scratch e := workspace_outside_scratch e w (by decide)

@[simp] theorem workspacePrecision_outside_scratch (e : Register k l ↪ R) (w : Workspace) :
    workspacePrecision e w ∉ scratch e := workspace_outside_scratch e w (by decide)

@[simp] theorem workspaceZero_outside_scratch (e : Register k l ↪ R) (w : Workspace) :
    workspaceZero e w ∉ scratch e := workspace_outside_scratch e w (by decide)

@[simp] theorem workspaceOne_outside_scratch (e : Register k l ↪ R) (w : Workspace) :
    workspaceOne e w ∉ scratch e := workspace_outside_scratch e w (by decide)

@[simp] theorem workspaceTwo_outside_scratch (e : Register k l ↪ R) (w : Workspace) :
    workspaceTwo e w ∉ scratch e := workspace_outside_scratch e w (by decide)

theorem extra_outside_scratch (r : Extra) : extra k l Extra r ∉ scratch (pad k l Extra) := by
  intro h
  obtain ⟨i, _, hi⟩ := List.mem_map.mp h
  exact Sum.inl_ne_inr hi

theorem output_mem_scratch (e : Register k l ↪ R) : output e ∈ scratch e :=
  List.mem_map.mpr ⟨Register.output, by simp [scratchCore, localScratch], rfl⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank
