import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldSetup
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowFrames

/-! # Shared core literals retained by flat and row decoding -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank

variable {k l : ℕ} {R : Type}

/-- The loaded constants, radix bases, and uniform point survive every decoder. -/
def Protected : Register k l → Prop
  | .persistent _ | .uniform _ => True
  | .workspace _ f => (Sum.inl f : BernsteinIndexExecution.IndexField) ∉ BernsteinIndexExecution.resetFields
  | _ => False

private theorem reset_shape {f : BernsteinIndexExecution.IndexField}
    (hf : f ∈ BernsteinIndexExecution.resetFields) : ∃ p : DyadicRounding.InputField, f = .inl p := by
  simp only [BernsteinIndexExecution.resetFields, List.mem_cons, List.mem_map] at hf
  rcases hf with rfl | ⟨p, _, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨p, rfl⟩

private theorem flat_write_unprotected (e : Register k l ↪ R) {r : Register k l}
    (h : e r ∈ (flatView e).writes) : ¬ Protected r := by
  change e r ∈ ([.flat .offset, .flat .stride, .flat .row, .flat .column, .flat .tag,
    .flat .columnOffset] : List (Register k l)).map e ++ _ at h
  rcases List.mem_append.mp h with hc | hw
  · obtain ⟨field, hfield, he⟩ := List.mem_map.mp hc
    have eq := e.injective he
    subst r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfield
    rcases hfield with (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact fun hp => hp
  · obtain ⟨f, hf, he⟩ := List.mem_map.mp hw
    obtain ⟨p, rfl⟩ := reset_shape hf
    have eq : (Register.workspace .flat p : Register k l) = r := e.injective he
    subst r
    exact fun hp => hp hf

private theorem rank_write_unprotected (e : Register k l ↪ R) {r : Register k l}
    (h : e r ∈ BernsteinRowRegisters.decoderWrites (rowView e).rank) : ¬ Protected r := by
  rcases List.mem_append.mp h with hc | hw
  · obtain ⟨field, hfield, he⟩ := List.mem_map.mp hc
    have address : ∃ slot : RowTemp, (rowView e).rank.row field = e (.row slot) := by
      simp only [BernsteinRowRegisters.decoderWriteCells, List.mem_cons, List.not_mem_nil, or_false] at hfield
      rcases hfield with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    obtain ⟨slot, hslot⟩ := address
    have eq : (Register.row slot : Register k l) = r := e.injective (hslot.symm.trans he)
    subst r
    exact fun hp => hp
  · obtain ⟨f, hf, he⟩ := List.mem_map.mp hw
    obtain ⟨p, rfl⟩ := reset_shape hf
    have eq : (Register.workspace .row p : Register k l) = r := e.injective he
    subst r
    exact fun hp => hp hf

private theorem simplex_write_unprotected (e : Register k l ↪ R) {r : Register k l}
    (h : e r ∈ (BernsteinUnrankExecution.writes (dimension k l)).map (rowView e).simplex) : ¬ Protected r := by
  obtain ⟨field, hfield, he⟩ := List.mem_map.mp h
  rcases BernsteinUnrankExecution.writes_shape hfield with (⟨p, hp, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
  · have eq : (Register.workspace .simplex p : Register k l) = r := e.injective he
    subst r
    exact fun h => h hp
  · have eq : (Register.simplexResidual i : Register k l) = r := e.injective he
    subst r
    exact fun hp => hp
  · have eq : (Register.simplexDigit i : Register k l) = r := e.injective he
    subst r
    exact fun hp => hp

private theorem direction_write_unprotected (e : Register k l ↪ R) (side : BernsteinRowContinuation.Side) {r : Register k l}
    (h : e r ∈ (BernsteinUnrankExecution.writes (side.dimension k l)).map ((rowView e).direction side)) : ¬ Protected r := by
  obtain ⟨field, hfield, he⟩ := List.mem_map.mp h
  have hd : side.dimension k l ≤ directionDimension k l := by
    cases side
    · exact le_max_left _ _
    · exact le_max_right _ _
  rcases BernsteinUnrankExecution.writes_shape hfield with (⟨p, hp, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
  · have eq : (Register.workspace .direction p : Register k l) = r := e.injective he
    subst r
    exact fun h => h hp
  · have eq : (Register.directionResidual (i.castLE hd) : Register k l) = r := e.injective he
    subst r
    exact fun hp => hp
  · have eq : (Register.directionDigit (i.castLE hd) : Register k l) = r := e.injective he
    subst r
    exact fun hp => hp

private theorem route_write_unprotected (e : Register k l ↪ R) {r : Register k l}
    (h : e r ∈ ([.plain, .left, .right] : List BernsteinRowContinuation.GuardCell).map (rowView e).routing) :
    ¬ Protected r := by
  obtain ⟨field, _, he⟩ := List.mem_map.mp h
  have address : ∃ i, (rowView e).routing field = e (.rowGuard i) := by
    cases field <;> exact ⟨_, rfl⟩
  obtain ⟨i, hi⟩ := address
  have eq : (Register.rowGuard i : Register k l) = r := e.injective (hi.symm.trans he)
  subst r
  exact fun hp => hp

private theorem validity_write_unprotected (e : Register k l ↪ R) {r : Register k l}
    (h : e r ∈ BernsteinRowValidity.writtenCells.map (rowView e).validity) : ¬ Protected r := by
  obtain ⟨field, hfield, he⟩ := List.mem_map.mp h
  have address : ∃ slot, (rowView e).validity field = e (.validation slot) := by
    simp only [BernsteinRowValidity.writtenCells, List.mem_cons, List.not_mem_nil, or_false] at hfield
    rcases hfield with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  obtain ⟨slot, hslot⟩ := address
  have eq : (Register.validation slot : Register k l) = r := e.injective (hslot.symm.trans he)
  subst r
  exact fun hp => hp

private theorem row_write_unprotected (e : Register k l ↪ R) {r : Register k l}
    (h : e r ∈ (rowView e).writes) : ¬ Protected r := by
  simp only [BernsteinRowContinuation.Layout.writes, List.mem_append, or_assoc] at h
  rcases h with h | h | h | h | h | h
  · exact rank_write_unprotected e h
  · exact route_write_unprotected e h
  · exact simplex_write_unprotected e h
  · exact direction_write_unprotected e .left h
  · exact direction_write_unprotected e .right h
  · exact validity_write_unprotected e h

variable [DecidableEq R] [Fintype R]

theorem flat_preserves_protected (e : Register k l ↪ R) {s : RegisterState R} {V ordinal B H : ℕ}
    (h : LPFlatField.Loaded (flatView e) s V ordinal B H) {r : Register k l} (hr : Protected r) :
    (LPFlatField.result (flatView e) s H).bank (e r) = s.bank (e r) :=
  LPFlatField.result_preserves_unwritten h (fun hm => flat_write_unprotected e hm hr)

theorem row_preserves_protected (e : Register k l ↪ R) {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : BernsteinRowContinuation.Loaded (rowView e) s n N J ordinal B H K) {r : Register k l} (hr : Protected r) :
    (BernsteinRowContinuation.result (rowView e) s H K).bank (e r) = s.bank (e r) :=
  BernsteinRowContinuation.result_preserves_unwritten h (fun hm => row_write_unprotected e hm hr)

omit [DecidableEq R] [Fintype R] in
private theorem protected_workspace_words (e : Register k l ↪ R) {s t : RegisterState R} {w : Workspace} {W : ℕ}
    (h : WorkspaceWords e w s W) (keep : ∀ r, Protected r → t.bank (e r) = s.bank (e r)) :
    WorkspaceWords e w t W := by
  have field (f : DyadicRounding.InputField)
      (hf : (Sum.inl f : BernsteinIndexExecution.IndexField) ∉ BernsteinIndexExecution.resetFields) :
      t.bank (workspace e w f) = s.bank (workspace e w f) :=
    keep (.workspace w f) hf
  exact ⟨(field _ (by decide)).trans h.height_eq, (field _ (by decide)).trans h.precision_eq,
    (field _ (by decide)).trans h.zero_eq, (field _ (by decide)).trans h.one_eq,
    (field _ (by decide)).trans h.two_eq⟩

theorem flat_preserves_workspace_words (e : Register k l ↪ R) {s : RegisterState R} {V ordinal B H W : ℕ}
    (h : LPFlatField.Loaded (flatView e) s V ordinal B H) {w : Workspace} (hw : WorkspaceWords e w s W) :
    WorkspaceWords e w (LPFlatField.result (flatView e) s H) W :=
  protected_workspace_words e hw (fun _ hp => flat_preserves_protected e h hp)

theorem row_preserves_workspace_words (e : Register k l ↪ R) {s : RegisterState R} {n N J ordinal B H K W : ℕ}
    (h : BernsteinRowContinuation.Loaded (rowView e) s n N J ordinal B H K)
    {w : Workspace} (hw : WorkspaceWords e w s W) :
    WorkspaceWords e w (BernsteinRowContinuation.result (rowView e) s H K) W :=
  protected_workspace_words e hw (fun _ hp => row_preserves_protected e h hp)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank
