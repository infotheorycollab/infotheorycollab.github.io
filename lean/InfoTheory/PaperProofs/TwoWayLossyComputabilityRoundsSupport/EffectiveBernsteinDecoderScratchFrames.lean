import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldFootprint
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowFrames

/-! # Both decoder write sets fit the shared matrix scratch reset -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank

variable {k l : ℕ} {R : Type}

/-- Quotient-reset addresses are all in the dyadic workspace of the view. -/
private theorem index_reset_shape {f : BernsteinIndexExecution.IndexField}
    (hf : f ∈ BernsteinIndexExecution.resetFields) : ∃ p : DyadicRounding.InputField, f = .inl p := by
  simp only [BernsteinIndexExecution.resetFields, List.mem_cons, List.mem_map] at hf
  rcases hf with rfl | ⟨p, _, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨p, rfl⟩

theorem flat_writes_mem_scratch (e : Register k l ↪ R) {r : R}
    (hr : r ∈ (flatView e).writes) : r ∈ scratch e := by
  change r ∈ ([.flat .offset, .flat .stride, .flat .row, .flat .column, .flat .tag,
    .flat .columnOffset] : List (Register k l)).map e ++ _ at hr
  rcases List.mem_append.mp hr with hc | hw
  · obtain ⟨field, hfield, rfl⟩ := List.mem_map.mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfield
    rcases hfield with (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact flat_mem_scratch e _
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hw
    obtain ⟨p, rfl⟩ := index_reset_shape hf
    exact workspace_mem_scratch e .flat hf

private theorem rank_writes_mem_scratch (e : Register k l ↪ R) {r : R}
    (hr : r ∈ BernsteinRowRegisters.decoderWrites (rowView e).rank) : r ∈ scratch e := by
  rcases List.mem_append.mp hr with hc | hw
  · obtain ⟨field, hfield, rfl⟩ := List.mem_map.mp hc
    simp only [BernsteinRowRegisters.decoderWriteCells, List.mem_cons, List.not_mem_nil, or_false] at hfield
    rcases hfield with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact row_mem_scratch e _
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hw
    obtain ⟨p, rfl⟩ := index_reset_shape hf
    exact workspace_mem_scratch e .row hf

private theorem unrank_writes_mem_scratch (e : Register k l ↪ R) {d : ℕ} (a : BernsteinUnrankExecution.Field d ↪ R)
    (reset : ∀ f : DyadicRounding.InputField,
      (Sum.inl f : BernsteinIndexExecution.IndexField) ∈ BernsteinIndexExecution.resetFields → a (.inl f) ∈ scratch e)
    (residue : ∀ i : Fin d, a (BernsteinUnrankExecution.residual i.succ) ∈ scratch e)
    (digit : ∀ i : Fin d, a (BernsteinUnrankExecution.digit i) ∈ scratch e)
    {r : R} (hr : r ∈ (BernsteinUnrankExecution.writes d).map a) : r ∈ scratch e := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
  rcases BernsteinUnrankExecution.writes_shape hf with (⟨p, hp, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact reset p hp
  · exact residue i
  · exact digit i

private theorem simplex_writes_mem_scratch (e : Register k l ↪ R) {r : R}
    (hr : r ∈ (BernsteinUnrankExecution.writes (dimension k l)).map (rowView e).simplex) : r ∈ scratch e :=
  unrank_writes_mem_scratch e (rowView e).simplex (fun _ hf => workspace_mem_scratch e .simplex hf)
    (fun i => simplexResidual_mem_scratch e i) (fun i => simplexDigit_mem_scratch e i) hr

private theorem direction_writes_mem_scratch (e : Register k l ↪ R) (side : BernsteinRowContinuation.Side) {r : R}
    (hr : r ∈ (BernsteinUnrankExecution.writes (side.dimension k l)).map ((rowView e).direction side)) : r ∈ scratch e := by
  have dimLE : side.dimension k l ≤ directionDimension k l := by
    cases side
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact unrank_writes_mem_scratch e ((rowView e).direction side) (fun _ hf => workspace_mem_scratch e .direction hf)
    (fun i => directionResidual_mem_scratch e (i.castLE dimLE))
    (fun i => directionDigit_mem_scratch e (i.castLE dimLE)) hr

private theorem route_writes_mem_scratch (e : Register k l ↪ R) {r : R}
    (hr : r ∈ ([.plain, .left, .right] : List BernsteinRowContinuation.GuardCell).map (rowView e).routing) :
    r ∈ scratch e := by
  obtain ⟨field, _, rfl⟩ := List.mem_map.mp hr
  cases field <;> exact rowGuard_mem_scratch e _

private theorem validity_writes_mem_scratch (e : Register k l ↪ R) {r : R}
    (hr : r ∈ BernsteinRowValidity.writtenCells.map (rowView e).validity) : r ∈ scratch e := by
  obtain ⟨field, hfield, rfl⟩ := List.mem_map.mp hr
  simp only [BernsteinRowValidity.writtenCells, List.mem_cons, List.not_mem_nil, or_false] at hfield
  rcases hfield with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact validation_mem_scratch e _

theorem row_writes_mem_scratch (e : Register k l ↪ R) {r : R} (hr : r ∈ (rowView e).writes) : r ∈ scratch e := by
  simp only [BernsteinRowContinuation.Layout.writes, List.mem_append, or_assoc] at hr
  rcases hr with hr | hr | hr | hr | hr | hr
  · exact rank_writes_mem_scratch e hr
  · exact route_writes_mem_scratch e hr
  · exact simplex_writes_mem_scratch e hr
  · exact direction_writes_mem_scratch e .left hr
  · exact direction_writes_mem_scratch e .right hr
  · exact validity_writes_mem_scratch e hr

variable [DecidableEq R] [Fintype R]

theorem flat_preserves_outside_scratch (e : Register k l ↪ R) {s : RegisterState R} {V ordinal B H : ℕ}
    (h : LPFlatField.Loaded (flatView e) s V ordinal B H) {r : R} (hr : r ∉ scratch e) :
    (LPFlatField.result (flatView e) s H).bank r = s.bank r :=
  LPFlatField.result_preserves_unwritten h (fun hm => hr (flat_writes_mem_scratch e hm))

theorem row_preserves_outside_scratch (e : Register k l ↪ R) {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : BernsteinRowContinuation.Loaded (rowView e) s n N J ordinal B H K) {r : R} (hr : r ∉ scratch e) :
    (BernsteinRowContinuation.result (rowView e) s H K).bank r = s.bank r :=
  BernsteinRowContinuation.result_preserves_unwritten h (fun hm => hr (row_writes_mem_scratch e hm))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank
