import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldDecoderFrames
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldProgram

/-! # Column decoding, the objective, and box arithmetic keep every non-scratch word -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank

open BernsteinFields

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n B : ℕ}

theorem column_preserves_outside_scratch (e : Register k l ↪ R) {s : RegisterState R}
    {c : Fin ((n + 1) ^ dimension k l)} (load : ColumnLoaded (columnView e) s c B)
    {r : R} (outside : r ∉ scratch e) : (columnResult (columnView e) s B).bank r = s.bank r := by
  apply BernsteinUnrankExecution.result_preserves_unwritten load r
  intro hm
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  rcases BernsteinUnrankExecution.writes_shape hf with ⟨w, hw, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact outside (workspace_mem_scratch e .column hw)
  · exact outside (columnResidual_mem_scratch e i)
  · exact outside (columnDigit_mem_scratch e i)

theorem objective_preserves_outside_scratch (e : Register k l ↪ R) {s : RegisterState R}
    {c : Fin ((n + 1) ^ dimension k l)} (load : ObjectiveLoaded (objectiveView e) s c B)
    {r : R} (outside : r ∉ scratch e) : (objectiveResult (objectiveView e) s B).bank r = s.bank r := by
  let a := objectiveView e
  by_cases used : r ∈ Set.range a.tensor
  · obtain ⟨field, rfl⟩ := used
    have retains := objective_retains_tensorInputs load
    rcases field with f | (⟨⟩ | (i | i))
    · by_cases isDegree : f = .degree
      · subst f
        exact retains.degree.trans load.degree.symm
      by_cases isOne : f = .one
      · subst f
        exact retains.one.trans load.one.symm
      have address : a.tensor (.inl f) = e (.tensor ⟨f, isDegree, isOne⟩) := by
        cases f <;> first | rfl | contradiction
      exfalso
      apply outside
      rw [address]
      exact tensor_mem_scratch e ⟨f, isDegree, isOne⟩
    · exact (outside (output_mem_scratch e)).elim
    · exact (retains.points i).trans (load.point i).symm
    · exact (outside (columnDigit_mem_scratch e i)).elim
  · unfold objectiveResult
    rw [installed_other _ _ _ used]
    exact column_preserves_outside_scratch e load.column outside

omit [DecidableEq R] [Fintype R] in
theorem boxCoefficient_preserves_outside_scratch (e : Register k l ↪ R) (s : RegisterState R)
    {r : R} (outside : r ∉ scratch e) : (boxCoefficientResult (boxView e) s).bank r = s.bank r := by
  by_cases used : r ∈ Set.range (boxView e)
  · obtain ⟨f, rfl⟩ := used
    apply boxCoefficient_retains
    · rintro rfl
      exact outside (output_mem_scratch e)
    · rintro rfl
      exact outside (box_mem_scratch e .rankDifference)
  · exact boxCoefficient_preservesOutside _ _ used

omit [DecidableEq R] [Fintype R] in
theorem boxRhs_preserves_outside_scratch (e : Register k l ↪ R) (s : RegisterState R)
    {r : R} (outside : r ∉ scratch e) : (boxRhsResult (boxView e) s).bank r = s.bank r := by
  by_cases used : r ∈ Set.range (boxView e)
  · obtain ⟨f, rfl⟩ := used
    apply boxRhs_retains
    rintro rfl
    exact outside (output_mem_scratch e)
  · exact boxRhs_preservesOutside _ _ used

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank
