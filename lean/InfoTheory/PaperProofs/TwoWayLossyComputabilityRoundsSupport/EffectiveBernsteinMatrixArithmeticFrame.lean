import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCoreArithmeticFrames
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldDispatchFrame
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalSetupFrame

/-! # Every arithmetic field preserves the non-scratch register bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (Register dimension persistent output rowView columnView boxView guardedRow)
open BernsteinFields
open BernsteinRowContinuation (Side)

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J : ℕ}

omit [DecidableEq R] [Fintype R] in
private theorem simplexScratchAt (e : Bank k l ↪ R) (i : Fin (dimension k l)) :
    e (.inr (.inr (.inr i))) ∈ scratch e := by
  unfold scratch
  exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private theorem simplexBranch_frame (e : Bank k l ↪ R) (s : RegisterState R)
    (c : Column k l n) (point : BernsteinSimplexNumerators k l N)
    (load : CoefficientInputs e s c (.inr (point, .inl ()) : BernsteinLPRow k l n N J)) {r : R}
    (outside : r ∉ scratch e) :
    (BernsteinFieldBank.simplexCoefficientResult (simplex e) s).bank r = s.bank r := by
  let view := BernsteinFieldBank.simplexView (simplex e)
  have stable := BernsteinFieldBank.simplexCoefficient_preservesConstants (simplex e) s point
    (finFunctionFinEquiv.symm c) (load.simplex point (.inl ()) rfl) load.grid load.columns load.degree load.one
  by_cases used : r ∈ Set.range view
  · obtain ⟨f, rfl⟩ := used
    rcases f with (f | (⟨⟩ | (i | i))) | (i | ⟨⟩)
    · by_cases isDegree : f = .degree
      · subst f
        exact stable.2.1
      by_cases isOne : f = .one
      · subst f
        exact stable.2.2
      have address : view (.inl (.inl f)) = core e (.tensor ⟨f, isDegree, isOne⟩) := by
        cases f <;> first | rfl | contradiction
      exfalso
      apply outside
      rw [address]
      exact core_mem_scratch e (BernsteinFieldBank.tensor_mem_scratch _ _)
    · exact (outside (core_mem_scratch e (BernsteinFieldBank.output_mem_scratch _))).elim
    · exact (outside (simplexScratchAt e i)).elim
    · exact (outside (core_mem_scratch e (BernsteinFieldBank.columnDigit_mem_scratch _ i))).elim
    · exact (outside (core_mem_scratch e (BernsteinFieldBank.simplexDigit_mem_scratch _ i))).elim
    · exact stable.1
  · exact BernsteinFieldBank.simplexCoefficient_preservesOutside (simplex e) s r used

private theorem curvatureBranch_frame (e : Bank k l ↪ R) (side : Side) (s : RegisterState R)
    (c : Column k l n) (point : BernsteinSimplexNumerators k l N)
    (direction : BernsteinDirectionNumerators (side.dimension k l) J)
    (load : BernsteinCurvatureCoordinates.Inputs (BernsteinCurvatureBank.view (curvature e) side) s
      (finFunctionFinEquiv.symm c) point direction) {r : R} (outside : r ∉ scratch e) :
    (BernsteinCurvatureCoordinates.result (BernsteinCurvatureBank.view (curvature e) side)
      (BernsteinCurvatureBank.injection side) (finFunctionFinEquiv.symm c) s).bank r = s.bank r := by
  by_cases used : r ∈ Set.range (curvature e)
  · obtain ⟨f | f, rfl⟩ := used
    · exact BernsteinCurvatureBank.result_preservesCore (curvature e) side load f (fun h => by
        subst f
        exact outside (core_mem_scratch e (BernsteinFieldBank.output_mem_scratch _)))
    · have h : curvature e (.inr f) ∈ BernsteinCurvatureBank.scratch (curvature e) :=
        (BernsteinCurvatureBank.mem_scratch _ _).mpr ⟨f, rfl⟩
      exact (outside (by
        unfold scratch
        exact List.mem_append_left _ (List.mem_append_right _ h))).elim
  · exact BernsteinCurvatureBank.result_preservesOutside (curvature e) side s _ r (fun f eq => used ⟨f, eq.symm⟩)

theorem coefficientBranch_frame (e : Bank k l ↪ R) (s : RegisterState R) (c : Column k l n)
    (row : BernsteinLPRow k l n N J) (load : CoefficientInputs e s c row)
    {r : R} (outside : r ∉ scratch e) :
    (coefficientResult e (finFunctionFinEquiv.symm c) s row).bank r = s.bank r := by
  rcases row with box | ⟨point, ⟨⟩ | (v | v)⟩
  · exact BernsteinFieldBank.boxCoefficient_preserves_outside_scratch (core e) s
      (fun h => outside (core_mem_scratch e h))
  · exact simplexBranch_frame e s c point load outside
  · exact curvatureBranch_frame e .left s c point v (load.curvature .left point v rfl) outside
  · exact curvatureBranch_frame e .right s c point v (load.curvature .right point v rfl) outside

private theorem curvatureRhs_frame (e : Bank k l ↪ R) (s : RegisterState R) {r : R} (outside : r ∉ scratch e) :
    (curvatureRhsResult e s).bank r = s.bank r := by
  let a := boxView (core e)
  by_cases used : r ∈ Set.range a
  · obtain ⟨f, rfl⟩ := used
    have output_ne : f ≠ .output := fun eq => by
      subst f
      exact outside (core_mem_scratch e (BernsteinFieldBank.output_mem_scratch _))
    have difference_ne : f ≠ .rankDifference := fun eq => by
      subst f
      exact outside (core_mem_scratch e (BernsteinFieldBank.box_mem_scratch _ .rankDifference))
    unfold curvatureRhsResult
    rw [installed_at]
    simp [BernsteinBoxFields.rhsCode, sequenceResult_bank, Instruction.execute, Function.update_of_ne,
      output_ne, difference_ne, readView, a]
  · exact installed_other a _ _ used

private theorem gridRhs_frame (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) (s : RegisterState R)
    (H bits : ℕ) {r : R} (outside : r ∉ scratch e) :
    (BernsteinTerminal.gridRhsOutput (BernsteinTerminal.gridLayout (majorant e))
      (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt) s ix iy H bits).bank r = s.bank r := by
  by_cases used : r ∈ Set.range (majorant e)
  · obtain ⟨f | x, rfl⟩ := used
    · apply BernsteinTerminal.gridRhs_core_preserved
      intro q h hit
      apply outside
      apply core_mem_scratch e
      change core e f ∈ BernsteinFieldBank.scratch (core e)
      rw [hit]
      change q ∈ [BernsteinBoxFields.Register.reward, .productWork, .rankDifference, .output] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact BernsteinFieldBank.box_mem_scratch _ .reward
      · exact BernsteinFieldBank.box_mem_scratch _ .productWork
      · exact BernsteinFieldBank.box_mem_scratch _ .rankDifference
      · exact BernsteinFieldBank.output_mem_scratch _
    · apply BernsteinTerminal.gridRhs_extra_other
      intro h
      apply outside
      unfold scratch
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  · exact BernsteinTerminal.gridRhs_preservesOutside (majorant e) ix iy s H bits r used

theorem rhsBranch_frame (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) (H bits : ℕ)
    (s : RegisterState R) (row : BernsteinLPRow k l n N J) {r : R} (outside : r ∉ scratch e) :
    (rhsResult e ix iy H bits s row).bank r = s.bank r := by
  rcases row with box | ⟨point, ⟨⟩ | (v | v)⟩
  · exact BernsteinFieldBank.boxRhs_preserves_outside_scratch (core e) s
      (fun h => outside (core_mem_scratch e h))
  · exact gridRhs_frame e ix iy s H bits outside
  · exact curvatureRhs_frame e s outside
  · exact curvatureRhs_frame e s outside

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
