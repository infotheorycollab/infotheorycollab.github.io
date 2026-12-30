import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordStream
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTDepthStopping

/-! At the first missing prefix, the next letter follows exactly the
transition row of the last stored letter. -/

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private def paddedHistory {s n : ℕ} (i : Fin s) (h : MarkovHistory s n) (k : ℕ) : Fin s :=
  if hk : k ≤ n then h ⟨k, Finset.mem_Iic.mpr hk⟩ else i

private theorem paddedHistory_agrees {s n : ℕ} (i : Fin s) (w : ℕ → Fin s) (k : ℕ) (hk : k ≤ n) :
    paddedHistory i (frestrictLe n w) k = w k := by
  simp [paddedHistory, hk, frestrictLe]

private def insertionHistoryEvent {s : ℕ} (i r : Fin s) (D : Finset (List (Fin s))) (n : ℕ) :
    Set (MarkovHistory s n) :=
  {h | dstInsertDepth D (paddedHistory i h) = n + 1 ∧ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = r}

private theorem insertionHistoryEvent_iff {s : ℕ} (i r : Fin s) (D : Finset (List (Fin s)))
    (n : ℕ) (w : ℕ → Fin s) :
    (frestrictLe n w : MarkovHistory s n) ∈ insertionHistoryEvent i r D n ↔
      dstInsertDepth D w = n + 1 ∧ w n = r := by
  let y := paddedHistory i (frestrictLe n w)
  change dstInsertDepth D y = n + 1 ∧ w n = r ↔ _
  refine and_congr_left' ?_
  constructor
  · intro hy
    have hAgree (k : ℕ) (hk : k < dstInsertDepth D y) : y k = w k :=
      paddedHistory_agrees i w k (by omega)
    rw [dstInsertDepth_eq_of_stop_prefix D y w hAgree, hy]
  · intro hw
    have hAgree (k : ℕ) (hk : k < dstInsertDepth D w) : w k = y k :=
      (paddedHistory_agrees i w k (by omega)).symm
    rw [dstInsertDepth_eq_of_stop_prefix D w y hAgree, hw]

/-- The insertion's terminal event is measurable from the observed prefix. -/
theorem measurableSet_dstInsertion_terminalAt {s : ℕ} (i r : Fin s) (D : Finset (List (Fin s)))
    (n : ℕ) : MeasurableSet {w : ℕ → Fin s | dstInsertDepth D w = n + 1 ∧ w n = r} := by
  let A := insertionHistoryEvent i r D n
  let g (w : ℕ → Fin s) : MarkovHistory s n := frestrictLe n w
  have hg : Measurable g := Measurable.of_eval fun k => measurable_pi_apply k.val
  have hSet : {w : ℕ → Fin s | dstInsertDepth D w = n + 1 ∧ w n = r} = g ⁻¹' A :=
    Set.ext (fun w => (insertionHistoryEvent_iff i r D n w).symm)
  rw [hSet]
  exact hg MeasurableSet.of_discrete

/-- The event of an insertion ending after `n+1` letters with terminal
state `r` uses only those letters. Its mark has the transition law from `r`. -/
theorem dstInsertion_stopped_mark_probability {s : ℕ} (M : PosMarkov s) (i r j : Fin s)
    (D : Finset (List (Fin s))) (n : ℕ) :
    markovWordStreamLaw M i {w | dstInsertDepth D w = n + 1 ∧ w n = r ∧ w (n + 1) = j} =
      ENNReal.ofReal (M.P r j) * markovWordStreamLaw M i
        {w | dstInsertDepth D w = n + 1 ∧ w n = r} := by
  let A := insertionHistoryEvent i r D n
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hEnd (h : MarkovHistory s n) (hh : h ∈ A) :
      h ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = r := hh.2
  have hSeen (w : ℕ → Fin s) := insertionHistoryEvent_iff i r D n w
  have hSet : {w : ℕ → Fin s | dstInsertDepth D w = n + 1 ∧ w n = r} =
      {w | (frestrictLe n w : MarkovHistory s n) ∈ A} := by
    ext w
    exact (hSeen w).symm
  have hMarkSet : {w : ℕ → Fin s | dstInsertDepth D w = n + 1 ∧ w n = r ∧ w (n + 1) = j} =
      {w | (frestrictLe n w : MarkovHistory s n) ∈ A ∧ w (n + 1) = j} := by
    ext w
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _)
    rw [hSeen w, and_assoc]
  rw [hSet, hMarkSet, markovWordStreamLaw_next_event M i r j n A hA hEnd]

/-- The stopped mark expectation factorization in real probability form. -/
theorem dstInsertion_stopped_mark_probability_real {s : ℕ} (M : PosMarkov s)
    (i r j : Fin s) (D : Finset (List (Fin s))) (n : ℕ) :
    (markovWordStreamLaw M i).real
      {w | dstInsertDepth D w = n + 1 ∧ w n = r ∧ w (n + 1) = j} =
      M.P r j * (markovWordStreamLaw M i).real {w | dstInsertDepth D w = n + 1 ∧ w n = r} := by
  rw [measureReal_def, measureReal_def, dstInsertion_stopped_mark_probability,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.pos r j).le]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
