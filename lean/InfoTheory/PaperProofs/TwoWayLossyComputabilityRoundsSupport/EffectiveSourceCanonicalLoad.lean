import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceCanonicalFields

/-! # Canonical loading of the complete finite rational input -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceCanonicalFields

open Turing TimedTransducer RationalRegisters SourceRationalTemplate

/-- Reuse the source payload's index order, including both thresholds and the tolerance. -/
def fields (k l : ℕ) : List (RationalField k l) := List.ofFn (fun i => i)

@[simp] theorem mem_fields {k l : ℕ} (i : RationalField k l) : i ∈ fields k l := by
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

@[simp] theorem fields_length (k l : ℕ) : (fields k l).length = payloadCount k l :=
  List.length_ofFn

/-- For fixed alphabets, the selected field addresses are part of the finite control. -/
def loadRoutine (k l : ℕ) : Routine (Alphabet k l) := Routine.sequence visit (fields k l)

def loadTime (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool) : ℕ :=
  Routine.sequenceCost (visitResult I) (visitTime I) (fields I.k I.l) bank

private theorem load_trace (I : RationalTwoWayInput) (B : ℕ) (hL : I.binaryEncoding.length ≤ B)
    (fs : List (RationalField I.k I.l)) (bank : RationalField I.k I.l → List Bool)
    (hBank : ∀ i, (bank i).length ≤ B) :
    Routine.validTrace (visitResult I) (fun _ b => ∀ i, (b i).length ≤ B) fs bank := by
  induction fs generalizing bank with
  | nil => trivial
  | cons i tail ih =>
    refine ⟨hBank, ih _ ?_⟩
    intro j
    by_cases h : j = i
    · subst j
      simpa [visitResult, word] using (fieldValue_word_length I i).trans hL
    · simpa [visitResult, Function.update_of_ne h] using hBank j

private theorem fold_word (I : RationalTwoWayInput) (fs : List (RationalField I.k I.l))
    (bank : RationalField I.k I.l → List Bool) (i : RationalField I.k I.l) :
    fs.foldl (fun b f => visitResult I f b) bank i = if i ∈ fs then word I i else bank i := by
  induction fs generalizing bank with
  | nil => simp
  | cons j tail ih =>
    rw [List.foldl_cons, ih]
    by_cases h : i ∈ tail
    · simp [h]
    · by_cases hEq : i = j
      · subst j
        simp [h, visitResult]
      · simp [h, hEq, visitResult]

/-- The existing parsed raw input yields the exact canonical encoding at every source slot. -/
noncomputable def loadInTime (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool)
    (hBank : ∀ i, (bank i).length ≤ I.binaryEncoding.length) :
    (loadRoutine I.k I.l).Runs (tapes (words I) bank []) (tapes (words I) (word I) [])
      (loadTime I bank) := by
  have h := Routine.sequenceInTime visit (fun b => tapes (words I) b []) (visitResult I)
    (visitTime I) (fun _ b => ∀ i, (b i).length ≤ I.binaryEncoding.length)
    (fun i b _ => visitInTime I i b) (fields I.k I.l) bank
    (load_trace I I.binaryEncoding.length le_rfl _ _ hBank)
  have hEnd : (fields I.k I.l).foldl (fun b f => visitResult I f b) bank = word I := by
    funext i
    simpa using fold_word I (fields I.k I.l) bank i
  rw [hEnd] at h
  exact h

/-- The encoded length in the bound includes the tolerance field. -/
theorem loadTime_le (I : RationalTwoWayInput) (bank : RationalField I.k I.l → List Bool)
    (hBank : ∀ i, (bank i).length ≤ I.binaryEncoding.length) :
    loadTime I bank ≤ payloadCount I.k I.l * (6 * I.binaryEncoding.length + 20) + 1 := by
  have h := Routine.sequenceCost_le (visitResult I) (visitTime I)
    (fun _ b => ∀ i, (b i).length ≤ I.binaryEncoding.length) (6 * I.binaryEncoding.length + 20)
    (fun i b hb => (visitTime_le I i b I.binaryEncoding.length (hb i)).trans (by omega))
    (fields I.k I.l) bank (load_trace I I.binaryEncoding.length le_rfl _ _ hBank)
  simpa only [loadTime, fields_length] using h

section Ambient

variable {J : Type} [DecidableEq J] {Γ : J → Type} {k l : ℕ}

def ambientRoutine (w : RoutineTapeEmbedding.Layout (Alphabet k l) Γ) : Routine Γ :=
  RoutineTapeEmbedding.routine w (loadRoutine k l)

/-- Embed the loader into a consumer's tapes without adding transitions. -/
noncomputable def loadAmbientInTime (I : RationalTwoWayInput)
    (w : RoutineTapeEmbedding.Layout (Alphabet I.k I.l) Γ) (outside : ∀ j, List (Γ j))
    (bank : RationalField I.k I.l → List Bool) (hBank : ∀ i, (bank i).length ≤ I.binaryEncoding.length) :
    (ambientRoutine w).Runs (RoutineTapeEmbedding.tapes w outside (tapes (words I) bank []))
      (RoutineTapeEmbedding.tapes w outside (tapes (words I) (word I) [])) (loadTime I bank) :=
  RoutineTapeEmbedding.inTime w _ outside (loadInTime I bank hBank)

omit [DecidableEq J] in
@[simp] theorem final_canonical (I : RationalTwoWayInput)
    (w : RoutineTapeEmbedding.Layout (Alphabet I.k I.l) Γ) (outside : ∀ j, List (Γ j))
    (i : RationalField I.k I.l) :
    RoutineTapeEmbedding.tapes w outside (tapes (words I) (word I) []) (w.tape (.inr i)) =
      (encodeRational (fieldValue I i)).map (w.alphabet (.inr i)).symm :=
  RoutineTapeEmbedding.tapes_at w _ _ _

omit [DecidableEq J] in
@[simp] theorem final_raw (I : RationalTwoWayInput)
    (w : RoutineTapeEmbedding.Layout (Alphabet I.k I.l) Γ) (outside : ∀ j, List (Γ j))
    (j : RawField I.k I.l) :
    RoutineTapeEmbedding.tapes w outside (tapes (words I) (word I) []) (w.tape (.inl (.inl j))) =
      (words I j).map (w.alphabet (.inl (.inl j))).symm :=
  RoutineTapeEmbedding.tapes_at w _ _ _

omit [DecidableEq J] in
theorem final_other (I : RationalTwoWayInput)
    (w : RoutineTapeEmbedding.Layout (Alphabet I.k I.l) Γ) (outside : ∀ j, List (Γ j))
    {j : J} (h : ¬ ∃ t, w.tape t = j) :
    RoutineTapeEmbedding.tapes w outside (tapes (words I) (word I) []) j = outside j :=
  RoutineTapeEmbedding.tapes_other w _ _ h

end Ambient

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceCanonicalFields
