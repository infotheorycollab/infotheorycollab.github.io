import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCanonicalSeed
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerLiteralInstall
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterCopy

/-! # Install fixed metadata literals and copy the writable threshold registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout

open RationalRegisters TimedTransducer SourceRationalTemplate

local instance (solver : KhachiyanBinarySolver) : DecidableEq solver.machine.tm.K :=
  solver.machine.tm.kDecidableEq

/-- Reuse the finite solver's stack equality without expanding the whole concrete bank in typeclass search. -/
instance canonicalStackDecidableEq (solver : KhachiyanBinarySolver) (k l : ℕ) :
    DecidableEq (Stack solver (Register k l)) := by
  letI : DecidableEq (ArithmeticStack solver) := inferInstance
  letI : DecidableEq (Register k l) := inferInstance
  letI : DecidableEq (Register k l ⊕ Unit) := instDecidableEqSum
  exact instDecidableEqSum

private def fixed {k l : ℕ} : Register k l → Bool
  | .inl _ => false
  | .inr (.inl i) => i != 0
  | .inr (.inr _) => true

noncomputable def fixedFields (k l : ℕ) : List (Register k l) :=
  (Finset.univ : Finset (Register k l)).toList.filter fixed

private theorem mem_fixed {k l : ℕ} (r : Register k l) : r ∈ fixedFields k l ↔ fixed r = true := by
  simp [fixedFields]

private theorem fixedNodup (k l : ℕ) : (fixedFields k l).Nodup :=
  (Finset.nodup_toList _).filter _

/-- Register contents immediately after measured canonical source loading. -/
def parsedWords (I : RationalTwoWayInput) : Register I.k I.l → List Bool
  | .inl i => SourceCanonicalFields.word I i
  | .inr (.inl i) => if i = 0 then encodeRational (I.binaryEncoding.length : ℚ) else []
  | .inr (.inr _) => []

def parsedStore (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    ∀ t, List (Alphabet solver (Register I.k I.l) t)
  | .inl _ => []
  | .inr (.inl r) => parsedWords I r
  | .inr (.inr _) => []

private def beforeTargetsBank (I : RationalTwoWayInput) : Register I.k I.l → ℚ
  | .inl i => fieldValue I i
  | .inr (.inl i) => if i = 0 then I.binaryEncoding.length else literal I.k I.l (extra i)
  | r => literal I.k I.l r

def beforeTargets (I : RationalTwoWayInput) : RegisterState (Register I.k I.l) :=
  RegisterState.loaded (beforeTargetsBank I)

private theorem fixedData (I : RationalTwoWayInput) {r : Register I.k I.l} (h : fixed r = true) :
    parsedWords I r = [] ∧ (beforeTargets I).bank r = literal I.k I.l r := by
  rcases r with i | (i | r)
  · cases h
  · have hn : i ≠ 0 := by intro eq; subst i; cases h
    simp [parsedWords, beforeTargets, RegisterState.loaded, beforeTargetsBank, hn]
  · exact ⟨rfl, rfl⟩

private theorem variableData (I : RationalTwoWayInput) {r : Register I.k I.l} (h : fixed r ≠ true) :
    parsedWords I r = encodeRational ((beforeTargets I).bank r) := by
  rcases r with i | (i | r)
  · rfl
  · have hi : i = 0 := by
      by_contra hn
      exact h (by simp [fixed, hn])
    subst i
    rfl
  · exact False.elim (h rfl)

private theorem literalResult (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    ReducerLiteralInstall.sequenceResult solver (literal I.k I.l) (fixedFields I.k I.l) (parsedStore solver I) =
      memory solver (beforeTargets I) := by
  funext t
  rcases t with t | (r | ⟨⟩)
  · have keep : ∀ f ∈ fixedFields I.k I.l, (Sum.inl t : Stack solver (Register I.k I.l)) ≠ slot f :=
      fun _ _ => Sum.inl_ne_inr
    rw [ReducerLiteralInstall.sequence_other solver _ _ _ keep]
    rcases t with (b | t) | (t | ⟨⟩)
    · rfl
    · rfl
    · change [] = isolatedStack solver.machine.tm solver.machine.tm.k₁ [] t
      exact congrFun (isolatedStack_nil solver.machine.tm solver.machine.tm.k₁).symm t
    · rfl
  · rw [memory_slot]
    by_cases h : fixed r = true
    · have verified := fixedData I h
      rw [verified.2]
      exact ReducerLiteralInstall.sequence_at solver _ _ _ (fixedNodup I.k I.l) ((mem_fixed r).mpr h) verified.1
    · have keep : ∀ f ∈ fixedFields I.k I.l, (slot r : Stack solver (Register I.k I.l)) ≠ slot f := by
        intro f hf eq
        have he : r = f := Sum.inl.inj (Sum.inr.inj eq)
        subst f
        exact h ((mem_fixed r).mp hf)
      exact (ReducerLiteralInstall.sequence_other solver _ _ _ keep).trans (variableData I h)
  · have keep : ∀ f ∈ fixedFields I.k I.l,
        (scratch : Stack solver (Register I.k I.l)) ≠ slot f := by
      intro f _ e
      exact Sum.inr_ne_inl (Sum.inr.inj e)
    exact ReducerLiteralInstall.sequence_other solver _ _ _ keep

noncomputable def literalRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) :=
  ReducerLiteralInstall.sequence solver (literal k l) (fixedFields k l)

noncomputable def literalInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    (literalRoutine solver I.k I.l).Runs (parsedStore solver I) (memory solver (beforeTargets I))
      ((fixedFields I.k I.l).length + 1) := by
  have run := ReducerLiteralInstall.sequenceInTime solver (literal I.k I.l) (fixedFields I.k I.l) (parsedStore solver I)
  rw [literalResult] at run
  exact run

variable {k l : ℕ}

private def target (b : Bool) : Register k l := if b then secondTarget else firstTarget
private def source (b : Bool) : Register k l := original (SourceCanonicalFields.scalar (if b then 1 else 0))

private def targetCopy (solver : KhachiyanBinarySolver) (b : Bool) :
    SolverResultTransfer.Layout (Alphabet solver (Register k l)) where
  source := slot (source b)
  destination := slot (target b)
  scratch := .inr (.inr ())
  source_ne_destination := by cases b <;> intro h <;> cases h
  source_ne_scratch := by intro h; cases h
  destination_ne_scratch := by intro h; cases h
  sourceAlphabet := Equiv.refl Bool
  destinationAlphabet := Equiv.refl Bool
  scratchAlphabet := Equiv.refl Bool

private def copied (b : Bool) (s : RegisterState (Register k l)) : RegisterState (Register k l) :=
  ⟨Function.update s.bank (target b) (s.bank (source b)), s.held⟩

private theorem copyMemory (solver : KhachiyanBinarySolver) (b : Bool) (s : RegisterState (Register k l))
    (q : ℚ) :
    SolverResultTransfer.tapes (targetCopy solver b) (memory solver s) (encodeRational (s.bank (source b)))
      (encodeRational q) [] = memory solver ⟨Function.update s.bank (target b) q, s.held⟩ := by
  let a := targetCopy (k := k) (l := l) solver b
  funext t
  rcases t with t | (r | ⟨⟩)
  · rw [SolverResultTransfer.tapes_other]
    · rfl
    · exact Sum.inl_ne_inr
    · exact Sum.inl_ne_inr
    · exact Sum.inl_ne_inr
  · rw [memory_slot]
    change _ = encodeRational (Function.update s.bank (target b) q r)
    by_cases hr : r = target b
    · subst r
      calc
        _ = (encodeRational q).map id := SolverResultTransfer.tapes_destination a _ _ _ _
        _ = _ := by rw [List.map_id, Function.update_self]
    · rw [Function.update_of_ne hr]
      by_cases hs : r = source b
      · subst r
        exact (SolverResultTransfer.tapes_source a _ _ _ _).trans (List.map_id _)
      · rw [SolverResultTransfer.tapes_other a _ _ _ _ (by intro e; exact hs (Sum.inl.inj (Sum.inr.inj e)))
          (by intro e; exact hr (Sum.inl.inj (Sum.inr.inj e))) (by intro e; cases e)]
        rfl
  · exact SolverResultTransfer.tapes_scratch a _ _ _ _

private def copyTime (b : Bool) (s : RegisterState (Register k l)) : ℕ :=
  (encodeRational (s.bank (target b))).length + 2 * (encodeRational (s.bank (source b))).length + 3

private def copyTargetInTime (solver : KhachiyanBinarySolver) (b : Bool) (s : RegisterState (Register k l)) :
    (copyRoutine (targetCopy solver b)).Runs (memory solver s) (memory solver (copied b s)) (copyTime b s) := by
  have h := copyInTime (targetCopy solver b) (memory solver s)
    (encodeRational (s.bank (source b))) (encodeRational (s.bank (target b)))
  have start := copyMemory solver b s (s.bank (target b))
  have finish := copyMemory solver b s (s.bank (source b))
  rw [start, finish] at h
  have same : Function.update s.bank (target b) (s.bank (target b)) = s.bank := Function.update_eq_self _ _
  rw [same] at h
  exact h

private theorem secondCopies (I : RationalTwoWayInput) :
    copied true (copied false (beforeTargets I)) = seed I := by
  have h₁ : fieldValue I (SourceCanonicalFields.scalar 0) = I.D.1 := SourceCanonicalFields.scalar_value I 0
  have h₂ : fieldValue I (SourceCanonicalFields.scalar 1) = I.D.2 := SourceCanonicalFields.scalar_value I 1
  dsimp [seed, copied, RegisterState.loaded]
  congr 1
  funext r
  rcases r with i | (i | r)
  · exact rfl
  · by_cases h0 : i = 0
    · subst i; rfl
    · by_cases h1 : i = 1
      · subst i; exact h₁
      · by_cases h2 : i = 2
        · subst i; exact h₂
        · simp [target, Function.update_of_ne, seedBank, beforeTargets, RegisterState.loaded, beforeTargetsBank, h0, h1, h2]
  · rfl

noncomputable def prepareRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (Alphabet solver (Register k l)) :=
  (literalRoutine solver k l).followedBy
    ((copyRoutine (targetCopy solver false)).followedBy (copyRoutine (targetCopy solver true)))

noncomputable def prepareTime (I : RationalTwoWayInput) : ℕ :=
  ((fixedFields I.k I.l).length + 1) +
    (copyTime false (beforeTargets I) + copyTime true (copied false (beforeTargets I)))

noncomputable def prepareInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    (prepareRoutine solver I.k I.l).Runs (parsedStore solver I) (memory solver (seed I)) (prepareTime I) := by
  have hc := Routine.followedByInTime _ _ (copyTargetInTime solver false (beforeTargets I))
    (copyTargetInTime solver true (copied false (beforeTargets I)))
  rw [secondCopies] at hc
  exact Routine.followedByInTime _ _ (literalInTime solver I) hc

theorem prepareTime_le (I : RationalTwoWayInput) :
    prepareTime I ≤ (fixedFields I.k I.l).length + 4 * I.binaryEncoding.length + 17 := by
  have h₁ := fieldValue_word_length I (SourceCanonicalFields.scalar 0)
  have h₂ := fieldValue_word_length I (SourceCanonicalFields.scalar 1)
  have h0 : (encodeRational (0 : ℚ)).length = 5 := rfl
  change ((fixedFields I.k I.l).length + 1) +
    (((encodeRational (0 : ℚ)).length + 2 * (encodeRational (fieldValue I (SourceCanonicalFields.scalar 0))).length + 3) +
      ((encodeRational (0 : ℚ)).length + 2 * (encodeRational (fieldValue I (SourceCanonicalFields.scalar 1))).length + 3)) ≤ _
  omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout
