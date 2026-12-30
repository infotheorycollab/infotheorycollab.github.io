import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerLogHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerPrecisionExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Timed precision and raw height for the terminal Bernstein entropy -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalPrecision

inductive Field where
  | epsilon | massHeight
  | ratio | difference | bits | terms | logWidth | part | factor
  | one | two | three | four | five | eight | twelve | sixtyFour
  deriving DecidableEq

variable {R : Type} [DecidableEq R] [Fintype R]

/-- The two numerical inputs and the small canonical arithmetic literals. -/
structure Inputs (a : Field ↪ R) (s : RegisterState R) (ε : ℚ) (H : ℕ) : Prop where
  epsilon : s.bank (a .epsilon) = ε
  massHeight : s.bank (a .massHeight) = (H : ℚ)
  one : s.bank (a .one) = 1
  two : s.bank (a .two) = 2
  three : s.bank (a .three) = 3
  four : s.bank (a .four) = 4
  five : s.bank (a .five) = 5
  eight : s.bank (a .eight) = 8
  twelve : s.bank (a .twelve) = 12
  sixtyFour : s.bank (a .sixtyFour) = 64

def prepareCode (a : Field ↪ R) : List (Instruction R) :=
  [⟨.div, a .epsilon, a .sixtyFour, a .ratio⟩,
   ⟨.sub, a .ratio, a .one, a .difference⟩,
   ⟨.sub, a .one, a .one, a .bits⟩]

def precisionFields (a : Field ↪ R) : ReducerPrecisionExecution.Position ↪ R where
  toFun
    | .value => a .ratio
    | .count => a .bits
    | .difference => a .difference
    | .one => a .one
  inj' := by
    intro p q h
    cases p <;> cases q <;> first | rfl | exact False.elim (by have he := a.injective h; cases he)

def widthFields (a : Field ↪ R) : ReducerNormalizedLog.WidthField ↪ R where
  toFun
    | .height => a .massHeight
    | .terms => a .terms
    | .one => a .one
    | .two => a .two
    | .three => a .three
    | .four => a .four
    | .five => a .five
    | .eight => a .eight
    | .twelve => a .twelve
    | .termBound => a .logWidth
    | .part => a .part
    | .factor => a .factor
  inj' := by
    intro p q h
    cases p <;> cases q <;> first | rfl | exact False.elim (by have he := a.injective h; cases he)

def termCode (a : Field ↪ R) : List (Instruction R) := [⟨.add, a .bits, a .two, a .terms⟩]

def finishCode (a : Field ↪ R) : List (Instruction R) :=
  termCode a ++ ReducerNormalizedLog.widthInstructions (widthFields a)

def prepared (a : Field ↪ R) (s : RegisterState R) : RegisterState R := sequenceResult (prepareCode a) s

def precisionResult (a : Field ↪ R) (s : RegisterState R) (ε : ℚ) : RegisterState R :=
  let t := prepared a s
  ReducerPrecisionExecution.stateAt (precisionFields a) t.bank t.held (ε / 64) (binaryPrecision (ε / 64))

def result (a : Field ↪ R) (s : RegisterState R) (ε : ℚ) : RegisterState R :=
  sequenceResult (finishCode a) (precisionResult a s ε)

private def precisionWrites : List Field := [.ratio, .difference, .bits]
private def finishWrites : List Field := [.terms, .logWidth, .part, .factor]

omit [Fintype R] in
private theorem prepared_preserves (a : Field ↪ R) (s : RegisterState R) (r : R)
    (h : ∀ f ∈ precisionWrites, r ≠ a f) : (prepared a s).bank r = s.bank r := by
  apply sequenceResult_other
  intro op hm
  simp only [prepareCode, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> exact h _ (by decide)

omit [Fintype R] in
private theorem precision_preserves (a : Field ↪ R) (s : RegisterState R) (ε : ℚ) (r : R)
    (h : ∀ f ∈ precisionWrites, r ≠ a f) : (precisionResult a s ε).bank r = s.bank r := by
  change ReducerPrecisionExecution.bankAt (precisionFields a) (prepared a s).bank _ _ r = _
  rw [ReducerPrecisionExecution.bankAt_other _ _ _ _ r (h .ratio (by decide))
    (h .bits (by decide)) (h .difference (by decide))]
  exact prepared_preserves a s r h

omit [Fintype R] in
private theorem width_preserves (a : Field ↪ R) (s : RegisterState R) (r : R)
    (h : ∀ f ∈ ([.logWidth, .part, .factor] : List Field), r ≠ a f) :
    (sequenceResult (ReducerNormalizedLog.widthInstructions (widthFields a)) s).bank r = s.bank r := by
  apply sequenceResult_other
  intro op hm
  simp only [ReducerNormalizedLog.widthInstructions, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact h _ (by decide)

omit [Fintype R] in
private theorem term_preserves (a : Field ↪ R) (s : RegisterState R) (r : R) (h : r ≠ a .terms) :
    (sequenceResult (termCode a) s).bank r = s.bank r := by
  apply sequenceResult_other
  intro op hm
  simp only [termCode, List.mem_singleton] at hm
  subst op
  exact h

omit [Fintype R] in
theorem result_preserves (a : Field ↪ R) (s : RegisterState R) (ε : ℚ) (r : R)
    (h : ∀ f ∈ precisionWrites ++ finishWrites, r ≠ a f) :
    (result a s ε).bank r = s.bank r := by
  unfold result finishCode sequenceResult
  rw [List.foldl_append]
  have hWidth := width_preserves a (sequenceResult (termCode a) (precisionResult a s ε)) r
    (fun f hf => h f (List.mem_append_right _ (List.mem_cons_of_mem _ hf)))
  exact hWidth.trans ((term_preserves a _ r (h .terms (by decide))).trans
    (precision_preserves a s ε r (fun f hf => h f (List.mem_append_left _ hf))))

omit [Fintype R] in
theorem result_preservesOutside (a : Field ↪ R) (s : RegisterState R) (ε : ℚ) (r : R) (h : ∀ f, r ≠ a f) :
    (result a s ε).bank r = s.bank r :=
  result_preserves a s ε r (fun f _ => h f)

omit [Fintype R] in
theorem result_inputs {a : Field ↪ R} {s : RegisterState R} {ε : ℚ} {H : ℕ} (h : Inputs a s ε H) :
    Inputs a (result a s ε) ε H := by
  have keep (f : Field) (hf : f ∉ precisionWrites ++ finishWrites) :
      (result a s ε).bank (a f) = s.bank (a f) :=
    result_preserves a s ε (a f) (fun g hg he => hf ((a.injective he).symm ▸ hg))
  exact ⟨(keep .epsilon (by decide)).trans h.epsilon, (keep .massHeight (by decide)).trans h.massHeight,
    (keep .one (by decide)).trans h.one, (keep .two (by decide)).trans h.two,
    (keep .three (by decide)).trans h.three, (keep .four (by decide)).trans h.four,
    (keep .five (by decide)).trans h.five, (keep .eight (by decide)).trans h.eight,
    (keep .twelve (by decide)).trans h.twelve, (keep .sixtyFour (by decide)).trans h.sixtyFour⟩

omit [Fintype R] in
private theorem prepared_words {a : Field ↪ R} {s : RegisterState R} {ε : ℚ} {H : ℕ} (h : Inputs a s ε H) :
    (prepared a s).bank (a .ratio) = ε / 64 ∧ (prepared a s).bank (a .bits) = 0 ∧
      (prepared a s).bank (a .difference) = ε / 64 - 1 := by
  simp [prepared, prepareCode, sequenceResult_bank, Instruction.execute, Function.update,
    AtanhOperation.eval, a.apply_eq_iff_eq, h.epsilon, h.sixtyFour, h.one]

omit [Fintype R] in
private theorem configured {a : Field ↪ R} {s : RegisterState R} {ε : ℚ} {H : ℕ} (h : Inputs a s ε H) :
    ReducerPrecisionExecution.stateAt (precisionFields a) (prepared a s).bank (prepared a s).held (ε / 64) 0 =
      prepared a s := by
  obtain ⟨hValue, hCount, hDifference⟩ := prepared_words h
  let t := prepared a s
  change RegisterState.mk _ _ = RegisterState.mk t.bank t.held
  rw [RegisterState.mk.injEq]
  constructor
  · change Function.update (Function.update (Function.update t.bank (a .ratio)
        (ReducerPrecisionExecution.scaled (ε / 64) 0)) (a .bits) (0 : ℚ)) (a .difference)
          (ReducerPrecisionExecution.scaled (ε / 64) 0 - 1) = t.bank
    simp only [ReducerPrecisionExecution.scaled, pow_zero, mul_one]
    exact (congrArg (fun f => Function.update (Function.update f (a .bits) 0) (a .difference) (ε / 64 - 1))
      (hValue ▸ Function.update_eq_self (a .ratio) t.bank)).trans
        ((congrArg (fun f => Function.update f (a .difference) (ε / 64 - 1))
          (hCount ▸ Function.update_eq_self (a .bits) t.bank)).trans
            (hDifference ▸ Function.update_eq_self (a .difference) t.bank))
  · rfl

omit [Fintype R] in
theorem precision_bits (a : Field ↪ R) (s : RegisterState R) (ε : ℚ) :
    (precisionResult a s ε).bank (a .bits) = (binaryPrecision (ε / 64) : ℚ) :=
  ReducerPrecisionExecution.bankAt_count (precisionFields a) _ _ _

omit [Fintype R] in
private theorem ready_terms {a : Field ↪ R} {s : RegisterState R} {ε : ℚ} {H : ℕ} (h : Inputs a s ε H) :
    (sequenceResult (termCode a) (precisionResult a s ε)).bank (a .terms) =
      ((binaryPrecision (ε / 64) + 2 : ℕ) : ℚ) := by
  have hTwo := (precision_preserves a s ε (a .two)
    (fun f hf he => (by decide : Field.two ∉ precisionWrites) ((a.injective he).symm ▸ hf))).trans h.two
  simp [termCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, precision_bits, hTwo]

omit [Fintype R] in
private theorem term_input {a : Field ↪ R} {s : RegisterState R} {ε : ℚ} {H : ℕ} (h : Inputs a s ε H) :
    Inputs a (sequenceResult (termCode a) (precisionResult a s ε)) ε H := by
  have keep (f : Field) (hf : f ∉ precisionWrites) (ht : f ≠ .terms) :
      (sequenceResult (termCode a) (precisionResult a s ε)).bank (a f) = s.bank (a f) :=
    (term_preserves a _ _ (a.injective.ne ht)).trans
      (precision_preserves a s ε _ (fun g hg he => hf ((a.injective he).symm ▸ hg)))
  exact ⟨(keep _ (by decide) (by decide)).trans h.epsilon, (keep _ (by decide) (by decide)).trans h.massHeight,
    (keep _ (by decide) (by decide)).trans h.one, (keep _ (by decide) (by decide)).trans h.two,
    (keep _ (by decide) (by decide)).trans h.three, (keep _ (by decide) (by decide)).trans h.four,
    (keep _ (by decide) (by decide)).trans h.five, (keep _ (by decide) (by decide)).trans h.eight,
    (keep _ (by decide) (by decide)).trans h.twelve, (keep _ (by decide) (by decide)).trans h.sixtyFour⟩

omit [Fintype R] in
theorem result_exact {a : Field ↪ R} {s : RegisterState R} {ε : ℚ} {H : ℕ} (h : Inputs a s ε H) :
    let bits := binaryPrecision (ε / 64)
    (result a s ε).bank (a .bits) = (bits : ℚ) ∧
      (result a s ε).bank (a .terms) = ((bits + 2 : ℕ) : ℚ) ∧
      (result a s ε).bank (a .logWidth) = ((ReducerRawLog.rawHeight (2 * H + 1) (bits + 2) : ℕ) : ℚ) := by
  let t := sequenceResult (termCode a) (precisionResult a s ε)
  let L := ReducerNormalizedLog.widthInstructions (widthFields a)
  have he : result a s ε = sequenceResult L t := List.foldl_append
  have keep (f : Field) (hf : f ∉ ([.logWidth, .part, .factor] : List Field)) :
      (result a s ε).bank (a f) = t.bank (a f) := by
    rw [he]
    exact width_preserves a t (a f) (fun g hg eq => hf ((a.injective eq).symm ▸ hg))
  have hInput := term_input h
  refine ⟨(keep .bits (by decide)).trans
    ((term_preserves a _ _ (a.injective.ne (by decide : Field.bits ≠ .terms))).trans (precision_bits a s ε)),
    (keep .terms (by decide)).trans (ready_terms h), ?_⟩
  rw [he]
  exact ReducerNormalizedLog.widthInstructions_exact (widthFields a) t H (binaryPrecision (ε / 64) + 2)
    hInput.massHeight (ready_terms h) hInput.one hInput.two hInput.three hInput.four
    hInput.five hInput.eight hInput.twelve

def prepareWidth (B : ℕ) : ℕ := listHeight 3 B
def precisionWidth (B : ℕ) : ℕ := 2 * prepareWidth B + 1
def width (B : ℕ) : ℕ := listHeight 16 (precisionWidth B)

theorem bits_bound {ε : ℚ} {B : ℕ} (hε : 0 < ε) (height : BernsteinRatHeight ε B) :
    binaryPrecision (ε / 64) ≤ B + 6 := by
  have h64 : BernsteinRatHeight (64 : ℚ) 6 := by unfold BernsteinRatHeight; decide
  exact binaryPrecision_bound (by positivity) (height.div h64).2

omit [Fintype R] in
private theorem precision_fits {a : Field ↪ R} {s : RegisterState R} {ε : ℚ} {H B : ℕ}
    (load : Inputs a s ε H) (positive : 0 < ε) (fit : BankFits B s) :
    BankFits (precisionWidth B) (precisionResult a s ε) := by
  let t := prepared a s
  have ht : BankFits (prepareWidth B) t := (fixedList_bounds (prepareCode a) s fit).2
  have hQ := (prepared_words load).1 ▸ ht.values (a .ratio)
  have hN := binaryPrecision_bound (show 0 < ε / 64 by positivity) hQ.2
  exact ⟨ReducerPrecisionExecution.stateAt_bank_height (precisionFields a) t.bank t.held hQ hN ht.values,
    ReducerPrecisionExecution.stateAt_held_bound (precisionFields a) t.bank t.held hQ hN ht.held⟩

omit [Fintype R] in
theorem result_fits {a : Field ↪ R} {s : RegisterState R} {ε : ℚ} {H B : ℕ}
    (load : Inputs a s ε H) (positive : 0 < ε) (fit : BankFits B s) :
    BankFits (width B) (result a s ε) :=
  (fixedList_bounds (finishCode a) _ (precision_fits load positive fit)).2

def routine (solver : KhachiyanBinarySolver) (a : Field ↪ R) : Routine (Alphabet solver R) :=
  (RationalRegisters.routine solver (prepareCode a)).followedBy
    ((ReducerPrecisionExecution.precisionRoutine solver (precisionFields a)).followedBy
      (RationalRegisters.routine solver (finishCode a)))

def time (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  (3 * stepBudget solver (prepareWidth B) + 1) +
    (((B + 6) * (3 * stepBudget solver (16 * prepareWidth B + 16) + 3) + 2) +
      (16 * stepBudget solver (width B) + 1))

/-- The precision, truncation count, and log width are computed from the two
loaded inputs on the actual canonical tapes. -/
def inTime (solver : KhachiyanBinarySolver) (a : Field ↪ R) {s : RegisterState R} {ε : ℚ} {H B : ℕ}
    (load : Inputs a s ε H) (positive : 0 < ε) (fit : BankFits B s) :
    (routine solver a).Runs (memory solver s) (memory solver (result a s ε)) (time solver B) := by
  let t := prepared a s
  have ht : BankFits (prepareWidth B) t := (fixedList_bounds (prepareCode a) s fit).2
  have hQ := (prepared_words load).1 ▸ ht.values (a .ratio)
  have hOne : t.bank ((precisionFields a) .one) = 1 :=
    (prepared_preserves a s (a .one)
      (fun f hf he => (by decide : Field.one ∉ precisionWrites) ((a.injective he).symm ▸ hf))).trans load.one
  have hStart := fixedListInTime solver (prepareCode a) s fit
  have hPrecision := ReducerPrecisionExecution.precisionInTime solver (precisionFields a) t.bank t.held
    (show 0 < ε / 64 by positivity) hQ ht.values hOne ht.held
  have hInit : ReducerPrecisionExecution.stateAt (precisionFields a) t.bank t.held (ε / 64) 0 = t := configured load
  rw [hInit] at hPrecision
  have hBound := bits_bound positive (load.epsilon ▸ fit.values (a .epsilon))
  have hScan := TimedTransducer.enlargeTime hPrecision
    (Nat.add_le_add_right (Nat.mul_le_mul_right (3 * stepBudget solver (16 * prepareWidth B + 16) + 3) hBound) 2)
  have hFinish := fixedListInTime solver (finishCode a) _ (precision_fits load positive fit)
  have run := Routine.followedByInTime _ _ hStart (Routine.followedByInTime _ _ hScan hFinish)
  have hPre : (prepareCode a).length = 3 := rfl
  have hPost : (finishCode a).length = 16 := rfl
  simpa only [routine, result, time, prepareWidth, width, hPre, hPost] using run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalPrecision
