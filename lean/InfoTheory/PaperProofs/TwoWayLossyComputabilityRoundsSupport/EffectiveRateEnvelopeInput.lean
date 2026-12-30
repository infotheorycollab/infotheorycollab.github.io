import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateAlgorithm
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTimePolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRoutineTapeEmbedding

/-! # Common-distortion scale and envelope tolerance for one dual-grid visit -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateEnvelopeInput

open RationalRegisters

inductive Field where
  | cutoff | distortion | penalty₁ | penalty₂ | tolerance | alphabetProduct | eight
  | slope | epsilon | work
  deriving DecidableEq

instance : Fintype Field :=
  ⟨{.cutoff, .distortion, .penalty₁, .penalty₂, .tolerance, .alphabetProduct, .eight, .slope, .epsilon, .work},
    by intro f; cases f <;> simp⟩

def code : List (Instruction Field) :=
  [⟨.mul, .penalty₁, .distortion, .slope⟩,
   ⟨.mul, .penalty₂, .distortion, .work⟩,
   ⟨.add, .slope, .work, .slope⟩,
   ⟨.add, .cutoff, .slope, .slope⟩,
   ⟨.mul, .eight, .alphabetProduct, .work⟩,
   ⟨.div, .tolerance, .work, .epsilon⟩]

def result (s : RegisterState Field) : RegisterState Field := sequenceResult code s

structure Inputs (I : RationalTwoWayInput) (penalty : ℚ × ℚ) (s : RegisterState Field) : Prop where
  cutoff : s.bank .cutoff = I.penaltyCutoff
  distortion : s.bank .distortion = I.Dmax
  penalty₁ : s.bank .penalty₁ = penalty.1
  penalty₂ : s.bank .penalty₂ = penalty.2
  tolerance : s.bank .tolerance = I.tolerance
  alphabetProduct : s.bank .alphabetProduct = ((I.k * I.l : ℕ) : ℚ)
  eight : s.bank .eight = 8

theorem result_slope {I : RationalTwoWayInput} {penalty : ℚ × ℚ} {s : RegisterState Field}
    (h : Inputs I penalty s) : (result s).bank .slope = I.penaltySlope penalty := by
  simp [result, sequenceResult_bank, code, Instruction.execute, AtanhOperation.eval, RationalTwoWayInput.penaltySlope,
    h.cutoff, h.distortion, h.penalty₁, h.penalty₂, add_assoc]

theorem result_epsilon {I : RationalTwoWayInput} {penalty : ℚ × ℚ} {s : RegisterState Field}
    (h : Inputs I penalty s) : (result s).bank .epsilon = I.envelopeTolerance := by
  simp [result, sequenceResult_bank, code, Instruction.execute, AtanhOperation.eval, RationalTwoWayInput.envelopeTolerance,
    h.tolerance, h.alphabetProduct, h.eight]

theorem result_preserves (s : RegisterState Field) (f : Field)
    (hs : f ≠ .slope) (he : f ≠ .epsilon) (hw : f ≠ .work) : (result s).bank f = s.bank f := by
  cases f <;> simp_all [result, sequenceResult_bank, code, Instruction.execute, AtanhOperation.eval]

theorem result_inputs {I : RationalTwoWayInput} {penalty : ℚ × ℚ} {s : RegisterState Field}
    (h : Inputs I penalty s) : Inputs I penalty (result s) :=
  ⟨(result_preserves s .cutoff (by decide) (by decide) (by decide)).trans h.cutoff,
    (result_preserves s .distortion (by decide) (by decide) (by decide)).trans h.distortion,
    (result_preserves s .penalty₁ (by decide) (by decide) (by decide)).trans h.penalty₁,
    (result_preserves s .penalty₂ (by decide) (by decide) (by decide)).trans h.penalty₂,
    (result_preserves s .tolerance (by decide) (by decide) (by decide)).trans h.tolerance,
    (result_preserves s .alphabetProduct (by decide) (by decide) (by decide)).trans h.alphabetProduct,
    (result_preserves s .eight (by decide) (by decide) (by decide)).trans h.eight⟩

def width (B : ℕ) : ℕ := listHeight code.length B

def time (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ := code.length * stepBudget solver (width B) + 1

theorem result_fits {s : RegisterState Field} {B : ℕ} (h : BankFits B s) :
    BankFits (width B) (result s) :=
  (fixedList_bounds code s h).2

def routine (solver : KhachiyanBinarySolver) : Routine (Alphabet solver Field) :=
  RationalRegisters.routine solver code

def inTime (solver : KhachiyanBinarySolver) {s : RegisterState Field} {B : ℕ} (h : BankFits B s) :
    (routine solver).Runs (memory solver s) (memory solver (result s)) (time solver B) :=
  fixedListInTime solver code s h

section SharedTapes

variable {J : Type} [DecidableEq J] {Γ : J → Type}

def ambientRoutine (solver : KhachiyanBinarySolver) (w : RoutineTapeEmbedding.Layout (Alphabet solver Field) Γ) :
    Routine Γ := RoutineTapeEmbedding.routine w (routine solver)

noncomputable def ambientResult (solver : KhachiyanBinarySolver)
    (w : RoutineTapeEmbedding.Layout (Alphabet solver Field) Γ) (base : ∀ j, List (Γ j))
    (s : RegisterState Field) : ∀ j, List (Γ j) :=
  RoutineTapeEmbedding.tapes w base (memory solver (result s))

/-- Run on the original ambient tapes, with separate arithmetic work tapes.
The wiring can attach output words directly to the LP mesh input slots. -/
noncomputable def ambientInTime (solver : KhachiyanBinarySolver)
    (w : RoutineTapeEmbedding.Layout (Alphabet solver Field) Γ)
    (base : ∀ j, List (Γ j)) {s : RegisterState Field} {B : ℕ}
    (loaded : ∀ t, base (w.tape t) = (memory solver s t).map (w.alphabet t).symm)
    (fits : BankFits B s) :
    (ambientRoutine solver w).Runs base (ambientResult solver w base s) (time solver B) := by
  have run := RoutineTapeEmbedding.inTime w (routine solver) base (inTime solver fits)
  rw [RoutineTapeEmbedding.tapes_eq_of_compatible w _ _ loaded] at run
  exact run

omit [DecidableEq J] in
theorem ambient_slot (solver : KhachiyanBinarySolver)
    (w : RoutineTapeEmbedding.Layout (Alphabet solver Field) Γ) (base : ∀ j, List (Γ j))
    (s : RegisterState Field) (f : Field) :
    ambientResult solver w base s (w.tape (slot f)) =
      (encodeRational ((result s).bank f)).map (w.alphabet (slot f)).symm := by
  simp [ambientResult, memory_slot]

omit [DecidableEq J] in
theorem ambient_preserves (solver : KhachiyanBinarySolver)
    (w : RoutineTapeEmbedding.Layout (Alphabet solver Field) Γ)
    (base : ∀ j, List (Γ j)) (s : RegisterState Field)
    (loaded : ∀ t, base (w.tape t) = (memory solver s t).map (w.alphabet t).symm)
    (f : Field) (hs : f ≠ .slope) (he : f ≠ .epsilon) (hw : f ≠ .work) :
    ambientResult solver w base s (w.tape (slot f)) = base (w.tape (slot f)) := by
  rw [ambient_slot, result_preserves s f hs he hw, loaded (slot f), memory_slot]

omit [DecidableEq J] in
theorem ambient_other (solver : KhachiyanBinarySolver)
    (w : RoutineTapeEmbedding.Layout (Alphabet solver Field) Γ) (base : ∀ j, List (Γ j))
    (s : RegisterState Field) (j : J) (hj : ∀ t, j ≠ w.tape t) :
    ambientResult solver w base s j = base j :=
  RoutineTapeEmbedding.tapes_other w _ _ (fun ⟨t, h⟩ => hj t h.symm)

end SharedTapes

namespace Timing

open BernsteinTiming

noncomputable def bank (B : Poly) : Poly := MvPolynomial.C (2 ^ code.length) * (B + 1)

noncomputable def time (solver : KhachiyanBinarySolver) (B : Poly) : Poly :=
  MvPolynomial.C code.length * step solver (bank B) + 1

theorem bank_eval (x : Fin 2 → ℕ) (B : Poly) :
    MvPolynomial.eval x (bank B) = width (MvPolynomial.eval x B) := by
  simp [bank, width, listHeight]

theorem time_eval (solver : KhachiyanBinarySolver) (x : Fin 2 → ℕ) (B : Poly) :
    MvPolynomial.eval x (time solver B) = RateEnvelopeInput.time solver (MvPolynomial.eval x B) := by
  simp [time, RateEnvelopeInput.time, bank_eval, step_eval]

end Timing

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateEnvelopeInput
