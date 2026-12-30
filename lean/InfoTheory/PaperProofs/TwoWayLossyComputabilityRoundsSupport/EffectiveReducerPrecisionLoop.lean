import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveCountedRationalLoop

/-! # Exact finite control for doubling while the threshold difference is negative -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.NegativeLoop

open StateTransition Turing TimedTransducer
open CountedLoop (Control)

variable {K : Type} {Γ : K → Type}

private def choose {L : Type} : Ordering → L ⊕ Control
  | .lt => .inr .enter
  | _ => .inr .exit

private def program (body : Routine Γ) (test : K) (alphabet : Γ test ≃ Bool) :
    body.Label ⊕ Control → TM2.Stmt Γ (body.Label ⊕ Control) (body.State × Bool × Bool)
  | .inl l => SharedTapeCall.program body.code (fun _ : Control => .halt) (some .test) none (.inl l)
  | .inr .test => RationalRegisterBranch.inspect test alphabet choose
  | .inr .enter => .load (fun _ => (body.initialState, false, false)) (.goto (fun _ => .inl body.entry))
  | .inr .exit => .load (fun _ => (body.finalState, false, false)) .halt

/-- Run another exact arithmetic pass only while the canonical comparison word
is negative. The program contains one copy of the arithmetic body. -/
def routine (body : Routine Γ) (test : K) (alphabet : Γ test ≃ Bool) : Routine Γ where
  Label := body.Label ⊕ Control
  State := body.State × Bool × Bool
  entry := .inr .test
  initialState := (body.initialState, false, false)
  finalState := (body.finalState, false, false)
  code := program body test alphabet

private def testing (body : Routine Γ) (state : body.State) (storage : ∀ k, List (Γ k)) :
    TM2.Cfg Γ (body.Label ⊕ Control) (body.State × Bool × Bool) :=
  ⟨some (.inr .test), (state, false, false), storage⟩

variable [DecidableEq K]

private def exitInTime (body : Routine Γ) (test : K) (alphabet : Γ test ≃ Bool)
    (state : body.State) (storage : ∀ k, List (Γ k)) (q : ℚ)
    (word : storage test = (encodeRational q).map alphabet.symm) (nonnegative : 0 ≤ q) :
    EvalsToInTime (TM2.step (routine body test alphabet).code) (testing body state storage)
      (some ((routine body test alphabet).final storage)) 2 := by
  have h := RationalRegisterBranch.inspect_encoded test alphabet
    (choose (L := body.Label)) (state, false, false) storage q word
  have hNotNeg : ¬ q < 0 := not_lt_of_ge nonnegative
  have ht : TM2.step (routine body test alphabet).code (testing body state storage) =
      some ⟨some (.inr .exit), (state, false, decide (q ≠ 0)), storage⟩ := by
    by_cases hz : q = 0 <;>
      simpa [routine, testing, program, choose, hz, hNotNeg] using congrArg some h
  exact thenRun (oneStep ht) (oneStep rfl)

private def visitInTime (body : Routine Γ) (test : K) (alphabet : Γ test ≃ Bool)
    (state : body.State) {start finish : ∀ k, List (Γ k)} {time : ℕ} (q : ℚ)
    (word : start test = (encodeRational q).map alphabet.symm) (negative : q < 0)
    (run : body.Runs start finish time) :
    EvalsToInTime (TM2.step (routine body test alphabet).code) (testing body state start)
      (some (testing body body.finalState finish)) (2 + time) := by
  have h := RationalRegisterBranch.inspect_encoded test alphabet
    (choose (L := body.Label)) (state, false, false) start q word
  have enter : TM2.step (routine body test alphabet).code (testing body state start) =
      some ⟨some (.inr .enter), (state, true, true), start⟩ := by
    simpa [routine, testing, program, choose, negative, negative.ne] using congrArg some h
  let entry := SharedTapeCall.firstConfig (some Control.test) (false, false) (body.initial start)
  have next : TM2.step (routine body test alphabet).code
      ⟨some (.inr .enter), (state, true, true), start⟩ = some entry := rfl
  have bodyRun := SharedTapeCall.firstInTimeOn body.code (fun _ : Control => .halt) (some .test) none
    (false, false) (routine body test alphabet).code (fun _ => rfl) run
  exact thenRun (thenRun (oneStep enter) (oneStep next)) bodyRun

/-- Exact timed execution up to the first nonnegative guard value. Every body
run acts on the previous concrete tape state and has the same certified bound. -/
def inTime (body : Routine Γ) (test : K) (alphabet : Γ test ≃ Bool) (state : body.State)
    (stores : ℕ → ((k : K) → List (Γ k))) (compare : ℕ → ℚ) (n time : ℕ)
    (encoding : ∀ i ≤ n, stores i test = (encodeRational (compare i)).map alphabet.symm)
    (negativeBefore : ∀ i < n, compare i < 0) (stop : 0 ≤ compare n)
    (steps : ∀ i < n, body.Runs (stores i) (stores (i + 1)) time) :
    EvalsToInTime (TM2.step (routine body test alphabet).code) (testing body state (stores 0))
      (some ((routine body test alphabet).final (stores n))) (n * (2 + time) + 2) := by
  induction n generalizing state stores compare with
  | zero =>
    simpa only [Nat.zero_mul, Nat.zero_add] using
      exitInTime body test alphabet state (stores 0) (compare 0) (encoding 0 le_rfl) stop
  | succ n ih =>
    have first := visitInTime body test alphabet state (compare 0) (encoding 0 (Nat.zero_le _))
      (negativeBefore 0 (Nat.succ_pos _)) (steps 0 (Nat.succ_pos _))
    have rest := ih body.finalState (fun i => stores (i + 1)) (fun i => compare (i + 1))
      (fun i hi => encoding _ (Nat.succ_le_succ hi)) (fun i hi => negativeBefore _ (Nat.succ_lt_succ hi))
      stop (fun i hi => steps _ (Nat.succ_lt_succ hi))
    have run := thenRun first rest
    exact enlargeTime run (by rw [Nat.succ_mul]; omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.NegativeLoop
