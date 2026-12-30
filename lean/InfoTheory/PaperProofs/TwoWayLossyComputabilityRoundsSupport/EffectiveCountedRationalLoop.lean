import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalPrimitiveControl
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterControl

/-! # Counted execution of a fixed rational-register routine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.CountedLoop

open StateTransition Turing TimedTransducer

inductive Control where
  | test | enter | exit
  deriving DecidableEq

instance : Fintype Control := ⟨{.test, .enter, .exit}, by intro label; cases label <;> simp⟩

variable {K : Type} {Γ : K → Type}

private def afterTest {L : Type} : Ordering → L ⊕ Control
  | .gt => .inr .enter
  | _ => .inr .exit

private def program (body : Routine Γ) (counter : K) (alphabet : Γ counter ≃ Bool) :
    body.Label ⊕ Control → TM2.Stmt Γ (body.Label ⊕ Control) (body.State × Bool × Bool)
  | .inl l => SharedTapeCall.program body.code (fun _ : Control => .halt) (some .test) none (.inl l)
  | .inr .test => RationalRegisterBranch.inspect counter alphabet afterTest
  | .inr .enter => .load (fun _ => (body.initialState, false, false)) (.goto (fun _ => .inl body.entry))
  | .inr .exit => .load (fun _ => (body.finalState, false, false)) .halt

/-- The body decrements the counter before returning. The whole loop has one
fixed copy of the body and three control labels, independent of the count. -/
def routine (body : Routine Γ) (counter : K) (alphabet : Γ counter ≃ Bool) : Routine Γ where
  Label := body.Label ⊕ Control
  State := body.State × Bool × Bool
  entry := .inr .test
  initialState := (body.initialState, false, false)
  finalState := (body.finalState, false, false)
  code := program body counter alphabet

private def testing (body : Routine Γ) (state : body.State) (storage : ∀ k, List (Γ k)) :
    TM2.Cfg Γ (body.Label ⊕ Control) (body.State × Bool × Bool) :=
  ⟨some (.inr .test), (state, false, false), storage⟩

variable [DecidableEq K]

private def exitInTime (body : Routine Γ) (counter : K) (alphabet : Γ counter ≃ Bool)
    (state : body.State) (storage : ∀ k, List (Γ k))
    (word : storage counter = (encodeRational 0).map alphabet.symm) :
    EvalsToInTime (TM2.step (routine body counter alphabet).code) (testing body state storage)
      (some ((routine body counter alphabet).final storage)) 2 := by
  have h := RationalRegisterBranch.inspect_encoded counter alphabet
    (afterTest (L := body.Label)) (state, false, false) storage 0 word
  have ht : TM2.step (routine body counter alphabet).code (testing body state storage) =
      some ⟨some (.inr .exit), (state, false, false), storage⟩ := by
    simpa [routine, testing, program, afterTest] using congrArg some h
  exact thenRun (oneStep ht) (oneStep rfl)

private def visitInTime (body : Routine Γ) (counter : K) (alphabet : Γ counter ≃ Bool)
    (state : body.State) {start finish : ∀ k, List (Γ k)} {n time : ℕ}
    (word : start counter = (encodeRational ((n + 1 : ℕ) : ℚ)).map alphabet.symm)
    (run : body.Runs start finish time) :
    EvalsToInTime (TM2.step (routine body counter alphabet).code) (testing body state start)
      (some (testing body body.finalState finish)) (2 + time) := by
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have h := RationalRegisterBranch.inspect_encoded counter alphabet
    (afterTest (L := body.Label)) (state, false, false) start ((n + 1 : ℕ) : ℚ) word
  have ht : TM2.step (routine body counter alphabet).code (testing body state start) =
      some ⟨some (.inr .enter), (state, false, true), start⟩ := by
    simpa [routine, testing, program, afterTest, ne_of_gt hpos, not_lt_of_ge hpos.le] using congrArg some h
  have hb := SharedTapeCall.firstInTimeOn body.code (fun _ : Control => .halt)
    (some .test) none (false, false) (program body counter alphabet) (fun _ => rfl) run
  have hEntry : TM2.step (routine body counter alphabet).code
      ⟨some (.inr .enter), (state, false, true), start⟩ =
        some (SharedTapeCall.firstConfig (some Control.test) (false, false) (body.initial start)) := rfl
  exact thenRun (thenRun (oneStep ht) (oneStep hEntry)) hb

private def cost (visitTime : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | n + 1 => 2 + visitTime n + cost visitTime n

private def fromTestInTime (body : Routine Γ) (counter : K) (alphabet : Γ counter ≃ Bool)
    (storage : ℕ → ∀ k, List (Γ k)) (visitTime : ℕ → ℕ) (n : ℕ)
    (words : ∀ i ≤ n, storage i counter = (encodeRational (i : ℚ)).map alphabet.symm)
    (runs : ∀ i < n, body.Runs (storage (i + 1)) (storage i) (visitTime i))
    (state : body.State) :
    EvalsToInTime (TM2.step (routine body counter alphabet).code)
      (testing body state (storage n)) (some ((routine body counter alphabet).final (storage 0)))
      (cost visitTime n) := by
  induction n generalizing state with
  | zero => exact exitInTime body counter alphabet state (storage 0) (words 0 le_rfl)
  | succ n ih =>
    exact thenRun (visitInTime body counter alphabet state (words (n + 1) le_rfl)
      (runs n (Nat.lt_succ_self n))) (ih (fun i hi => words i (Nat.le_succ_of_le hi))
        (fun i hi => runs i (Nat.lt_succ_of_lt hi)) body.finalState)

private theorem cost_le (visitTime : ℕ → ℕ) (n bound : ℕ)
    (h : ∀ i < n, visitTime i ≤ bound) : cost visitTime n ≤ n * (2 + bound) + 2 := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    have hi := h n (Nat.lt_succ_self n)
    have ht := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    simp only [cost, Nat.succ_mul]
    omega

/-- From a canonical natural counter, iterate the exact body refinement by
fixed finite control. The bound includes the tests and re-entry overhead. -/
def inTime (body : Routine Γ) (counter : K) (alphabet : Γ counter ≃ Bool)
    (storage : ℕ → ∀ k, List (Γ k)) (visitTime : ℕ → ℕ) (n bound : ℕ)
    (words : ∀ i ≤ n, storage i counter = (encodeRational (i : ℚ)).map alphabet.symm)
    (runs : ∀ i < n, body.Runs (storage (i + 1)) (storage i) (visitTime i))
    (h : ∀ i < n, visitTime i ≤ bound) :
    (routine body counter alphabet).Runs (storage n) (storage 0) (n * (2 + bound) + 2) :=
  enlargeTime (fromTestInTime body counter alphabet storage visitTime n words runs body.initialState)
    (cost_le visitTime n bound h)

private def exitNonpositiveInTime (body : Routine Γ) (counter : K) (alphabet : Γ counter ≃ Bool)
    (state : body.State) (storage : ∀ k, List (Γ k)) {q : ℚ} (hq : q ≤ 0)
    (word : storage counter = (encodeRational q).map alphabet.symm) :
    EvalsToInTime (TM2.step (routine body counter alphabet).code) (testing body state storage)
      (some ((routine body counter alphabet).final storage)) 2 := by
  by_cases heq : q = 0
  · subst q
    exact exitInTime body counter alphabet state storage word
  · have hneg := lt_of_le_of_ne hq heq
    have h := RationalRegisterBranch.inspect_encoded counter alphabet
      (afterTest (L := body.Label)) (state, false, false) storage q word
    have ht : TM2.step (routine body counter alphabet).code (testing body state storage) =
        some ⟨some (.inr .exit), (state, true, true), storage⟩ := by
      simpa [routine, testing, program, afterTest, hneg, heq] using congrArg some h
    exact thenRun (oneStep ht) (oneStep rfl)

private def visitPositiveInTime (body : Routine Γ) (counter : K) (alphabet : Γ counter ≃ Bool)
    (state : body.State) {start finish : ∀ k, List (Γ k)} {time : ℕ} {q : ℚ} (hq : 0 < q)
    (word : start counter = (encodeRational q).map alphabet.symm)
    (run : body.Runs start finish time) :
    EvalsToInTime (TM2.step (routine body counter alphabet).code) (testing body state start)
      (some (testing body body.finalState finish)) (2 + time) := by
  have h := RationalRegisterBranch.inspect_encoded counter alphabet
    (afterTest (L := body.Label)) (state, false, false) start q word
  have ht : TM2.step (routine body counter alphabet).code (testing body state start) =
      some ⟨some (.inr .enter), (state, false, true), start⟩ := by
    simpa [routine, testing, program, afterTest, ne_of_gt hq, not_lt_of_ge hq.le] using congrArg some h
  have hb := SharedTapeCall.firstInTimeOn body.code (fun _ : Control => .halt)
    (some .test) none (false, false) (program body counter alphabet) (fun _ => rfl) run
  have hEntry : TM2.step (routine body counter alphabet).code
      ⟨some (.inr .enter), (state, false, true), start⟩ =
        some (SharedTapeCall.firstConfig (some Control.test) (false, false) (body.initial start)) := rfl
  exact thenRun (thenRun (oneStep ht) (oneStep hEntry)) hb

private def fromGuardInTime (body : Routine Γ) (counter : K) (alphabet : Γ counter ≃ Bool)
    (storage : ℕ → ∀ k, List (Γ k)) (value : ℕ → ℚ) (visitTime : ℕ → ℕ) (n : ℕ)
    (stop : value 0 ≤ 0) (positive : ∀ i < n, 0 < value (i + 1))
    (words : ∀ i ≤ n, storage i counter = (encodeRational (value i)).map alphabet.symm)
    (runs : ∀ i < n, body.Runs (storage (i + 1)) (storage i) (visitTime i))
    (state : body.State) :
    EvalsToInTime (TM2.step (routine body counter alphabet).code)
      (testing body state (storage n)) (some ((routine body counter alphabet).final (storage 0)))
      (cost visitTime n) := by
  induction n generalizing state with
  | zero => exact exitNonpositiveInTime body counter alphabet state (storage 0) stop (words 0 le_rfl)
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    exact thenRun (visitPositiveInTime body counter alphabet state (positive n hn) (words (n + 1) le_rfl)
      (runs n hn)) (ih (fun i hi => positive i (Nat.lt_succ_of_lt hi))
        (fun i hi => words i (Nat.le_succ_of_le hi))
        (fun i hi => runs i (Nat.lt_succ_of_lt hi)) body.finalState)

/-- The same finite loop accepts any positive canonical rational guard in each visited
configuration and exits on a nonpositive final guard. -/
def inTimeWithPositiveGuard (body : Routine Γ) (counter : K) (alphabet : Γ counter ≃ Bool)
    (storage : ℕ → ∀ k, List (Γ k)) (value : ℕ → ℚ) (visitTime : ℕ → ℕ) (n bound : ℕ)
    (stop : value 0 ≤ 0) (positive : ∀ i < n, 0 < value (i + 1))
    (words : ∀ i ≤ n, storage i counter = (encodeRational (value i)).map alphabet.symm)
    (runs : ∀ i < n, body.Runs (storage (i + 1)) (storage i) (visitTime i))
    (h : ∀ i < n, visitTime i ≤ bound) :
    (routine body counter alphabet).Runs (storage n) (storage 0) (n * (2 + bound) + 2) :=
  enlargeTime (fromGuardInTime body counter alphabet storage value visitTime n stop positive words runs
    body.initialState) (cost_le visitTime n bound h)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.CountedLoop
