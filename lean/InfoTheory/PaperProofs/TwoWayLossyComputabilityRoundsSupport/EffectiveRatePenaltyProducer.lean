import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRatePenaltyTraversal
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveCountedRationalLoop
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRoutineTapeEmbedding

/-! # A finite timed producer of the exact ordered dual-grid penalties -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RatePenaltyProducer

open RationalRegisters Turing

variable {R A J : Type} [DecidableEq R] [Fintype R] [DecidableEq J] {Γ : J → Type}

/-- The controller's wired register tapes and the client's remaining ambient tapes. -/
noncomputable def store (solver : KhachiyanBinarySolver)
    (wire : RoutineTapeEmbedding.Layout (Alphabet solver R) Γ)
    (context : A → ∀ j, List (Γ j)) (v : Cursor R A) : ∀ j, List (Γ j) :=
  RoutineTapeEmbedding.tapes wire (context v.payload) (memory solver v.registers)

/-- A concrete client visit starts with both canonical penalty words installed.
It may alter the remaining tapes while returning the grid controller tapes intact. -/
structure Client (solver : KhachiyanBinarySolver) (wire : RoutineTapeEmbedding.Layout (Alphabet solver R) Γ)
    (context : A → ∀ j, List (Γ j)) (a : Field ↪ R) (g : Grid) (B : ℕ)
    (visit : ℚ × ℚ → A → A) where
  routine : Routine Γ
  time : ℕ
  run : ∀ v : Cursor R A, ∀ p : ℚ × ℚ, p ∈ g.points → Registers a v.registers g B →
    v.registers.bank (a (.inr (.point false))) = p.1 →
    v.registers.bank (a (.inr (.point true))) = p.2 →
    routine.Runs (store solver wire context v)
      (store solver wire context ⟨v.registers, visit p v.payload⟩) time

private def arithmetic (solver : KhachiyanBinarySolver) (wire : RoutineTapeEmbedding.Layout (Alphabet solver R) Γ)
    (code : List (Instruction R)) : Routine Γ :=
  RoutineTapeEmbedding.routine wire (RationalRegisters.routine solver code)

private noncomputable def arithmeticInTime (solver : KhachiyanBinarySolver)
    (wire : RoutineTapeEmbedding.Layout (Alphabet solver R) Γ)
    (context : A → ∀ j, List (Γ j)) (code : List (Instruction R)) (v : Cursor R A) {B : ℕ}
    (trace : Routine.validTrace (fun i s => s.next i) (Fits (width B)) code v.registers) :
    (arithmetic solver wire code).Runs (store solver wire context v)
      (store solver wire context ⟨sequenceResult code v.registers, v.payload⟩)
      (code.length * stepBudget solver (width B) + 1) :=
  RoutineTapeEmbedding.inTime wire _ (context v.payload)
    (sequenceInPolynomialTime solver code v.registers trace)

omit [DecidableEq R] [Fintype R] [DecidableEq J] in
private theorem counter_word (solver : KhachiyanBinarySolver)
    (wire : RoutineTapeEmbedding.Layout (Alphabet solver R) Γ)
    (context : A → ∀ j, List (Γ j)) (v : Cursor R A) (counter : R) (k : ℕ)
    (h : v.registers.bank counter = (k : ℚ)) :
    store solver wire context v (wire.tape (slot counter)) =
      (encodeRational (k : ℚ)).map (wire.alphabet (slot counter)).symm := by
  rw [store, RoutineTapeEmbedding.tapes_at, memory_slot, h]

private def cellRoutine (solver : KhachiyanBinarySolver) (wire : RoutineTapeEmbedding.Layout (Alphabet solver R) Γ)
    (a : Field ↪ R) (client : Routine Γ) : Routine Γ :=
  (arithmetic solver wire (pointCode a true)).followedBy
    (client.followedBy (arithmetic solver wire (decrementCode a true)))

def oneInstruction (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ := stepBudget solver (width B) + 1

def twoInstructions (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ := 2 * stepBudget solver (width B) + 1

def cellTime (solver : KhachiyanBinarySolver) (B visitTime : ℕ) : ℕ :=
  twoInstructions solver B + (visitTime + oneInstruction solver B)

variable {solver : KhachiyanBinarySolver} {wire : RoutineTapeEmbedding.Layout (Alphabet solver R) Γ}
  {context : A → ∀ j, List (Γ j)} {a : Field ↪ R} {g : Grid} {B : ℕ}
  {visit : ℚ × ℚ → A → A}

private noncomputable def cellInTime (client : Client solver wire context a g B visit)
    (bound : GridFits g B) {i j : ℕ} {v : Cursor R A} (h : Inner a v.registers g B i j)
    (hi : i < g.count false) (hj : j < g.count true) :
    (cellRoutine solver wire a client.routine).Runs (store solver wire context v)
      (store solver wire context (cell a visit g i j v)) (cellTime solver B client.time) := by
  have facts := cellFacts (visit := visit) h bound hj
  let r := readyCell a v.registers
  let p := (g.point false i, g.point true j)
  have prepare := arithmeticInTime solver wire context (pointCode a true) v facts.prepare
  have send := client.run ⟨r, v.payload⟩ p (g.point_mem hi hj) facts.ready facts.left facts.right
  have finish := arithmeticInTime solver wire context (decrementCode a true) ⟨r, visit p v.payload⟩ facts.finish
  have run := Routine.followedByInTime _ _ prepare (Routine.followedByInTime _ _ send finish)
  simpa only [cellRoutine, cell, cellTime, twoInstructions, oneInstruction, pointCode, decrementCode,
    List.length_cons, List.length_nil, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.one_mul] using run

private def innerRoutine (solver : KhachiyanBinarySolver) (wire : RoutineTapeEmbedding.Layout (Alphabet solver R) Γ)
    (a : Field ↪ R) (client : Routine Γ) : Routine Γ :=
  let counter := slot (solver := solver) (a (.inr (.remaining true)))
  CountedLoop.routine (cellRoutine solver wire a client) (wire.tape counter) (wire.alphabet counter)

def innerTime (solver : KhachiyanBinarySolver) (g : Grid) (B visitTime : ℕ) : ℕ :=
  g.count true * (2 + cellTime solver B visitTime) + 2

private noncomputable def innerInTime (client : Client solver wire context a g B visit)
    (bound : GridFits g B) {i : ℕ} {v : Cursor R A} (h : Inner a v.registers g B i 0) (hi : i < g.count false) :
    (innerRoutine solver wire a client.routine).Runs (store solver wire context v)
      (store solver wire context (cells a visit g i v (g.count true))) (innerTime solver g B client.time) := by
  let n := g.count true
  let counter := slot (solver := solver) (a (.inr (.remaining true)))
  let cursor := fun k : ℕ => cells a visit g i v (n - k)
  let snapshots := fun k => store solver wire context (cursor k)
  have words (k : ℕ) (hk : k ≤ n) : snapshots k (wire.tape counter) =
      (encodeRational (k : ℚ)).map (wire.alphabet counter).symm := by
    have hm := cells_inner (visit := visit) h bound (n - k) (Nat.sub_le _ _)
    have he : g.count true - (n - k) = k := by dsimp [n] at *; omega
    have hw := hm.remainingRight
    rw [he] at hw
    exact counter_word solver wire context (cursor k) (a (.inr (.remaining true))) k hw
  have runs (k : ℕ) (hk : k < n) :
      (cellRoutine solver wire a client.routine).Runs (snapshots (k + 1)) (snapshots k)
        (cellTime solver B client.time) := by
    have hj : n - (k + 1) < n := by omega
    have hm := cells_inner (visit := visit) h bound (n - (k + 1)) (Nat.sub_le _ _)
    have he : n - k = n - (k + 1) + 1 := by omega
    change (cellRoutine solver wire a client.routine).Runs
      (store solver wire context (cells a visit g i v (n - (k + 1))))
      (store solver wire context (cells a visit g i v (n - k))) _
    rw [he]
    exact cellInTime client bound hm hi hj
  have run := CountedLoop.inTime (cellRoutine solver wire a client.routine) (wire.tape counter)
    (wire.alphabet counter) snapshots (fun _ => cellTime solver B client.time) n
    (cellTime solver B client.time) words runs (fun _ _ => le_rfl)
  simpa only [innerRoutine, innerTime, snapshots, cursor, Nat.sub_self, Nat.sub_zero, cells] using run

private def rowRoutine (solver : KhachiyanBinarySolver) (wire : RoutineTapeEmbedding.Layout (Alphabet solver R) Γ)
    (a : Field ↪ R) (client : Routine Γ) : Routine Γ :=
  (arithmetic solver wire (pointCode a false)).followedBy
    ((arithmetic solver wire (resetCode a true)).followedBy
      ((innerRoutine solver wire a client).followedBy (arithmetic solver wire (decrementCode a false))))

def rowTime (solver : KhachiyanBinarySolver) (g : Grid) (B visitTime : ℕ) : ℕ :=
  twoInstructions solver B +
    (oneInstruction solver B + (innerTime solver g B visitTime + oneInstruction solver B))

private noncomputable def rowInTime (client : Client solver wire context a g B visit) (bound : GridFits g B)
    {i : ℕ} {v : Cursor R A} (h : Outer a v.registers g B i) (hi : i < g.count false) :
    (rowRoutine solver wire a client.routine).Runs (store solver wire context v)
      (store solver wire context (row a visit g i v)) (rowTime solver g B client.time) := by
  have start := rowStart h bound hi
  let p := sequenceResult (pointCode a false) v.registers
  let w := cells a visit g i (readyRow a v) (g.count true)
  have prepare := arithmeticInTime solver wire context (pointCode a false) v start.first
  have reset := arithmeticInTime solver wire context (resetCode a true) ⟨p, v.payload⟩ start.reset
  have inner := innerInTime client bound start.inner hi
  have hEnd := rowFinish (visit := visit) bound hi (cells_inner (visit := visit) start.inner bound (g.count true) le_rfl)
  have finish := arithmeticInTime solver wire context (decrementCode a false) w hEnd.1
  have run := Routine.followedByInTime _ _ prepare
    (Routine.followedByInTime _ _ reset (Routine.followedByInTime _ _ inner finish))
  simpa only [rowRoutine, row, rowTime, twoInstructions, oneInstruction, pointCode, resetCode, decrementCode,
    List.length_cons, List.length_nil, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.one_mul] using run

private def outerRoutine (solver : KhachiyanBinarySolver) (wire : RoutineTapeEmbedding.Layout (Alphabet solver R) Γ)
    (a : Field ↪ R) (client : Routine Γ) : Routine Γ :=
  let counter := slot (solver := solver) (a (.inr (.remaining false)))
  CountedLoop.routine (rowRoutine solver wire a client) (wire.tape counter) (wire.alphabet counter)

def outerTime (solver : KhachiyanBinarySolver) (g : Grid) (B visitTime : ℕ) : ℕ :=
  g.count false * (2 + rowTime solver g B visitTime) + 2

private noncomputable def outerInTime (client : Client solver wire context a g B visit)
    (bound : GridFits g B) {v : Cursor R A} (h : Outer a v.registers g B 0) :
    (outerRoutine solver wire a client.routine).Runs (store solver wire context v)
      (store solver wire context (rows a visit g v (g.count false))) (outerTime solver g B client.time) := by
  let n := g.count false
  let counter := slot (solver := solver) (a (.inr (.remaining false)))
  let cursor := fun k : ℕ => rows a visit g v (n - k)
  let snapshots := fun k => store solver wire context (cursor k)
  have words (k : ℕ) (hk : k ≤ n) : snapshots k (wire.tape counter) =
      (encodeRational (k : ℚ)).map (wire.alphabet counter).symm := by
    have hm := rows_outer (visit := visit) h bound (n - k) (Nat.sub_le _ _)
    have he : g.count false - (n - k) = k := by dsimp [n] at *; omega
    have hw := hm.remaining
    rw [he] at hw
    exact counter_word solver wire context (cursor k) (a (.inr (.remaining false))) k hw
  have runs (k : ℕ) (hk : k < n) :
      (rowRoutine solver wire a client.routine).Runs (snapshots (k + 1)) (snapshots k)
        (rowTime solver g B client.time) := by
    have hi : n - (k + 1) < n := by omega
    have hm := rows_outer (visit := visit) h bound (n - (k + 1)) (Nat.sub_le _ _)
    have he : n - k = n - (k + 1) + 1 := by omega
    change (rowRoutine solver wire a client.routine).Runs
      (store solver wire context (rows a visit g v (n - (k + 1))))
      (store solver wire context (rows a visit g v (n - k))) _
    rw [he]
    exact rowInTime client bound hm hi
  have run := CountedLoop.inTime (rowRoutine solver wire a client.routine) (wire.tape counter)
    (wire.alphabet counter) snapshots (fun _ => rowTime solver g B client.time) n
    (rowTime solver g B client.time) words runs (fun _ _ => le_rfl)
  simpa only [outerRoutine, outerTime, snapshots, cursor, Nat.sub_self, Nat.sub_zero, rows] using run

/-- The exact seed call is followed by both input-sized counted loops. The grid
point at indices zero and zero is still visited as part of the rectangular product. -/
def routine (solver : KhachiyanBinarySolver) (wire : RoutineTapeEmbedding.Layout (Alphabet solver R) Γ)
    (a : Field ↪ R) (client : Routine Γ) : Routine Γ :=
  (arithmetic solver wire (seedCode a)).followedBy (client.followedBy (outerRoutine solver wire a client))

def budget (solver : KhachiyanBinarySolver) (g : Grid) (B visitTime : ℕ) : ℕ :=
  twoInstructions solver B + (visitTime + outerTime solver g B visitTime)

/-- Run the loaded dual-grid producer. The only client premise is one timed
call with the two supplied penalty words, never a premise about a whole batch. -/
noncomputable def inTime (client : Client solver wire context a g B visit) (bound : GridFits g B)
    {v : Cursor R A} (h : Outer a v.registers g B 0) :
    (routine solver wire a client.routine).Runs (store solver wire context v)
      (store solver wire context (result a visit g v)) (budget solver g B client.time) := by
  have hs := seed_fits h.toRegisters
  let prepared := sequenceResult (seedCode a) v.registers
  have prepare := arithmeticInTime solver wire context (seedCode a) v hs.1
  have send := client.run ⟨prepared, v.payload⟩ (0, 0) g.seed_mem hs.2
    (seed_zero h.toRegisters false) (seed_zero h.toRegisters true)
  have outer := outerInTime client bound (seed_outer h visit)
  have run := Routine.followedByInTime _ _ prepare (Routine.followedByInTime _ _ send outer)
  simpa only [routine, result, budget, twoInstructions, seedCode, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, seed] using run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RatePenaltyProducer
