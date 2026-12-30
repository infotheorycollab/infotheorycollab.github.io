import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRatePenaltyRegisters

/-! # State invariants and exact order of the dual penalty visits -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RatePenaltyProducer

open RationalRegisters
open DyadicRounding (ins)

variable {R A : Type} [DecidableEq R]

structure Cursor (R A : Type) where
  registers : RegisterState R
  payload : A

structure Outer (a : Field ↪ R) (s : RegisterState R) (g : Grid) (B i : ℕ) : Prop
    extends Registers a s g B where
  remaining : s.bank (a (.inr (.remaining false))) = ((g.count false - i : ℕ) : ℚ)

structure Inner (a : Field ↪ R) (s : RegisterState R) (g : Grid) (B i j : ℕ) : Prop
    extends Outer a s g B i where
  remainingRight : s.bank (a (.inr (.remaining true))) = ((g.count true - j : ℕ) : ℚ)
  left : s.bank (a (.inr (.point false))) = g.point false i

def seed (a : Field ↪ R) (visit : ℚ × ℚ → A → A) (v : Cursor R A) : Cursor R A :=
  ⟨sequenceResult (seedCode a) v.registers, visit (0, 0) v.payload⟩

def readyCell (a : Field ↪ R) (s : RegisterState R) : RegisterState R :=
  sequenceResult (pointCode a true) s

def cell (a : Field ↪ R) (visit : ℚ × ℚ → A → A) (g : Grid) (i j : ℕ) (v : Cursor R A) : Cursor R A :=
  ⟨sequenceResult (decrementCode a true) (readyCell a v.registers),
    visit (g.point false i, g.point true j) v.payload⟩

def cells (a : Field ↪ R) (visit : ℚ × ℚ → A → A) (g : Grid) (i : ℕ) (v : Cursor R A) :
    ℕ → Cursor R A
  | 0 => v
  | j + 1 => cell a visit g i j (cells a visit g i v j)

def readyRow (a : Field ↪ R) (v : Cursor R A) : Cursor R A :=
  ⟨sequenceResult (resetCode a true) (sequenceResult (pointCode a false) v.registers), v.payload⟩

def row (a : Field ↪ R) (visit : ℚ × ℚ → A → A) (g : Grid) (i : ℕ) (v : Cursor R A) : Cursor R A :=
  let u := cells a visit g i (readyRow a v) (g.count true)
  ⟨sequenceResult (decrementCode a false) u.registers, u.payload⟩

def rows (a : Field ↪ R) (visit : ℚ × ℚ → A → A) (g : Grid) (v : Cursor R A) :
    ℕ → Cursor R A
  | 0 => v
  | i + 1 => row a visit g i (rows a visit g v i)

def result (a : Field ↪ R) (visit : ℚ × ℚ → A → A) (g : Grid) (v : Cursor R A) : Cursor R A :=
  rows a visit g (seed a visit v) (g.count false)

theorem seed_outer {a : Field ↪ R} {v : Cursor R A} {g : Grid} {B : ℕ}
    (h : Outer a v.registers g B 0) (visit : ℚ × ℚ → A → A) :
    Outer a (seed a visit v).registers g B 0 := by
  refine ⟨(seed_fits h.toRegisters).2, ?_⟩
  have he : (sequenceResult (seedCode a) v.registers).bank (a (.inr (.remaining false))) =
      v.registers.bank (a (.inr (.remaining false))) := by
    apply preserves
    intro instr hi
    simp only [seedCode, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [ins, a.apply_eq_iff_eq]
  exact he.trans h.remaining

private theorem keepPointCode {a : Field ↪ R} (s : RegisterState R) (axis : Bool) (f : Variable)
    (hi : f ≠ .index axis) (hp : f ≠ .point axis) :
    (sequenceResult (pointCode a axis) s).bank (a (.inr f)) = s.bank (a (.inr f)) := by
  apply preserves
  intro instr hm
  simp only [pointCode, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact fun he => hi (Sum.inr.inj (a.injective he))
  · exact fun he => hp (Sum.inr.inj (a.injective he))

private theorem keepResetCode {a : Field ↪ R} (s : RegisterState R) (axis : Bool) (f : Variable)
    (hf : f ≠ .remaining axis) :
    (sequenceResult (resetCode a axis) s).bank (a (.inr f)) = s.bank (a (.inr f)) := by
  apply preserves
  intro instr hm
  simp only [resetCode, List.mem_singleton] at hm
  subst instr
  exact fun he => hf (Sum.inr.inj (a.injective he))

private theorem keepDecrementCode {a : Field ↪ R} (s : RegisterState R) (axis : Bool) (f : Variable)
    (hf : f ≠ .remaining axis) :
    (sequenceResult (decrementCode a axis) s).bank (a (.inr f)) = s.bank (a (.inr f)) := by
  apply preserves
  intro instr hm
  simp only [decrementCode, List.mem_singleton] at hm
  subst instr
  exact fun he => hf (Sum.inr.inj (a.injective he))

/-- One actual client visit, with its before and after arithmetic certified. -/
structure CellFacts (a : Field ↪ R) (visit : ℚ × ℚ → A → A) (g : Grid) (B i j : ℕ)
    (v : Cursor R A) : Prop where
  prepare : Routine.validTrace (fun op s => s.next op) (Fits (width B)) (pointCode a true) v.registers
  ready : Registers a (readyCell a v.registers) g B
  left : (readyCell a v.registers).bank (a (.inr (.point false))) = g.point false i
  right : (readyCell a v.registers).bank (a (.inr (.point true))) = g.point true j
  finish : Routine.validTrace (fun op s => s.next op) (Fits (width B))
    (decrementCode a true) (readyCell a v.registers)
  endpoint : Inner a (cell a visit g i j v).registers g B i (j + 1)

theorem cellFacts {a : Field ↪ R} {visit : ℚ × ℚ → A → A} {g : Grid} {B i j : ℕ}
    {v : Cursor R A} (h : Inner a v.registers g B i j) (bound : GridFits g B) (hj : j < g.count true) :
    CellFacts a visit g B i j v := by
  let p := readyCell a v.registers
  have hPrepare := point_fits h.toOuter.toRegisters bound true (Nat.sub_le _ _) h.remainingRight
  have hLeft : p.bank (a (.inr (.point false))) = g.point false i :=
    (keepPointCode v.registers true (.point false) (by decide) (by decide)).trans h.left
  have hRight : p.bank (a (.inr (.point true))) = g.point true j := by
    have hPoint := point_value h.toOuter.toRegisters true (Nat.sub_le _ _) h.remainingRight
    rwa [show g.count true - (g.count true - j) = j by omega] at hPoint
  have hCounter : p.bank (a (.inr (.remaining true))) = ((g.count true - j : ℕ) : ℚ) :=
    (keepPointCode v.registers true (.remaining true) (by decide) (by decide)).trans h.remainingRight
  have hPos : p.bank (a (.inr (.remaining true))) = ((g.count true - (j + 1) + 1 : ℕ) : ℚ) := by
    rw [hCounter, show g.count true - (j + 1) + 1 = g.count true - j by omega]
  have hFinish := decrement_fits hPrepare.2 bound true (by omega) hPos
  refine ⟨hPrepare.1, hPrepare.2, hLeft, hRight, hFinish.1, ⟨⟨hFinish.2, ?_⟩, ?_, ?_⟩⟩
  · exact (keepDecrementCode p true (.remaining false) (by decide)).trans
      ((keepPointCode v.registers true (.remaining false) (by decide) (by decide)).trans h.remaining)
  · exact decrement_remaining hPrepare.2 true hPos
  · exact (keepDecrementCode p true (.point false) (by decide)).trans hLeft

theorem cells_inner {a : Field ↪ R} {visit : ℚ × ℚ → A → A} {g : Grid} {B i : ℕ}
    {v : Cursor R A} (h : Inner a v.registers g B i 0) (bound : GridFits g B) (j : ℕ) (hj : j ≤ g.count true) :
    Inner a (cells a visit g i v j).registers g B i j := by
  induction j with
  | zero => exact h
  | succ j ih => exact (cellFacts (ih (Nat.le_of_succ_le hj)) bound hj).endpoint

structure RowStart (a : Field ↪ R) (g : Grid) (B i : ℕ) (v : Cursor R A) : Prop where
  first : Routine.validTrace (fun op s => s.next op) (Fits (width B)) (pointCode a false) v.registers
  reset : Routine.validTrace (fun op s => s.next op) (Fits (width B)) (resetCode a true)
    (sequenceResult (pointCode a false) v.registers)
  inner : Inner a (readyRow a v).registers g B i 0

theorem rowStart {a : Field ↪ R} {g : Grid} {B i : ℕ} {v : Cursor R A}
    (h : Outer a v.registers g B i) (bound : GridFits g B) (hi : i < g.count false) :
    RowStart a g B i v := by
  let p := sequenceResult (pointCode a false) v.registers
  have hPrepare := point_fits h.toRegisters bound false (Nat.sub_le _ _) h.remaining
  have hReset := reset_fits hPrepare.2 bound true
  have hLeft : p.bank (a (.inr (.point false))) = g.point false i := by
    have he := point_value h.toRegisters false (Nat.sub_le _ _) h.remaining
    rwa [show g.count false - (g.count false - i) = i by omega] at he
  refine ⟨hPrepare.1, hReset.1, ⟨⟨hReset.2, ?_⟩, ?_, ?_⟩⟩
  · exact (keepResetCode p true (.remaining false) (by decide)).trans
      ((keepPointCode v.registers false (.remaining false) (by decide) (by decide)).trans h.remaining)
  · change (sequenceResult (resetCode a true) p).bank (a (.inr (.remaining true))) =
      ((g.count true - 0 : ℕ) : ℚ)
    simpa only [Nat.sub_zero] using reset_remaining hPrepare.2 true
  · exact (keepResetCode p true (.point false) (by decide)).trans hLeft

theorem rowFinish {a : Field ↪ R} {visit : ℚ × ℚ → A → A} {g : Grid} {B i : ℕ} {v : Cursor R A}
    (bound : GridFits g B) (hi : i < g.count false)
    (h : Inner a (cells a visit g i (readyRow a v) (g.count true)).registers g B i (g.count true)) :
    Routine.validTrace (fun op s => s.next op) (Fits (width B)) (decrementCode a false)
      (cells a visit g i (readyRow a v) (g.count true)).registers ∧
      Outer a (row a visit g i v).registers g B (i + 1) := by
  have hp := h.remaining
  rw [show g.count false - i = g.count false - (i + 1) + 1 by omega] at hp
  have hFinish := decrement_fits h.toOuter.toRegisters bound false (by omega) hp
  exact ⟨hFinish.1, ⟨hFinish.2, decrement_remaining h.toOuter.toRegisters false hp⟩⟩

theorem rows_outer {a : Field ↪ R} {visit : ℚ × ℚ → A → A} {g : Grid} {B : ℕ}
    {v : Cursor R A} (h : Outer a v.registers g B 0) (bound : GridFits g B)
    (i : ℕ) (hi : i ≤ g.count false) :
    Outer a (rows a visit g v i).registers g B i := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have hInit := rowStart (ih (Nat.le_of_succ_le hi)) bound hi
    exact (rowFinish bound hi (cells_inner hInit.inner bound (g.count true) le_rfl)).2

private theorem cells_payload (a : Field ↪ R) (visit : ℚ × ℚ → A → A) (g : Grid) (i : ℕ)
    (v : Cursor R A) (j : ℕ) :
    (cells a visit g i v j).payload =
      ((List.range j).map (fun k => (g.point false i, g.point true k))).foldl (fun x p => visit p x) v.payload := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [cells, cell, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

private theorem rows_payload (a : Field ↪ R) (visit : ℚ × ℚ → A → A) (g : Grid) (v : Cursor R A) (i : ℕ) :
    (rows a visit g v i).payload =
      ((List.range i).flatMap g.row).foldl (fun x p => visit p x) v.payload := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_append]
    change (cells a visit g i (readyRow a (rows a visit g v i)) (g.count true)).payload = _
    rw [cells_payload]
    change (g.row i).foldl (fun x p => visit p x) (rows a visit g v i).payload = _
    rw [ih]

theorem result_payload (a : Field ↪ R) (visit : ℚ × ℚ → A → A) (g : Grid) (v : Cursor R A) :
    (result a visit g v).payload = g.points.foldl (fun x p => visit p x) v.payload := by
  simpa only [result, Grid.points, List.foldl_cons, seed] using rows_payload a visit g (seed a visit v) (g.count false)

theorem result_request_payload (a : Field ↪ R) (visit : ℚ × ℚ → A → A) (I : RationalTwoWayInput)
    (v : Cursor R A) :
    (result a visit (Grid.forInput I) v).payload = I.solverRequestPoints.foldl (fun x p => visit p x) v.payload := by
  rw [result_payload, Grid.forInput_points]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RatePenaltyProducer
