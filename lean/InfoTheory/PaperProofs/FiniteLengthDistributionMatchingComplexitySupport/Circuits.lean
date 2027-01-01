module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Circuits

open Finset

/-!
# Operational Bounded-Fan-In Boolean Circuits and Threshold Circuits

Combinational DAGs of fan-in-2 Boolean gates (`BCircuit`) and unweighted ±1-threshold
gates (`TCircuit`), with structural evaluation, depth, gate/wire count, and wired
input-bit read sets. Every circuit evaluates to its exact Boolean function.
-/

/-- A fan-in-2 Boolean gate referencing wire indices by natural number. -/
inductive GateOp where
  | const (b : Bool)
  | not (i : ℕ)
  | and (i j : ℕ)
  | or (i j : ℕ)
  | xor (i j : ℕ)
  deriving DecidableEq, Repr

/-- Acyclicity bound: all inputs of a gate lie strictly below `k`. -/
def GateOp.Valid (k : ℕ) : GateOp → Prop
  | .const _ => True
  | .not i => i < k
  | .and i j => i < k ∧ j < k
  | .or i j => i < k ∧ j < k
  | .xor i j => i < k ∧ j < k

/-- Remap wire indices in a gate operation. -/
def GateOp.map (f : ℕ → ℕ) : GateOp → GateOp
  | .const b => .const b
  | .not i => .not (f i)
  | .and i j => .and (f i) (f j)
  | .or i j => .or (f i) (f j)
  | .xor i j => .xor (f i) (f j)

theorem GateOp.Valid.map {k k' : ℕ} {op : GateOp} {f : ℕ → ℕ}
    (hv : op.Valid k) (hf : ∀ i < k, f i < k') : (op.map f).Valid k' := by
  cases op with
  | const _ => trivial
  | not i => exact hf i hv
  | and i j => exact ⟨hf i hv.1, hf j hv.2⟩
  | or i j => exact ⟨hf i hv.1, hf j hv.2⟩
  | xor i j => exact ⟨hf i hv.1, hf j hv.2⟩

/-- A fan-in-2 Boolean circuit with `n` input wires, `g` internal gates, and `m` output wires.
Wire indices `0 .. n-1` are primary inputs; wire index `n + k` is the output of gate `k`. -/
structure BCircuit (n m : ℕ) where
  g : ℕ
  gates : Fin g → GateOp
  valid : ∀ k : Fin g, (gates k).Valid (n + k.val)
  out : Fin m → Fin (n + g)

namespace BCircuit

variable {n m k : ℕ}

/-- Total gate count (work) of a fan-in-2 Boolean circuit. -/
def size (c : BCircuit n m) : ℕ := c.g

/-- Evaluate a single gate given wire values below `w`. -/
def evalGate (op : GateOp) (val : ℕ → Bool) : Bool :=
  match op with
  | .const b => b
  | .not i => !(val i)
  | .and i j => val i && val j
  | .or i j => val i || val j
  | .xor i j => xor (val i) (val j)

/-- Compute the depth of a single gate given wire depths below `w`. -/
def depthGate (op : GateOp) (dep : ℕ → ℕ) : ℕ :=
  match op with
  | .const _ => 0
  | .not i => 1 + dep i
  | .and i j => 1 + max (dep i) (dep j)
  | .or i j => 1 + max (dep i) (dep j)
  | .xor i j => 1 + max (dep i) (dep j)

/-- Compute the wired read set of a single gate given wire read sets below `w`. -/
def readGate {n : ℕ} (op : GateOp) (rd : ℕ → Finset (Fin n)) : Finset (Fin n) :=
  match op with
  | .const _ => ∅
  | .not i => rd i
  | .and i j => rd i ∪ rd j
  | .or i j => rd i ∪ rd j
  | .xor i j => rd i ∪ rd j

/-- Structural evaluation of wire `w` on input `x` (returns `false` out of range). -/
def wireVal (c : BCircuit n m) (x : Fin n → Bool) : ℕ → Bool
  | w =>
    if h : w < n then x ⟨w, h⟩
    else if h2 : w < n + c.g then
      let idx : Fin c.g := ⟨w - n, by omega⟩
      have hv := c.valid idx
      have hidx : n + idx.val = w := by dsimp [idx]; omega
      match hg : c.gates idx with
      | .const b => b
      | .not i =>
        have : i < w := by rw [hidx, hg] at hv; exact hv
        !(c.wireVal x i)
      | .and i j =>
        have : i < w ∧ j < w := by rw [hidx, hg] at hv; exact hv
        c.wireVal x i && c.wireVal x j
      | .or i j =>
        have : i < w ∧ j < w := by rw [hidx, hg] at hv; exact hv
        c.wireVal x i || c.wireVal x j
      | .xor i j =>
        have : i < w ∧ j < w := by rw [hidx, hg] at hv; exact hv
        xor (c.wireVal x i) (c.wireVal x j)
    else false
termination_by w => w

/-- Structural depth (longest input-to-wire gate path) of wire `w`. -/
def wireDepth (c : BCircuit n m) : ℕ → ℕ
  | w =>
    if _ : w < n then 0
    else if h2 : w < n + c.g then
      let idx : Fin c.g := ⟨w - n, by omega⟩
      have hv := c.valid idx
      have hidx : n + idx.val = w := by dsimp [idx]; omega
      match hg : c.gates idx with
      | .const _ => 0
      | .not i =>
        have : i < w := by rw [hidx, hg] at hv; exact hv
        1 + c.wireDepth i
      | .and i j =>
        have : i < w ∧ j < w := by rw [hidx, hg] at hv; exact hv
        1 + max (c.wireDepth i) (c.wireDepth j)
      | .or i j =>
        have : i < w ∧ j < w := by rw [hidx, hg] at hv; exact hv
        1 + max (c.wireDepth i) (c.wireDepth j)
      | .xor i j =>
        have : i < w ∧ j < w := by rw [hidx, hg] at hv; exact hv
        1 + max (c.wireDepth i) (c.wireDepth j)
    else 0
termination_by w => w

/-- Wired input-bit read set of wire `w`. -/
def wireRead (c : BCircuit n m) : ℕ → Finset (Fin n)
  | w =>
    if h : w < n then {⟨w, h⟩}
    else if h2 : w < n + c.g then
      let idx : Fin c.g := ⟨w - n, by omega⟩
      have hv := c.valid idx
      have hidx : n + idx.val = w := by dsimp [idx]; omega
      match hg : c.gates idx with
      | .const _ => ∅
      | .not i =>
        have : i < w := by rw [hidx, hg] at hv; exact hv
        c.wireRead i
      | .and i j =>
        have : i < w ∧ j < w := by rw [hidx, hg] at hv; exact hv
        c.wireRead i ∪ c.wireRead j
      | .or i j =>
        have : i < w ∧ j < w := by rw [hidx, hg] at hv; exact hv
        c.wireRead i ∪ c.wireRead j
      | .xor i j =>
        have : i < w ∧ j < w := by rw [hidx, hg] at hv; exact hv
        c.wireRead i ∪ c.wireRead j
    else ∅
termination_by w => w

theorem wireVal_input (c : BCircuit n m) (x : Fin n → Bool) {w : ℕ} (h : w < n) :
    c.wireVal x w = x ⟨w, h⟩ := by
  rw [wireVal, dite_eq_left h]

theorem wireVal_gate (c : BCircuit n m) (x : Fin n → Bool) {w : ℕ}
    (hn : ¬ w < n) (hw : w < n + c.g) :
    c.wireVal x w = evalGate (c.gates ⟨w - n, by omega⟩) (c.wireVal x) := by
  rw [wireVal, dite_eq_right hn, dite_eq_left hw]
  dsimp only; split <;> simp [evalGate, *]

theorem wireDepth_input (c : BCircuit n m) {w : ℕ} (h : w < n) :
    c.wireDepth w = 0 := by
  rw [wireDepth, dite_eq_left h]

theorem wireDepth_gate (c : BCircuit n m) {w : ℕ} (hn : ¬ w < n) (hw : w < n + c.g) :
    c.wireDepth w = depthGate (c.gates ⟨w - n, by omega⟩) c.wireDepth := by
  rw [wireDepth, dite_eq_right hn, dite_eq_left hw]
  dsimp only; split <;> simp [depthGate, *]

theorem wireRead_input (c : BCircuit n m) {w : ℕ} (h : w < n) :
    c.wireRead w = {⟨w, h⟩} := by
  rw [wireRead, dite_eq_left h]

theorem wireRead_gate (c : BCircuit n m) {w : ℕ} (hn : ¬ w < n) (hw : w < n + c.g) :
    c.wireRead w = readGate (c.gates ⟨w - n, by omega⟩) c.wireRead := by
  rw [wireRead, dite_eq_right hn, dite_eq_left hw]
  dsimp only; split <;> simp [readGate, *]

/-- Functional evaluation of a circuit on an `n`-bit input. -/
def eval (c : BCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => c.wireVal x (c.out i).val

/-- Parallel depth of a circuit. -/
def depth (c : BCircuit n m) : ℕ :=
  univ.sup fun i : Fin m => c.wireDepth (c.out i).val

/-- Wired input-bit set of output `i`. -/
def readSet (c : BCircuit n m) (i : Fin m) : Finset (Fin n) :=
  c.wireRead (c.out i).val

/-- Maximum wired input-bit count across all output coordinates. -/
def wiredLocality (c : BCircuit n m) : ℕ :=
  univ.sup fun i : Fin m => (c.readSet i).card

theorem wireVal_eq_of_eqOn (c : BCircuit n m) (x y : Fin n → Bool) :
    ∀ w < n + c.g, (∀ j ∈ c.wireRead w, x j = y j) → c.wireVal x w = c.wireVal y w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hxy
    by_cases h : w < n
    · rw [wireVal_input c x h, wireVal_input c y h]
      rw [wireRead_input c h] at hxy
      exact hxy ⟨w, h⟩ (mem_singleton_self _)
    · rw [wireVal_gate c x h hw, wireVal_gate c y h hw]
      rw [wireRead_gate c h hw] at hxy
      have hv := c.valid ⟨w - n, by omega⟩
      have hidx : n + (w - n) = w := by omega
      cases hop : c.gates ⟨w - n, by omega⟩ with
      | const b => rfl
      | not i =>
        rw [hop] at hv hxy; dsimp [GateOp.Valid] at hv
        simp only [evalGate, readGate] at hxy ⊢
        congr 1; exact ih i (by omega) (by omega) hxy
      | and i j =>
        rw [hop] at hv hxy; dsimp [GateOp.Valid] at hv
        simp only [evalGate, readGate] at hxy ⊢
        rw [ih i (by omega) (by omega) (fun t ht => hxy t (mem_union_left _ ht)),
            ih j (by omega) (by omega) (fun t ht => hxy t (mem_union_right _ ht))]
      | or i j =>
        rw [hop] at hv hxy; dsimp [GateOp.Valid] at hv
        simp only [evalGate, readGate] at hxy ⊢
        rw [ih i (by omega) (by omega) (fun t ht => hxy t (mem_union_left _ ht)),
            ih j (by omega) (by omega) (fun t ht => hxy t (mem_union_right _ ht))]
      | xor i j =>
        rw [hop] at hv hxy; dsimp [GateOp.Valid] at hv
        simp only [evalGate, readGate] at hxy ⊢
        rw [ih i (by omega) (by omega) (fun t ht => hxy t (mem_union_left _ ht)),
            ih j (by omega) (by omega) (fun t ht => hxy t (mem_union_right _ ht))]

/-- Wired input-bit sets strictly control functional output dependence (static locality). -/
theorem eval_eq_of_eqOn_readSet (c : BCircuit n m) (i : Fin m) {x y : Fin n → Bool}
    (h : ∀ j ∈ c.readSet i, x j = y j) : c.eval x i = c.eval y i :=
  c.wireVal_eq_of_eqOn x y (c.out i).val (c.out i).isLt h

theorem wireRead_card_le_two_pow_depth (c : BCircuit n m) :
    ∀ w < n + c.g, (c.wireRead w).card ≤ 2 ^ (c.wireDepth w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h : w < n
    · rw [wireRead_input c h, wireDepth_input c h]; simp
    · rw [wireRead_gate c h hw, wireDepth_gate c h hw]
      have hv := c.valid ⟨w - n, by omega⟩
      cases hop : c.gates ⟨w - n, by omega⟩ with
      | const _ => simp [readGate, depthGate]
      | not i =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [readGate, depthGate]
        exact (ih i (by omega) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
      | and i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [readGate, depthGate]
        calc (c.wireRead i ∪ c.wireRead j).card
            ≤ (c.wireRead i).card + (c.wireRead j).card := card_union_le _ _
          _ ≤ 2 ^ c.wireDepth i + 2 ^ c.wireDepth j :=
              Nat.add_le_add (ih i (by omega) (by omega)) (ih j (by omega) (by omega))
          _ ≤ 2 ^ max (c.wireDepth i) (c.wireDepth j) +
              2 ^ max (c.wireDepth i) (c.wireDepth j) :=
              Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
                (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
          _ = 2 ^ (1 + max (c.wireDepth i) (c.wireDepth j)) := by
              rw [Nat.add_comm 1, pow_succ]; omega
      | or i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [readGate, depthGate]
        calc (c.wireRead i ∪ c.wireRead j).card
            ≤ (c.wireRead i).card + (c.wireRead j).card := card_union_le _ _
          _ ≤ 2 ^ c.wireDepth i + 2 ^ c.wireDepth j :=
              Nat.add_le_add (ih i (by omega) (by omega)) (ih j (by omega) (by omega))
          _ ≤ 2 ^ max (c.wireDepth i) (c.wireDepth j) +
              2 ^ max (c.wireDepth i) (c.wireDepth j) :=
              Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
                (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
          _ = 2 ^ (1 + max (c.wireDepth i) (c.wireDepth j)) := by
              rw [Nat.add_comm 1, pow_succ]; omega
      | xor i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [readGate, depthGate]
        calc (c.wireRead i ∪ c.wireRead j).card
            ≤ (c.wireRead i).card + (c.wireRead j).card := card_union_le _ _
          _ ≤ 2 ^ c.wireDepth i + 2 ^ c.wireDepth j :=
              Nat.add_le_add (ih i (by omega) (by omega)) (ih j (by omega) (by omega))
          _ ≤ 2 ^ max (c.wireDepth i) (c.wireDepth j) +
              2 ^ max (c.wireDepth i) (c.wireDepth j) :=
              Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
                (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
          _ = 2 ^ (1 + max (c.wireDepth i) (c.wireDepth j)) := by
              rw [Nat.add_comm 1, pow_succ]; omega

/-- Fan-in-2 locality-depth inequality: every output reads at most `2^depth` input bits. -/
theorem readSet_card_le_two_pow_depth (c : BCircuit n m) (i : Fin m) :
    (c.readSet i).card ≤ 2 ^ c.depth :=
  (c.wireRead_card_le_two_pow_depth _ (c.out i).isLt).trans
    (Nat.pow_le_pow_right (by decide)
      (le_sup (f := fun j : Fin m => c.wireDepth (c.out j).val) (mem_univ i)))

theorem wiredLocality_le_two_pow_depth (c : BCircuit n m) :
    c.wiredLocality ≤ 2 ^ c.depth :=
  Finset.sup_le fun i _ => c.readSet_card_le_two_pow_depth i

/-! ### Pure wiring and constants -/

/-- Pure wire routing: zero gates, zero depth. -/
def wire (f : Fin m → Fin n) : BCircuit n m where
  g := 0
  gates := fun i => Fin.elim0 i
  valid := fun i => Fin.elim0 i
  out := fun i => ⟨(f i).val, by omega⟩

@[simp] theorem wire_eval (f : Fin m → Fin n) (x : Fin n → Bool) (i : Fin m) :
    (wire f).eval x i = x (f i) :=
  wireVal_input (wire f) x (f i).isLt

@[simp] theorem wire_size (f : Fin m → Fin n) : (wire f).size = 0 := rfl

@[simp] theorem wire_depth (f : Fin m → Fin n) : (wire f).depth = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Finset.sup_le fun i _ => le_of_eq (wireDepth_input (wire f) (f i).isLt)

@[simp] theorem wire_readSet (f : Fin m → Fin n) (i : Fin m) :
    (wire f).readSet i = {f i} :=
  wireRead_input (wire f) (f i).isLt

/-- Identity circuit. -/
def id (n : ℕ) : BCircuit n n := wire _root_.id

/-- Constant Boolean vector circuit (depth 0, `m` constant gates). -/
def constVec (n : ℕ) (v : Fin m → Bool) : BCircuit n m where
  g := m
  gates := fun i => .const (v i)
  valid := fun _ => trivial
  out := fun i => ⟨n + i.val, by omega⟩

@[simp] theorem constVec_eval (v : Fin m → Bool) (x : Fin n → Bool) (i : Fin m) :
    (constVec n v).eval x i = v i := by
  change (constVec n v).wireVal x (n + i.val) = v i
  rw [wireVal_gate (constVec n v) x (by omega) (by simp [constVec])]
  simp [constVec, evalGate]

@[simp] theorem constVec_size (v : Fin m → Bool) : (constVec n v).size = m := rfl

@[simp] theorem constVec_depth (v : Fin m → Bool) : (constVec n v).depth = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun i _ => le_of_eq ?_
  change (constVec n v).wireDepth (n + i.val) = 0
  rw [wireDepth_gate (constVec n v) (by omega) (by simp [constVec])]
  simp [constVec, depthGate]

@[simp] theorem constVec_readSet (v : Fin m → Bool) (i : Fin m) :
    (constVec n v).readSet i = ∅ := by
  change (constVec n v).wireRead (n + i.val) = ∅
  rw [wireRead_gate (constVec n v) (by omega) (by simp [constVec])]
  simp [constVec, readGate]

/-! ### Sequential composition -/

/-- Wire remapping used when composing `c2` after `c1`. -/
def compMap (c1 : BCircuit n k) (w : ℕ) : ℕ :=
  if h : w < k then (c1.out ⟨w, h⟩).val else n + c1.g + (w - k)

theorem compMap_lt (c1 : BCircuit n k) {t w : ℕ} (hw : w < k + t) :
    compMap c1 w < n + c1.g + t := by
  unfold compMap
  split
  · have := (c1.out ⟨w, ‹_›⟩).isLt; omega
  · omega

/-- Sequential composition `c2 ∘ c1`. -/
def comp (c2 : BCircuit k m) (c1 : BCircuit n k) : BCircuit n m where
  g := c1.g + c2.g
  gates := fun idx =>
    if h : idx.val < c1.g then c1.gates ⟨idx.val, h⟩
    else (c2.gates ⟨idx.val - c1.g, by omega⟩).map (compMap c1)
  valid := fun idx => by
    by_cases h : idx.val < c1.g
    · simp only [dite_eq_left h]
      exact c1.valid ⟨idx.val, h⟩
    · simp only [dite_eq_right h]
      refine (c2.valid ⟨idx.val - c1.g, by omega⟩).map fun i hi => ?_
      have := compMap_lt c1 (t := idx.val - c1.g) hi
      omega
  out := fun i => ⟨compMap c1 (c2.out i).val, by
    have := compMap_lt c1 (t := c2.g) (c2.out i).isLt
    omega⟩

theorem comp_wireVal_left (c2 : BCircuit k m) (c1 : BCircuit n k) (x : Fin n → Bool) :
    ∀ w < n + c1.g, (c2.comp c1).wireVal x w = c1.wireVal x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h : w < n
    · rw [wireVal_input _ _ h, wireVal_input _ _ h]
    · rw [wireVal_gate _ _ h (by simp [comp]; omega), wireVal_gate _ _ h hw]
      have hlt : w - n < c1.g := by omega
      have hg : (c2.comp c1).gates ⟨w - n, by simp [comp]; omega⟩ = c1.gates ⟨w - n, hlt⟩ := by
        simp [comp, hlt]
      rw [hg]
      have hv := c1.valid ⟨w - n, hlt⟩
      cases hop : c1.gates ⟨w - n, hlt⟩ with
      | const _ => rfl
      | not i =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [evalGate]; congr 1; exact ih i (by omega) (by omega)
      | and i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [evalGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | or i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [evalGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | xor i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [evalGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]

theorem comp_wireVal_right (c2 : BCircuit k m) (c1 : BCircuit n k) (x : Fin n → Bool) :
    ∀ w < k + c2.g, (c2.comp c1).wireVal x (compMap c1 w) = c2.wireVal (c1.eval x) w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h : w < k
    · simp only [compMap, dite_eq_left h]
      rw [comp_wireVal_left c2 c1 x _ (c1.out ⟨w, h⟩).isLt, wireVal_input c2 _ h]
      rfl
    · simp only [compMap, dite_eq_right h]
      rw [wireVal_gate (c2.comp c1) x (by omega) (by simp [comp]; omega),
          wireVal_gate c2 (c1.eval x) h hw]
      have hg : (c2.comp c1).gates ⟨n + c1.g + (w - k) - n, by simp [comp]; omega⟩ =
          (c2.gates ⟨w - k, by omega⟩).map (compMap c1) := by
        simp [comp, show n + c1.g + (w - k) - n = c1.g + (w - k) by omega]
      rw [hg]
      have hv := c2.valid ⟨w - k, by omega⟩
      cases hop : c2.gates ⟨w - k, by omega⟩ with
      | const _ => rfl
      | not i =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, evalGate]; congr 1; exact ih i (by omega) (by omega)
      | and i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, evalGate]
        rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | or i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, evalGate]
        rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | xor i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, evalGate]
        rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]

@[simp] theorem comp_eval (c2 : BCircuit k m) (c1 : BCircuit n k) (x : Fin n → Bool) :
    (c2.comp c1).eval x = c2.eval (c1.eval x) := by
  funext i
  exact comp_wireVal_right c2 c1 x (c2.out i).val (c2.out i).isLt

@[simp] theorem comp_size (c2 : BCircuit k m) (c1 : BCircuit n k) :
    (c2.comp c1).size = c1.size + c2.size := rfl

theorem comp_wireDepth_left (c2 : BCircuit k m) (c1 : BCircuit n k) :
    ∀ w < n + c1.g, (c2.comp c1).wireDepth w = c1.wireDepth w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h : w < n
    · rw [wireDepth_input _ h, wireDepth_input _ h]
    · rw [wireDepth_gate _ h (by simp [comp]; omega), wireDepth_gate _ h hw]
      have hlt : w - n < c1.g := by omega
      have hg : (c2.comp c1).gates ⟨w - n, by simp [comp]; omega⟩ = c1.gates ⟨w - n, hlt⟩ := by
        simp [comp, hlt]
      rw [hg]
      have hv := c1.valid ⟨w - n, hlt⟩
      cases hop : c1.gates ⟨w - n, hlt⟩ with
      | const _ => rfl
      | not i =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [depthGate]; congr 1; exact ih i (by omega) (by omega)
      | and i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [depthGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | or i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [depthGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | xor i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [depthGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]

theorem comp_wireDepth_right (c2 : BCircuit k m) (c1 : BCircuit n k) :
    ∀ w < k + c2.g, (c2.comp c1).wireDepth (compMap c1 w) ≤ c1.depth + c2.wireDepth w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h : w < k
    · simp only [compMap, dite_eq_left h]
      rw [comp_wireDepth_left c2 c1 _ (c1.out ⟨w, h⟩).isLt, wireDepth_input c2 h, add_zero]
      exact le_sup (f := fun j : Fin k => c1.wireDepth (c1.out j).val) (mem_univ (⟨w, h⟩ : Fin k))
    · simp only [compMap, dite_eq_right h]
      rw [wireDepth_gate (c2.comp c1) (by omega) (by simp [comp]; omega),
          wireDepth_gate c2 h hw]
      have hg : (c2.comp c1).gates ⟨n + c1.g + (w - k) - n, by simp [comp]; omega⟩ =
          (c2.gates ⟨w - k, by omega⟩).map (compMap c1) := by
        simp [comp, show n + c1.g + (w - k) - n = c1.g + (w - k) by omega]
      rw [hg]
      have hv := c2.valid ⟨w - k, by omega⟩
      cases hop : c2.gates ⟨w - k, by omega⟩ with
      | const _ => simp [GateOp.map, depthGate]
      | not i =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, depthGate]
        have := ih i (by omega) (by omega); omega
      | and i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, depthGate]
        have h1 := ih i (by omega) (by omega); have h2 := ih j (by omega) (by omega); omega
      | or i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, depthGate]
        have h1 := ih i (by omega) (by omega); have h2 := ih j (by omega) (by omega); omega
      | xor i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, depthGate]
        have h1 := ih i (by omega) (by omega); have h2 := ih j (by omega) (by omega); omega

theorem comp_depth_le (c2 : BCircuit k m) (c1 : BCircuit n k) :
    (c2.comp c1).depth ≤ c1.depth + c2.depth := by
  refine Finset.sup_le fun i _ => ?_
  exact (comp_wireDepth_right c2 c1 (c2.out i).val (c2.out i).isLt).trans
    (Nat.add_le_add_left (le_sup (f := fun j : Fin m => c2.wireDepth (c2.out j).val) (mem_univ i)) _)

theorem comp_wireRead_left (c2 : BCircuit k m) (c1 : BCircuit n k) :
    ∀ w < n + c1.g, (c2.comp c1).wireRead w = c1.wireRead w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h : w < n
    · rw [wireRead_input _ h, wireRead_input _ h]
    · rw [wireRead_gate _ h (by simp [comp]; omega), wireRead_gate _ h hw]
      have hlt : w - n < c1.g := by omega
      have hg : (c2.comp c1).gates ⟨w - n, by simp [comp]; omega⟩ = c1.gates ⟨w - n, hlt⟩ := by
        simp [comp, hlt]
      rw [hg]
      have hv := c1.valid ⟨w - n, hlt⟩
      cases hop : c1.gates ⟨w - n, hlt⟩ with
      | const _ => rfl
      | not i =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [readGate]; exact ih i (by omega) (by omega)
      | and i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [readGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | or i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [readGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | xor i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [readGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]

theorem comp_wireRead_right (c2 : BCircuit k m) (c1 : BCircuit n k) :
    ∀ w < k + c2.g, (c2.comp c1).wireRead (compMap c1 w) = (c2.wireRead w).biUnion c1.readSet := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h : w < k
    · simp only [compMap, dite_eq_left h]
      rw [comp_wireRead_left c2 c1 _ (c1.out ⟨w, h⟩).isLt, wireRead_input c2 h]
      simp [readSet]
    · simp only [compMap, dite_eq_right h]
      rw [wireRead_gate (c2.comp c1) (by omega) (by simp [comp]; omega),
          wireRead_gate c2 h hw]
      have hg : (c2.comp c1).gates ⟨n + c1.g + (w - k) - n, by simp [comp]; omega⟩ =
          (c2.gates ⟨w - k, by omega⟩).map (compMap c1) := by
        simp [comp, show n + c1.g + (w - k) - n = c1.g + (w - k) by omega]
      rw [hg]
      have hv := c2.valid ⟨w - k, by omega⟩
      cases hop : c2.gates ⟨w - k, by omega⟩ with
      | const _ => simp [GateOp.map, readGate]
      | not i =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, readGate]; exact ih i (by omega) (by omega)
      | and i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, readGate, union_biUnion]
        rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | or i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, readGate, union_biUnion]
        rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | xor i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, readGate, union_biUnion]
        rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]

theorem comp_readSet (c2 : BCircuit k m) (c1 : BCircuit n k) (i : Fin m) :
    (c2.comp c1).readSet i = (c2.readSet i).biUnion c1.readSet :=
  comp_wireRead_right c2 c1 (c2.out i).val (c2.out i).isLt

/-! ### Parallel fan-out composition (shared input) -/

/-- Wire remapping for the second circuit in `fan c1 c2`. -/
def fanMap (n g1 w : ℕ) : ℕ :=
  if w < n then w else w + g1

/-- Shared-input parallel composition `c1.fan c2 : BCircuit n (m1 + m2)`. -/
def fan {m1 m2 : ℕ} (c1 : BCircuit n m1) (c2 : BCircuit n m2) : BCircuit n (m1 + m2) where
  g := c1.g + c2.g
  gates := fun idx =>
    if h : idx.val < c1.g then c1.gates ⟨idx.val, h⟩
    else (c2.gates ⟨idx.val - c1.g, by omega⟩).map (fanMap n c1.g)
  valid := fun idx => by
    by_cases h : idx.val < c1.g
    · simp only [dite_eq_left h]; exact c1.valid ⟨idx.val, h⟩
    · simp only [dite_eq_right h]
      refine (c2.valid ⟨idx.val - c1.g, by omega⟩).map fun i hi => ?_
      dsimp only at hi
      unfold fanMap; split <;> omega
  out := fun i =>
    if h : i.val < m1 then ⟨(c1.out ⟨i.val, h⟩).val, by have := (c1.out ⟨i.val, h⟩).isLt; omega⟩
    else ⟨fanMap n c1.g (c2.out ⟨i.val - m1, by omega⟩).val, by
      have := (c2.out ⟨i.val - m1, by omega⟩).isLt
      unfold fanMap; split <;> omega⟩

theorem fan_wireVal_left {m1 m2 : ℕ} (c1 : BCircuit n m1) (c2 : BCircuit n m2) (x : Fin n → Bool) :
    ∀ w < n + c1.g, (c1.fan c2).wireVal x w = c1.wireVal x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h : w < n
    · rw [wireVal_input _ _ h, wireVal_input _ _ h]
    · rw [wireVal_gate _ _ h (by simp [fan]; omega), wireVal_gate _ _ h hw]
      have hlt : w - n < c1.g := by omega
      have hg : (c1.fan c2).gates ⟨w - n, by simp [fan]; omega⟩ = c1.gates ⟨w - n, hlt⟩ := by
        simp [fan, hlt]
      rw [hg]
      have hv := c1.valid ⟨w - n, hlt⟩
      cases hop : c1.gates ⟨w - n, hlt⟩ with
      | const _ => rfl
      | not i =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [evalGate]; congr 1; exact ih i (by omega) (by omega)
      | and i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [evalGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | or i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [evalGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | xor i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [evalGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]

theorem fan_wireVal_right {m1 m2 : ℕ} (c1 : BCircuit n m1) (c2 : BCircuit n m2) (x : Fin n → Bool) :
    ∀ w < n + c2.g, (c1.fan c2).wireVal x (fanMap n c1.g w) = c2.wireVal x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h : w < n
    · simp only [fanMap, ite_eq_left h]
      rw [wireVal_input _ _ h, wireVal_input _ _ h]
    · simp only [fanMap, ite_eq_right h]
      rw [wireVal_gate (c1.fan c2) x (by omega) (by simp [fan]; omega),
          wireVal_gate c2 x h hw]
      have hg : (c1.fan c2).gates ⟨w + c1.g - n, by simp [fan]; omega⟩ =
          (c2.gates ⟨w - n, by omega⟩).map (fanMap n c1.g) := by
        simp [fan, show w + c1.g - n = c1.g + (w - n) by omega]
      rw [hg]
      have hv := c2.valid ⟨w - n, by omega⟩
      cases hop : c2.gates ⟨w - n, by omega⟩ with
      | const _ => rfl
      | not i =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, evalGate]; congr 1; exact ih i (by omega) (by omega)
      | and i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, evalGate]
        rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | or i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, evalGate]
        rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | xor i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, evalGate]
        rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]

theorem fan_eval_left {m1 m2 : ℕ} (c1 : BCircuit n m1) (c2 : BCircuit n m2)
    (x : Fin n → Bool) (i : Fin (m1 + m2)) (hi : i.val < m1) :
    (c1.fan c2).eval x i = c1.eval x ⟨i.val, hi⟩ := by
  simp only [eval, fan, dite_eq_left hi]
  exact fan_wireVal_left c1 c2 x _ (c1.out ⟨i.val, hi⟩).isLt

theorem fan_eval_right {m1 m2 : ℕ} (c1 : BCircuit n m1) (c2 : BCircuit n m2)
    (x : Fin n → Bool) (i : Fin (m1 + m2)) (hi : ¬ i.val < m1) :
    (c1.fan c2).eval x i = c2.eval x ⟨i.val - m1, by omega⟩ := by
  simp only [eval, fan, dite_eq_right hi]
  exact fan_wireVal_right c1 c2 x _ (c2.out ⟨i.val - m1, by omega⟩).isLt

@[simp] theorem fan_size {m1 m2 : ℕ} (c1 : BCircuit n m1) (c2 : BCircuit n m2) :
    (c1.fan c2).size = c1.size + c2.size := rfl

theorem fan_wireDepth_left {m1 m2 : ℕ} (c1 : BCircuit n m1) (c2 : BCircuit n m2) :
    ∀ w < n + c1.g, (c1.fan c2).wireDepth w = c1.wireDepth w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h : w < n
    · rw [wireDepth_input _ h, wireDepth_input _ h]
    · rw [wireDepth_gate _ h (by simp [fan]; omega), wireDepth_gate _ h hw]
      have hlt : w - n < c1.g := by omega
      have hg : (c1.fan c2).gates ⟨w - n, by simp [fan]; omega⟩ = c1.gates ⟨w - n, hlt⟩ := by
        simp [fan, hlt]
      rw [hg]
      have hv := c1.valid ⟨w - n, hlt⟩
      cases hop : c1.gates ⟨w - n, hlt⟩ with
      | const _ => rfl
      | not i =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [depthGate]; congr 1; exact ih i (by omega) (by omega)
      | and i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [depthGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | or i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [depthGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | xor i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [depthGate]; rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]

theorem fan_wireDepth_right {m1 m2 : ℕ} (c1 : BCircuit n m1) (c2 : BCircuit n m2) :
    ∀ w < n + c2.g, (c1.fan c2).wireDepth (fanMap n c1.g w) = c2.wireDepth w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases h : w < n
    · simp only [fanMap, ite_eq_left h]
      rw [wireDepth_input _ h, wireDepth_input _ h]
    · simp only [fanMap, ite_eq_right h]
      rw [wireDepth_gate (c1.fan c2) (by omega) (by simp [fan]; omega),
          wireDepth_gate c2 h hw]
      have hg : (c1.fan c2).gates ⟨w + c1.g - n, by simp [fan]; omega⟩ =
          (c2.gates ⟨w - n, by omega⟩).map (fanMap n c1.g) := by
        simp [fan, show w + c1.g - n = c1.g + (w - n) by omega]
      rw [hg]
      have hv := c2.valid ⟨w - n, by omega⟩
      cases hop : c2.gates ⟨w - n, by omega⟩ with
      | const _ => rfl
      | not i =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, depthGate]; congr 1; exact ih i (by omega) (by omega)
      | and i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, depthGate]
        rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | or i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, depthGate]
        rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]
      | xor i j =>
        rw [hop] at hv; dsimp [GateOp.Valid] at hv
        simp only [GateOp.map, depthGate]
        rw [ih i (by omega) (by omega), ih j (by omega) (by omega)]

theorem fan_depth_le {m1 m2 : ℕ} (c1 : BCircuit n m1) (c2 : BCircuit n m2) :
    (c1.fan c2).depth ≤ max c1.depth c2.depth := by
  refine Finset.sup_le fun i _ => ?_
  by_cases hi : i.val < m1
  · have hout : ((c1.fan c2).out i).val = (c1.out ⟨i.val, hi⟩).val := by simp [fan, hi]
    rw [hout, fan_wireDepth_left c1 c2 _ (c1.out ⟨i.val, hi⟩).isLt]
    exact le_trans (le_sup (f := fun j : Fin m1 => c1.wireDepth (c1.out j).val) (mem_univ (⟨i.val, hi⟩ : Fin m1)))
      (le_max_left _ _)
  · have hout : ((c1.fan c2).out i).val = fanMap n c1.g (c2.out ⟨i.val - m1, by omega⟩).val := by
      simp [fan, hi]
    rw [hout, fan_wireDepth_right c1 c2 _ (c2.out ⟨i.val - m1, by omega⟩).isLt]
    exact le_trans (le_sup (f := fun j : Fin m2 => c2.wireDepth (c2.out j).val) (mem_univ (⟨i.val - m1, by omega⟩ : Fin m2)))
      (le_max_right _ _)

/-- Disjoint-input parallel composition `c1 ∥ c2 : BCircuit (n1 + n2) (m1 + m2)`. -/
def par {n1 n2 m1 m2 : ℕ} (c1 : BCircuit n1 m1) (c2 : BCircuit n2 m2) :
    BCircuit (n1 + n2) (m1 + m2) :=
  (c1.comp (wire fun i : Fin n1 => ⟨i.val, by omega⟩)).fan
    (c2.comp (wire fun i : Fin n2 => ⟨n1 + i.val, by omega⟩))

@[simp] theorem par_size {n1 n2 m1 m2 : ℕ} (c1 : BCircuit n1 m1) (c2 : BCircuit n2 m2) :
    (c1.par c2).size = c1.size + c2.size := by
  simp [par]

theorem par_depth_le {n1 n2 m1 m2 : ℕ} (c1 : BCircuit n1 m1) (c2 : BCircuit n2 m2) :
    (c1.par c2).depth ≤ max c1.depth c2.depth := by
  unfold par
  refine (fan_depth_le _ _).trans ?_
  have h1 := comp_depth_le c1 (wire (m := n1) (n := n1 + n2) fun i => ⟨i.val, by omega⟩)
  have h2 := comp_depth_le c2 (wire (m := n2) (n := n1 + n2) fun i => ⟨n1 + i.val, by omega⟩)
  simp only [wire_depth, zero_add] at h1 h2
  exact max_le_max h1 h2

/-! ### Elementary gates and MUX -/

/-- Single 1-bit multiplexer: inputs `(sel, a, b) ↦ if sel then a else b`. -/
def mux1 : BCircuit 3 1 where
  g := 4
  gates := fun idx =>
    match idx.val with
    | 0 => .not 0
    | 1 => .and 0 1
    | 2 => .and 3 2
    | _ => .or 4 5
  valid := fun idx => by
    match idx with
    | ⟨0, _⟩ => simp [GateOp.Valid]
    | ⟨1, _⟩ => simp [GateOp.Valid]
    | ⟨2, _⟩ => simp [GateOp.Valid]
    | ⟨3, _⟩ => simp [GateOp.Valid]
  out := fun _ => ⟨6, by omega⟩

theorem mux1_eval (x : Fin 3 → Bool) :
    mux1.eval x 0 = if x 0 then x 1 else x 2 := by
  have h0 : mux1.wireVal x 0 = x 0 := wireVal_input mux1 x (by decide)
  have h1 : mux1.wireVal x 1 = x 1 := wireVal_input mux1 x (by decide)
  have h2 : mux1.wireVal x 2 = x 2 := wireVal_input mux1 x (by decide)
  have h3 : mux1.wireVal x 3 = !x 0 := by
    rw [wireVal_gate mux1 x (by decide) (by decide)]
    change (!(mux1.wireVal x 0)) = !x 0; rw [h0]
  have h4 : mux1.wireVal x 4 = (x 0 && x 1) := by
    rw [wireVal_gate mux1 x (by decide) (by decide)]
    change (mux1.wireVal x 0 && mux1.wireVal x 1) = _; rw [h0, h1]
  have h5 : mux1.wireVal x 5 = (!x 0 && x 2) := by
    rw [wireVal_gate mux1 x (by decide) (by decide)]
    change (mux1.wireVal x 3 && mux1.wireVal x 2) = _; rw [h3, h2]
  have h6 : mux1.wireVal x 6 = ((x 0 && x 1) || (!x 0 && x 2)) := by
    rw [wireVal_gate mux1 x (by decide) (by decide)]
    change (mux1.wireVal x 4 || mux1.wireVal x 5) = _; rw [h4, h5]
  change mux1.wireVal x 6 = _
  rw [h6]
  cases x 0 <;> simp

@[simp] theorem mux1_size : mux1.size = 4 := rfl

@[simp] theorem mux1_depth : mux1.depth = 3 := by
  have h0 : mux1.wireDepth 0 = 0 := wireDepth_input mux1 (by decide)
  have h1 : mux1.wireDepth 1 = 0 := wireDepth_input mux1 (by decide)
  have h2 : mux1.wireDepth 2 = 0 := wireDepth_input mux1 (by decide)
  have h3 : mux1.wireDepth 3 = 1 := by
    rw [wireDepth_gate mux1 (by decide) (by decide)]
    change 1 + mux1.wireDepth 0 = 1; rw [h0]
  have h4 : mux1.wireDepth 4 = 1 := by
    rw [wireDepth_gate mux1 (by decide) (by decide)]
    change 1 + max (mux1.wireDepth 0) (mux1.wireDepth 1) = 1; rw [h0, h1]; rfl
  have h5 : mux1.wireDepth 5 = 2 := by
    rw [wireDepth_gate mux1 (by decide) (by decide)]
    change 1 + max (mux1.wireDepth 3) (mux1.wireDepth 2) = 2; rw [h3, h2]; rfl
  have h6 : mux1.wireDepth 6 = 3 := by
    rw [wireDepth_gate mux1 (by decide) (by decide)]
    change 1 + max (mux1.wireDepth 4) (mux1.wireDepth 5) = 3; rw [h4, h5]; rfl
  change univ.sup (fun i : Fin 1 => mux1.wireDepth (mux1.out i).val) = 3
  have hsup : ∀ i : Fin 1, mux1.wireDepth (mux1.out i).val = 3 := fun i => by
    have : i = 0 := Subsingleton.elim i 0
    subst this; exact h6
  simp [hsup]

/-- Single NOT gate. -/
def not1 : BCircuit 1 1 where
  g := 1
  gates := fun _ => .not 0
  valid := fun _ => by simp [GateOp.Valid]
  out := fun _ => ⟨1, by omega⟩

/-- Single AND gate. -/
def and1 : BCircuit 2 1 where
  g := 1
  gates := fun _ => .and 0 1
  valid := fun _ => by simp [GateOp.Valid]
  out := fun _ => ⟨2, by omega⟩

/-- Single OR gate. -/
def or1 : BCircuit 2 1 where
  g := 1
  gates := fun _ => .or 0 1
  valid := fun _ => by simp [GateOp.Valid]
  out := fun _ => ⟨2, by omega⟩

/-- Single XOR gate. -/
def xor1 : BCircuit 2 1 where
  g := 1
  gates := fun _ => .xor 0 1
  valid := fun _ => by simp [GateOp.Valid]
  out := fun _ => ⟨2, by omega⟩

/-! ### Parallel family combinator (shared input) -/

/-- Fan-out a family of circuits `cs : Fin k → BCircuit n m` sharing input `Fin n`. -/
def fanList {n m : ℕ} : (k : ℕ) → (Fin k → BCircuit n m) → BCircuit n (k * m)
  | 0, _ => wire (n := n) (m := 0 * m) fun i => Fin.elim0 (i.cast (Nat.zero_mul m))
  | k + 1, cs =>
    let rest := fanList k (fun i : Fin k => cs i.succ)
    let both := (cs 0).fan rest
    (wire (n := m + k * m) (m := (k + 1) * m) fun idx =>
      ⟨idx.val, idx.isLt.trans_eq (by rw [Nat.succ_mul, Nat.add_comm])⟩).comp both

theorem fanList_size (k : ℕ) (cs : Fin k → BCircuit n m) :
    (fanList k cs).size = ∑ i : Fin k, (cs i).size := by
  induction k with
  | zero => simp [fanList]
  | succ k ih =>
    simp only [fanList, comp_size, wire_size, add_zero, fan_size, Fin.sum_univ_succ]
    rw [ih]

theorem fanList_depth_le (k : ℕ) (cs : Fin k → BCircuit n m) :
    (fanList k cs).depth ≤ univ.sup fun i : Fin k => (cs i).depth := by
  induction k with
  | zero => simp [fanList]
  | succ k ih =>
    simp only [fanList]
    refine (comp_depth_le _ _).trans ?_
    simp only [wire_depth, add_zero]
    refine (fan_depth_le _ _).trans ?_
    refine max_le ?_ ?_
    · exact le_sup (f := fun i : Fin (k + 1) => (cs i).depth) (mem_univ 0)
    · exact (ih _).trans
        (Finset.sup_le fun i _ => le_sup (f := fun j : Fin (k + 1) => (cs j).depth) (mem_univ i.succ))

/-- Shannon-expansion MUX step combining `c0` (on `x 0 = false`) and `c1` (on `x 0 = true`). -/
def muxStep {n m : ℕ} (c0 c1 : BCircuit n m) : BCircuit (n + 1) m :=
  let eval0 := c0.comp (wire fun i : Fin n => ⟨i.val + 1, by omega⟩)
  let eval1 := c1.comp (wire fun i : Fin n => ⟨i.val + 1, by omega⟩)
  let both := eval0.fan eval1
  let selAndBoth := (wire (n := n + 1) (m := 1) fun _ => ⟨0, by omega⟩).fan both
  let choose : Fin m → BCircuit (1 + (m + m)) 1 := fun i =>
    mux1.comp (wire fun j : Fin 3 =>
      match j.val with
      | 0 => ⟨0, by omega⟩
      | 1 => ⟨1 + m + i.val, by omega⟩
      | _ => ⟨1 + i.val, by omega⟩)
  let outAll := fanList m choose
  (wire fun i : Fin m => ⟨i.val, by simp⟩).comp (outAll.comp selAndBoth)

theorem muxStep_size {n m : ℕ} (c0 c1 : BCircuit n m) :
    (muxStep c0 c1).size = c0.size + c1.size + 4 * m := by
  simp only [muxStep, comp_size, wire_size, add_zero, zero_add, fan_size, fanList_size,
    mux1_size, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem muxStep_depth_le {n m : ℕ} (c0 c1 : BCircuit n m) :
    (muxStep c0 c1).depth ≤ max c0.depth c1.depth + 3 := by
  unfold muxStep
  refine (comp_depth_le _ _).trans ?_
  simp only [wire_depth, add_zero]
  refine (comp_depth_le _ _).trans ?_
  have h1 : (fanList m (fun i : Fin m => mux1.comp (wire (m := 3) (n := 1 + (m + m)) fun j =>
      match j.val with
      | 0 => ⟨0, by omega⟩
      | 1 => ⟨1 + m + i.val, by omega⟩
      | _ => ⟨1 + i.val, by omega⟩))).depth ≤ 3 := by
    refine (fanList_depth_le m _).trans (Finset.sup_le fun i _ => ?_)
    refine (comp_depth_le _ _).trans ?_
    simp [wire_depth, mux1_depth]
  have h2 : ((wire (n := n + 1) (m := 1) fun _ => ⟨0, by omega⟩).fan
      ((c0.comp (wire fun i : Fin n => ⟨i.val + 1, by omega⟩)).fan
        (c1.comp (wire fun i : Fin n => ⟨i.val + 1, by omega⟩)))).depth ≤ max c0.depth c1.depth := by
    refine (fan_depth_le _ _).trans ?_
    simp only [wire_depth, zero_max]
    refine (fan_depth_le _ _).trans ?_
    have hc0 := comp_depth_le c0 (wire (n := n + 1) (m := n) fun i => ⟨i.val + 1, by omega⟩)
    have hc1 := comp_depth_le c1 (wire (n := n + 1) (m := n) fun i => ⟨i.val + 1, by omega⟩)
    simp only [wire_depth, zero_add] at hc0 hc1
    exact max_le_max hc0 hc1
  omega

/-- Exact Shannon-expansion synthesis of any Boolean function `f : (Fin n → Bool) → (Fin m → Bool)`. -/
def ofFunc : {n m : ℕ} → ((Fin n → Bool) → (Fin m → Bool)) → BCircuit n m
  | 0, _, f => constVec 0 (f fun i => Fin.elim0 i)
  | _n + 1, _, f =>
    muxStep
      (ofFunc fun x => f (Fin.cons false x))
      (ofFunc fun x => f (Fin.cons true x))

theorem ofFunc_depth_le : ∀ {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)),
    (ofFunc f).depth ≤ 3 * n
  | 0, _, f => by simp [ofFunc]
  | n + 1, _, f => by
    simp only [ofFunc]
    refine (muxStep_depth_le _ _).trans ?_
    have h0 := ofFunc_depth_le (fun x => f (Fin.cons false x))
    have h1 := ofFunc_depth_le (fun x => f (Fin.cons true x))
    omega

theorem ofFunc_size_aux : ∀ {n m : ℕ} (f : (Fin n → Bool) → (Fin m → Bool)),
    (ofFunc f).size + 4 * m ≤ 5 * m * 2 ^ n
  | 0, _, f => by simp [ofFunc]; omega
  | n + 1, _, f => by
    simp only [ofFunc, muxStep_size]
    have h0 := ofFunc_size_aux (fun x => f (Fin.cons false x))
    have h1 := ofFunc_size_aux (fun x => f (Fin.cons true x))
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    nlinarith

theorem ofFunc_size_le {_n m : ℕ} (f : (Fin _n → Bool) → (Fin m → Bool)) :
    (ofFunc f).size ≤ 5 * m * 2 ^ _n := by
  have := ofFunc_size_aux f; omega

end BCircuit

/-! ### Unweighted ±1-Threshold Circuits (`TCircuit`) -/

/-- An unweighted ±1-threshold gate: outputs `1` iff `(∑_{i ∈ pos} w_i) - (∑_{j ∈ neg} w_j) ≥ thresh`. -/
structure TGate where
  pos : List ℕ
  neg : List ℕ
  thresh : ℤ

def TGate.Valid (k : ℕ) (g : TGate) : Prop :=
  (∀ i ∈ g.pos, i < k) ∧ (∀ j ∈ g.neg, j < k)

def TGate.wires (g : TGate) : ℕ := g.pos.length + g.neg.length

/-- Unweighted ±1-threshold circuit with `n` inputs, `g` gates, and `m` outputs. -/
structure TCircuit (n m : ℕ) where
  g : ℕ
  gates : Fin g → TGate
  valid : ∀ k : Fin g, (gates k).Valid (n + k.val)
  out : Fin m → Fin (n + g)

namespace TCircuit

variable {n m : ℕ}

/-- Total wire count of a threshold circuit. -/
def wires (c : TCircuit n m) : ℕ :=
  ∑ k : Fin c.g, (c.gates k).wires

/-- Structural depth of a wire in a threshold circuit. -/
def wireDepth (c : TCircuit n m) : ℕ → ℕ
  | w =>
    if _ : w < n then 0
    else if h2 : w < n + c.g then
      let idx : Fin c.g := ⟨w - n, by omega⟩
      have hv := c.valid idx
      have hidx : n + idx.val = w := by dsimp [idx]; omega
      let dp := (c.gates idx).pos.attach.foldl (fun acc ⟨i, hi⟩ =>
        have : i < w := by have := hv.1 i hi; omega
        max acc (c.wireDepth i)) 0
      let dn := (c.gates idx).neg.attach.foldl (fun acc ⟨j, hj⟩ =>
        have : j < w := by have := hv.2 j hj; omega
        max acc (c.wireDepth j)) 0
      1 + max dp dn
    else 0
termination_by w => w

/-- Parallel depth of a threshold circuit. -/
def depth (c : TCircuit n m) : ℕ :=
  univ.sup fun i : Fin m => c.wireDepth (c.out i).val

/-- Structural evaluation of a wire in a threshold circuit. -/
def wireVal (c : TCircuit n m) (x : Fin n → Bool) : ℕ → Bool
  | w =>
    if h : w < n then x ⟨w, h⟩
    else if h2 : w < n + c.g then
      let idx : Fin c.g := ⟨w - n, by omega⟩
      have hv := c.valid idx
      have hidx : n + idx.val = w := by dsimp [idx]; omega
      let sp : ℤ := ((c.gates idx).pos.attach.filter (fun ⟨i, hi⟩ =>
        have : i < w := by have := hv.1 i hi; omega
        c.wireVal x i)).length
      let sn : ℤ := ((c.gates idx).neg.attach.filter (fun ⟨j, hj⟩ =>
        have : j < w := by have := hv.2 j hj; omega
        c.wireVal x j)).length
      decide (sp - sn ≥ (c.gates idx).thresh)
    else false
termination_by w => w

/-- Functional evaluation of a threshold circuit. -/
def eval (c : TCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => c.wireVal x (c.out i).val

end TCircuit

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Circuits
