import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryAdditionWords
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTransducerContext

/-! # A timed finite-stack machine for canonical framed binary addition -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BinaryAddition

open StateTransition Turing TimedTransducer
open Computability

inductive Stack where
  | source | left | right | scratch | output
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.source, .left, .right, .scratch, .output}, by intro k; cases k <;> simp⟩

inductive Phase where
  | read (right : Bool)
  | load (right : Bool)
  | add | emit
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.read false, .read true, .load false, .load true, .add, .emit}, by
    intro p
    cases p with
    | read s => cases s <;> simp
    | load s => cases s <;> simp
    | add => simp
    | emit => simp⟩

abbrev Alphabet : Stack → Type
  | .source => Option Bool
  | .left | .right | .scratch | .output => Bool

abbrev Local := Bool × Option Bool × Option Bool
abbrev Code := TM2.Stmt Alphabet Phase Local

private def go (phase : Phase) (carry : Bool) : Code :=
  .load (fun _ => (carry, none, none)) (.goto (fun _ => phase))

private def bitIn (state : Local) : Bool := state.2.1.getD false
private def bitRight (state : Local) : Bool := state.2.2.getD false

private def pushOperand (right : Bool) (next : Code) : Code :=
  if right then .push .right bitIn next else .push .left bitIn next

private def afterLoad (right : Bool) : Phase := if right then .add else .read true

private def program : Phase → Code
  | .read right => .pop .source (fun state bit => (state.1, bit.join, none))
      (.branch (fun state => state.2.1.isNone) (go (.load right) false)
        (.push .scratch bitIn (go (.read right) false)))
  | .load right => .pop .scratch (fun state bit => (state.1, bit, none))
      (.branch (fun state => state.2.1.isNone) (go (afterLoad right) false)
        (pushOperand right (go (.load right) false)))
  | .add => .pop .left (fun state bit => (state.1, bit, none))
      (.pop .right (fun state bit => (state.1, state.2.1, bit))
        (.branch (fun state => state.2.1.isNone && state.2.2.isNone)
          (.branch (fun state => state.1) (.push .scratch (fun _ => true) (go .emit false)) (go .emit false))
          (.push .scratch (fun state => digit state.1 (bitIn state) (bitRight state))
            (.load (fun state => (nextCarry state.1 (bitIn state) (bitRight state), none, none))
              (.goto (fun _ => .add))))))
  | .emit => .pop .scratch (fun state bit => (state.1, bit, none))
      (.branch (fun state => state.2.1.isNone) (.load (fun _ => (false, none, none)) .halt)
        (.push .output bitIn (go .emit false)))

/-- Read two delimiter-framed operands, add their low bits with one finite carry, and
return the sum on a separate binary tape. -/
def machine : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .output
  Γ := Alphabet
  Λ := Phase
  main := .read false
  σ := Local
  initialState := (false, none, none)
  m := program

/-- All tape alphabets are finite. -/
theorem finiteAlphabet (k : machine.K) : Finite (machine.Γ k) := by
  change Stack at k
  cases k
  case source => exact inferInstanceAs (Finite (Option Bool))
  all_goals exact inferInstanceAs (Finite Bool)

/-- External tapes use the existing framing symbols for input and ordinary bits for output. -/
def transducer : TM2ComputableAux (Option Bool) Bool where
  tm := machine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

private def tape (source : List (Option Bool)) (left right scratch output : List Bool) :
    ∀ k, List (Alphabet k)
  | .source => source
  | .left => left
  | .right => right
  | .scratch => scratch
  | .output => output

private def cfg (phase : Phase) (carry : Bool) (source : List (Option Bool))
    (left right scratch output : List Bool) : machine.Cfg where
  l := some phase
  var := (carry, none, none)
  stk := tape source left right scratch output

private theorem init_eq (source : List (Option Bool)) :
    initList machine source = cfg (.read false) false source [] [] [] [] := by
  simp only [initList, cfg, machine]
  congr 1
  funext k
  cases k <;> simp [tape]
  rfl

private theorem halt_eq (output : List Bool) :
    haltList machine output =
      { l := none, var := (false, none, none), stk := tape [] [] [] [] output } := by
  simp only [haltList, machine]
  congr 1
  funext k
  cases k <;> simp [tape]
  rfl

attribute [local simp] cfg machine program go bitIn bitRight pushOperand afterLoad

private theorem step_read (r : Bool) (bit : Bool) (source : List (Option Bool))
    (left right scratch : List Bool) :
    machine.step (cfg (.read r) false (some bit :: source) left right scratch []) =
      some (cfg (.read r) false source left right (bit :: scratch) []) := by
  simp [tape, TM2.step, TM2.stepAux]
  congr 2
  funext k
  cases k <;> simp [Function.update, tape]

private theorem step_delimiter (r : Bool) (source : List (Option Bool)) (left right scratch : List Bool) :
    machine.step (cfg (.read r) false (none :: source) left right scratch []) =
      some (cfg (.load r) false source left right scratch []) := by
  simp [tape, TM2.step, TM2.stepAux]
  congr 2
  funext k
  cases k <;> simp [Function.update, tape]

private def loadedLeft (r : Bool) (operand left : List Bool) := if r then left else operand
private def loadedRight (r : Bool) (operand right : List Bool) := if r then operand else right

private theorem step_load (r : Bool) (bit : Bool) (source : List (Option Bool))
    (left right operand scratch : List Bool) :
    machine.step (cfg (.load r) false source (loadedLeft r operand left) (loadedRight r operand right)
      (bit :: scratch) []) =
      some (cfg (.load r) false source (loadedLeft r (bit :: operand) left)
        (loadedRight r (bit :: operand) right) scratch []) := by
  cases r <;> simp [loadedLeft, loadedRight, tape, TM2.step, TM2.stepAux]
  all_goals
    congr 2
    funext k
    cases k <;> simp [Function.update, tape]

private theorem step_load_end (r : Bool) (source : List (Option Bool)) (left right operand : List Bool) :
    machine.step (cfg (.load r) false source (loadedLeft r operand left) (loadedRight r operand right) [] []) =
      some (cfg (afterLoad r) false source (loadedLeft r operand left) (loadedRight r operand right) [] []) := by
  cases r <;> simp [loadedLeft, loadedRight, tape, TM2.step, TM2.stepAux]
  all_goals
    congr 2
    funext k
    cases k <;> simp [Function.update, tape]

private theorem step_column (carry : Bool) (left right scratch : List Bool)
    (nonempty : left ≠ [] ∨ right ≠ []) :
    let a := left.head?.getD false
    let b := right.head?.getD false
    machine.step (cfg .add carry [] left right scratch []) =
      some (cfg .add (nextCarry carry a b) [] left.tail right.tail (digit carry a b :: scratch) []) := by
  cases left <;> cases right
  · simp at nonempty
  all_goals
    simp [tape, TM2.step, TM2.stepAux, Function.update]
    congr 2
    funext k
    cases k <;> simp [Function.update, tape]

private theorem step_carry_end (carry : Bool) (scratch : List Bool) :
    machine.step (cfg .add carry [] [] [] scratch []) =
      some (cfg .emit false [] [] [] ((if carry then [true] else []) ++ scratch) []) := by
  cases carry <;> simp [tape, TM2.step, TM2.stepAux, Function.update]
  all_goals
    congr 2
    funext k
    cases k <;> simp [Function.update, tape]

private theorem step_emit (bit : Bool) (scratch output : List Bool) :
    machine.step (cfg .emit false [] [] [] (bit :: scratch) output) =
      some (cfg .emit false [] [] [] scratch (bit :: output)) := by
  simp [tape, TM2.step, TM2.stepAux]
  congr 2
  funext k
  cases k <;> simp [Function.update, tape]

private theorem step_emit_end (output : List Bool) :
    machine.step (cfg .emit false [] [] [] [] output) = some (haltList machine output) := by
  rw [halt_eq]
  simp [tape, TM2.step, TM2.stepAux]
  congr 2
  funext k
  cases k <;> simp [Function.update, tape]

private def readInTime (r : Bool) (word : List Bool) (source : List (Option Bool))
    (left right scratch : List Bool) :
    EvalsToInTime machine.step (cfg (.read r) false (word.map some ++ none :: source) left right scratch [])
      (some (cfg (.load r) false source left right (word.reverse ++ scratch) [])) (word.length + 1) := by
  induction word generalizing scratch with
  | nil => exact oneStep (step_delimiter r source left right scratch)
  | cons x xs ih =>
    simpa only [List.map_cons, List.cons_append, List.nil_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm 1 (xs.length + 1)] using
      thenRun (oneStep (step_read r x (xs.map some ++ none :: source) left right scratch)) (ih (x :: scratch))

private def loadInTime (r : Bool) (scratch operand left right : List Bool) (source : List (Option Bool)) :
    EvalsToInTime machine.step
      (cfg (.load r) false source (loadedLeft r operand left) (loadedRight r operand right) scratch [])
      (some (cfg (afterLoad r) false source (loadedLeft r (scratch.reverse ++ operand) left)
        (loadedRight r (scratch.reverse ++ operand) right) [] [])) (scratch.length + 1) := by
  induction scratch generalizing operand with
  | nil => exact oneStep (step_load_end r source left right operand)
  | cons x xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length + 1)] using
      thenRun (oneStep (step_load r x source left right operand xs)) (ih (x :: operand))

/-- Starting with the two operand tapes loaded and one carry bit, execute the core
adder. It emits one digit per column, and emits a final bit exactly when needed. -/
def columnsInTime (carry : Bool) (left right scratch : List Bool) :
    EvalsToInTime machine.step (cfg .add carry [] left right scratch [])
      (some (cfg .emit false [] [] [] ((addWords carry left right).reverse ++ scratch) []))
      (max left.length right.length + 1) := by
  induction left generalizing carry right scratch with
  | nil =>
    induction right generalizing carry scratch with
    | nil =>
      rw [addWords]
      cases carry
      · exact oneStep (step_carry_end false scratch)
      · exact oneStep (step_carry_end true scratch)
    | cons y ys ih =>
      have h := oneStep (step_column carry [] (y :: ys) scratch (Or.inr (by simp)))
      change EvalsToInTime machine.step (cfg .add carry [] [] (y :: ys) scratch [])
        (some (cfg .add (nextCarry carry false y) [] [] ys (digit carry false y :: scratch) [])) 1 at h
      simpa only [addWords, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
        List.length_nil, Nat.zero_max, Nat.add_comm 1 (ys.length + 1)] using
        thenRun h (ih (nextCarry carry false y) (digit carry false y :: scratch))
  | cons x xs ih =>
    cases right with
    | nil =>
      have h := oneStep (step_column carry (x :: xs) [] scratch (Or.inl (by simp)))
      change EvalsToInTime machine.step (cfg .add carry [] (x :: xs) [] scratch [])
        (some (cfg .add (nextCarry carry x false) [] xs [] (digit carry x false :: scratch) [])) 1 at h
      simpa only [addWords, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
        List.length_nil, Nat.max_zero, Nat.add_comm 1 (xs.length + 1)] using
        thenRun h (ih (nextCarry carry x false) [] (digit carry x false :: scratch))
    | cons y ys =>
      have h := oneStep (step_column carry (x :: xs) (y :: ys) scratch (Or.inl (by simp)))
      change EvalsToInTime machine.step (cfg .add carry [] (x :: xs) (y :: ys) scratch [])
        (some (cfg .add (nextCarry carry x y) [] xs ys (digit carry x y :: scratch) [])) 1 at h
      simpa only [addWords, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
        Nat.add_max_add_right, Nat.add_comm 1 (max xs.length ys.length + 1)] using
        thenRun h (ih (nextCarry carry x y) ys (digit carry x y :: scratch))

private def emitInTime (scratch output : List Bool) :
    EvalsToInTime machine.step (cfg .emit false [] [] [] scratch output)
      (some (haltList machine (scratch.reverse ++ output))) (scratch.length + 1) := by
  induction scratch generalizing output with
  | nil => exact oneStep (step_emit_end output)
  | cons x xs ih =>
    let final := xs.reverse ++ x :: output
    have hWords : (x :: xs).reverse ++ output = final := by simp [final, List.reverse_cons, List.append_assoc]
    have hTime : 1 + (xs.length + 1) ≤ (x :: xs).length + 1 := by
      simp only [List.length_cons]
      omega
    have h := enlargeTime (thenRun (oneStep (step_emit x xs output)) (ih (x :: output))) hTime
    exact cast (congrArg (fun out : List Bool =>
      EvalsToInTime machine.step (cfg .emit false [] [] [] (x :: xs) output)
        (some (haltList machine out)) ((x :: xs).length + 1)) hWords.symm) h

/-- The machine computes carry addition on two framed words, including moving both
inputs onto their separate operand tapes and reversing the result. -/
def framedWordsInTime (left right : List Bool) :
    TM2OutputsInTime machine (frameLPBitLists [left, right]) (some (addWords false left right))
      (2 * (left.length + right.length) + max left.length right.length +
        (addWords false left right).length + 6) := by
  let rest := right.map some ++ [none]
  let output := addWords false left right
  have hInit : initList machine (frameLPBitLists [left, right]) =
      cfg (.read false) false (left.map some ++ none :: rest) [] [] [] [] := by
    rw [init_eq]
    simp only [frameLPBitLists, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      List.singleton_append, rest]
  have hL := readInTime false left rest [] [] []
  have hLoadL := loadInTime false left.reverse [] [] [] rest
  have hR := readInTime true right [] left [] []
  have hLoadR := loadInTime true right.reverse [] left [] []
  have hSum := columnsInTime false left right []
  have hEmit := emitInTime output.reverse []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hL hLoadL hR hLoadR hSum hEmit
  have h₁ : EvalsToInTime machine.step (cfg (.read false) false (left.map some ++ none :: rest) [] [] [] [])
      (some (cfg (.read true) false rest left [] [] [])) (left.length + 1 + (left.length + 1)) :=
    thenRun hL hLoadL
  have h₂ : EvalsToInTime machine.step (cfg (.read true) false rest left [] [] [])
      (some (cfg .add false [] left right [] [])) (right.length + 1 + (right.length + 1)) :=
    thenRun hR hLoadR
  change EvalsToInTime machine.step (initList machine (frameLPBitLists [left, right]))
    (some (haltList machine output)) _
  rw [hInit]
  exact enlargeTime (thenRun (thenRun (thenRun h₁ h₂) hSum) hEmit) (by dsimp only [output]; omega)

/-- Exact machine time is linear in the two Mathlib binary operand lengths. -/
def natAddTime (left right : ℕ) : ℕ :=
  2 * ((encodeNat left).length + (encodeNat right).length) +
    2 * max (encodeNat left).length (encodeNat right).length + 7

/-- Add two canonical least-significant-bit-first operands under the existing delimiter
framing. The output is exactly Mathlib's canonical bit encoding of their sum. -/
def addNatInTime (left right : ℕ) :
    RunsInTime transducer (frameLPBitLists [encodeNat left, encodeNat right]) (encodeNat (left + right))
      (natAddTime left right) := by
  have hLength := addWords_length false (encodeNat left) (encodeNat right)
  have h := framedWordsInTime (encodeNat left) (encodeNat right)
  rw [addWords_encodeNat] at h hLength
  change TM2OutputsInTime machine ((frameLPBitLists [encodeNat left, encodeNat right]).map id)
    (some ((encodeNat (left + right)).map id)) _
  erw [List.map_id, List.map_id]
  exact enlargeTime h (by unfold natAddTime; omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BinaryAddition
