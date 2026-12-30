import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic

/-! # A finite-stack machine for reading source field boundaries

The input has two length-prefixed words, followed by sign bits and pairs of
length-prefixed magnitude words. The machine replaces each length by an end
marker after that payload. It emits a sign as a separate one-bit field.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceFieldMachine

open StateTransition Turing

inductive Field where
  | firstSize | secondSize | numerator | denominator
  deriving DecidableEq

inductive Track where
  | source | counter | reverse | output
  deriving DecidableEq

instance : Fintype Track :=
  ⟨{.source, .counter, .reverse, .output}, by intro k; cases k <;> simp⟩

inductive Phase where
  | prefix (field : Field)
  | payload (field : Field)
  | sign
  | emit
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.prefix .firstSize, .prefix .secondSize, .prefix .numerator, .prefix .denominator,
    .payload .firstSize, .payload .secondSize, .payload .numerator, .payload .denominator,
    .sign, .emit}, by
      intro p
      rcases p with (f | f | _ | _) <;> first | (cases f <;> simp) | simp⟩

def afterField : Field → Phase
  | .firstSize => .prefix .secondSize
  | .numerator => .prefix .denominator
  | .secondSize | .denominator => .sign

abbrev Alphabet : Track → Type
  | .source => Bool
  | .counter => Unit
  | .reverse | .output => Option Bool

private abbrev Local := Option (Option Bool)
private abbrev Command := TM2.Stmt Alphabet Phase Local

private def go (phase : Phase) : Command := .load (fun _ => none) (.goto fun _ => phase)

private def readSource (next : Command) : Command :=
  .pop .source (fun _ bit => bit.map some) next

private def writeReverse (next : Command) : Command :=
  .push .reverse (fun s => s.getD none) next

private def writeOutput (next : Command) : Command :=
  .push .output (fun s => s.getD none) next

private def instructions : Phase → Command
  | .prefix field => readSource
      (.branch (fun s => s == some (some true))
        (.push .counter (fun _ => ()) (go (.prefix field)))
        (go (.payload field)))
  | .payload field => .pop .counter (fun _ mark => mark.map fun _ => none)
      (.branch Option.isNone
        (.push .reverse (fun _ => none) (go (afterField field)))
        (readSource (writeReverse (go (.payload field)))))
  | .sign => readSource
      (.branch Option.isNone (go .emit)
        (writeReverse (.push .reverse (fun _ => none) (go (.prefix .numerator)))))
  | .emit => .pop .reverse (fun _ symbol => symbol)
      (.branch Option.isNone (.load (fun _ => none) .halt)
        (writeOutput (go .emit)))

/-- A finite machine from ordinary bits to framed bits. -/
def machine : FinTM2 where
  K := Track
  k₀ := .source
  k₁ := .output
  Γ := Alphabet
  Λ := Phase
  main := .prefix .firstSize
  σ := Local
  initialState := none
  m := instructions

def auxiliary : TM2ComputableAux Bool (Option Bool) where
  tm := machine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem finiteAlphabet (k : machine.K) : Finite (machine.Γ k) := by
  change Finite (Alphabet k)
  cases k <;> infer_instance

private def tapes (source : List Bool) (counter : List Unit)
    (acc output : List (Option Bool)) : ∀ k, List (Alphabet k)
  | .source => source
  | .counter => counter
  | .reverse => acc
  | .output => output

def config (phase : Option Phase) (source : List Bool) (counter : List Unit)
    (acc output : List (Option Bool)) : machine.Cfg where
  l := phase
  var := none
  stk := tapes source counter acc output

@[simp] theorem initial (bits : List Bool) :
    initList machine bits = config (some (.prefix .firstSize)) bits [] [] [] := by
  unfold initList config
  congr 1
  funext k
  change Track at k
  cases k <;> rfl

@[simp] theorem final (bits : List (Option Bool)) :
    haltList machine bits = config none [] [] [] bits := by
  unfold haltList config
  congr 1
  funext k
  change Track at k
  cases k <;> rfl

@[simp] private theorem tapes_source (b : List Bool) (c : List Unit) (r o : List (Option Bool)) :
    tapes b c r o .source = b := rfl

@[simp] private theorem tapes_counter (b : List Bool) (c : List Unit) (r o : List (Option Bool)) :
    tapes b c r o .counter = c := rfl

@[simp] private theorem tapes_reverse (b : List Bool) (c : List Unit) (r o : List (Option Bool)) :
    tapes b c r o .reverse = r := rfl

@[simp] private theorem tapes_output (b : List Bool) (c : List Unit) (r o : List (Option Bool)) :
    tapes b c r o .output = o := rfl

@[simp] private theorem write_source (b : List Bool) (c : List Unit) (r o : List (Option Bool))
    (v : List Bool) : Function.update (tapes b c r o) .source v = tapes v c r o := by
  funext k
  cases k <;> simp [tapes]

@[simp] private theorem write_counter (b : List Bool) (c : List Unit) (r o : List (Option Bool))
    (v : List Unit) : Function.update (tapes b c r o) .counter v = tapes b v r o := by
  funext k
  cases k <;> simp [tapes]

@[simp] private theorem write_reverse (b : List Bool) (c : List Unit) (r o : List (Option Bool))
    (v : List (Option Bool)) : Function.update (tapes b c r o) .reverse v = tapes b c v o := by
  funext k
  cases k <;> simp [tapes]

@[simp] private theorem write_output (b : List Bool) (c : List Unit) (r o : List (Option Bool))
    (v : List (Option Bool)) : Function.update (tapes b c r o) .output v = tapes b c r v := by
  funext k
  cases k <;> simp [tapes]

attribute [local simp] machine config instructions readSource writeReverse writeOutput go TM2.step TM2.stepAux

private theorem step_prefix_true (f : Field) (b : List Bool) (c : List Unit) (r o : List (Option Bool)) :
    machine.step (config (some (.prefix f)) (true :: b) c r o) =
      some (config (some (.prefix f)) b (() :: c) r o) := by
  simp
  congr 2
  funext k
  cases k <;> simp [Function.update, tapes]

private theorem step_prefix_false (f : Field) (b : List Bool) (c : List Unit) (r o : List (Option Bool)) :
    machine.step (config (some (.prefix f)) (false :: b) c r o) =
      some (config (some (.payload f)) b c r o) := by
  simp
  congr 2
  funext k
  cases k <;> simp [Function.update, tapes]

private theorem step_payload_bit (f : Field) (bit : Bool) (b : List Bool) (c : List Unit)
    (r o : List (Option Bool)) :
    machine.step (config (some (.payload f)) (bit :: b) (() :: c) r o) =
      some (config (some (.payload f)) b c (some bit :: r) o) := by
  simp
  congr 2
  funext k
  cases k <;> simp [Function.update, tapes]

private theorem step_payload_end (f : Field) (b : List Bool) (r o : List (Option Bool)) :
    machine.step (config (some (.payload f)) b [] r o) =
      some (config (some (afterField f)) b [] (none :: r) o) := by
  simp
  congr 2
  funext k
  cases k <;> simp [Function.update, tapes]

theorem step_sign_bit (bit : Bool) (b : List Bool) (r o : List (Option Bool)) :
    machine.step (config (some .sign) (bit :: b) [] r o) =
      some (config (some (.prefix .numerator)) b [] (none :: some bit :: r) o) := by
  simp
  congr 2
  funext k
  cases k <;> simp [Function.update, tapes]

theorem step_sign_end (r o : List (Option Bool)) :
    machine.step (config (some .sign) [] [] r o) =
      some (config (some .emit) [] [] r o) := by
  simp
  congr 2
  funext k
  cases k <;> simp [Function.update, tapes]

private theorem step_emit_symbol (a : Option Bool) (r o : List (Option Bool)) :
    machine.step (config (some .emit) [] [] (a :: r) o) =
      some (config (some .emit) [] [] r (a :: o)) := by
  simp
  congr 2
  funext k
  cases k <;> simp [Function.update, tapes]

private theorem step_emit_end (o : List (Option Bool)) :
    machine.step (config (some .emit) [] [] [] o) = some (config none [] [] [] o) := by
  simp
  congr 2
  funext k
  cases k <;> simp [Function.update, tapes]


private def before {a b c : machine.Cfg} {n : ℕ} (h : machine.step a = some b)
    (run : EvalsToInTime machine.step b (some c) n) :
    EvalsToInTime machine.step a (some c) (n + 1) :=
  EvalsToInTime.trans machine.step 1 n a b (some c) ⟨⟨1, h⟩, le_rfl⟩ run

private def readPrefix (f : Field) (n haveCount : ℕ) (b : List Bool) (r o : List (Option Bool)) :
    EvalsToInTime machine.step
      (config (some (.prefix f)) (List.replicate n true ++ false :: b)
        (List.replicate haveCount ()) r o)
      (some (config (some (.payload f)) b (List.replicate (haveCount + n) ()) r o)) (n + 1) := by
  induction n generalizing haveCount with
  | zero => exact ⟨⟨1, step_prefix_false _ _ _ _ _⟩, le_rfl⟩
  | succ n ih =>
    simpa only [List.replicate_succ, List.cons_append, Nat.succ_add, Nat.add_succ] using
      before (step_prefix_true f (List.replicate n true ++ false :: b) (List.replicate haveCount ()) r o)
        (ih (haveCount + 1))

private def readPayload (f : Field) (word tail : List Bool) (r o : List (Option Bool)) :
    EvalsToInTime machine.step
      (config (some (.payload f)) (word ++ tail) (List.replicate word.length ()) r o)
      (some (config (some (afterField f)) tail [] (none :: (word.map some).reverse ++ r) o))
      (word.length + 1) := by
  induction word generalizing r with
  | nil => exact ⟨⟨1, step_payload_end _ _ _ _⟩, le_rfl⟩
  | cons bit word ih =>
    simpa only [List.length_cons, List.replicate_succ, List.map_cons, List.reverse_cons,
      List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using
      before (step_payload_bit f bit (word ++ tail) (List.replicate word.length ()) r o)
        (ih (some bit :: r))

/-- Decode one unary-length-prefixed word and leave the unconsumed suffix in
place. The frame goes to the reversed output buffer. -/
def readWord (f : Field) (word tail : List Bool) (r o : List (Option Bool)) :
    EvalsToInTime machine.step
      (config (some (.prefix f)) ((List.replicate word.length true ++ [false] ++ word) ++ tail) [] r o)
      (some (config (some (afterField f)) tail [] (none :: (word.map some).reverse ++ r) o))
      (2 * (word.length + 1)) := by
  have first := readPrefix f word.length 0 (word ++ tail) r o
  simp only [Nat.zero_add, List.replicate_zero] at first
  have next := readPayload f word tail r o
  simpa only [Nat.zero_add, List.replicate_zero, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, two_mul] using
    EvalsToInTime.trans machine.step _ _ _ _ _ first next

/-- Reverse the buffer into the result tape and halt. -/
def emit (r o : List (Option Bool)) :
    EvalsToInTime machine.step (config (some .emit) [] [] r o)
      (some (config none [] [] [] (r.reverse ++ o))) (r.length + 1) := by
  induction r generalizing o with
  | nil => exact ⟨⟨1, step_emit_end _⟩, le_rfl⟩
  | cons a r ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      before (step_emit_symbol a r o) (ih (a :: o))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceFieldMachine
