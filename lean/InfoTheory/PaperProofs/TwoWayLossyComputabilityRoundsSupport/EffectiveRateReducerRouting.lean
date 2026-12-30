import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic

/-! # Finite-stack routing of a retained source and framed LP replies -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerMachine

open StateTransition Turing

abbrev ReplySymbol := Option Bool
abbrev Tagged := Sum Bool ReplySymbol
abbrev Local := Option Tagged

inductive Track where
  | input | reversed | source | replies | reversedWord | word
  deriving DecidableEq

instance : Fintype Track :=
  ⟨{.input, .reversed, .source, .replies, .reversedWord, .word}, by intro t; cases t <;> simp⟩

inductive Phase where
  | reverseInput | routeInput | readFrame | reverseWord | wordReady
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.reverseInput, .routeInput, .readFrame, .reverseWord, .wordReady}, by intro p; cases p <;> simp⟩

abbrev Alphabet : Track → Type
  | .input | .reversed => Tagged
  | .replies => ReplySymbol
  | .source | .reversedWord | .word => Bool

instance alphabetFintype (t : Track) : Fintype (Alphabet t) := by
  cases t <;> dsimp only [Alphabet] <;> infer_instance

abbrev Command := TM2.Stmt Alphabet Phase Local

private def jump (next : Phase) : Command :=
  .load (fun _ => none) (.goto (fun _ => next))

private def symbol (s : Local) : Tagged := s.getD (.inl false)

private def sourceBit : Tagged → Bool
  | .inl b => b
  | .inr _ => false

private def replySymbol : Tagged → ReplySymbol
  | .inl _ => none
  | .inr b => b

private def isSource : Tagged → Bool
  | .inl _ => true
  | .inr _ => false

/-- Reverse the tagged input, then split it into typed tracks in original order.
Each reply frame is transferred into a raw binary word at `wordReady`. -/
def program : Phase → Command
  | .reverseInput =>
      .pop .input (fun _ t => t)
        (.branch Option.isNone (jump .routeInput)
          (.push .reversed symbol (jump .reverseInput)))
  | .routeInput =>
      .pop .reversed (fun _ t => t)
        (.branch Option.isNone (jump .readFrame)
          (.branch (fun s => isSource (symbol s))
            (.push .source (fun s => sourceBit (symbol s)) (jump .routeInput))
            (.push .replies (fun s => replySymbol (symbol s)) (jump .routeInput))))
  | .readFrame =>
      .pop .replies (fun _ t => t.map Sum.inr)
        (.branch Option.isNone (.load (fun _ => none) .halt)
          (.branch (fun s => (replySymbol (symbol s)).isNone) (jump .reverseWord)
            (.push .reversedWord (fun s => (replySymbol (symbol s)).getD false) (jump .readFrame))))
  | .reverseWord =>
      .pop .reversedWord (fun _ t => t.map Sum.inl)
        (.branch Option.isNone (jump .wordReady)
          (.push .word (fun s => sourceBit (symbol s)) (jump .reverseWord)))
  | .wordReady => .halt

/-- Finite-alphabet machine for the routing prefix of the reducer. -/
def machine : FinTM2 where
  K := Track
  k₀ := .input
  k₁ := .word
  Γ := Alphabet
  Λ := Phase
  main := .reverseInput
  σ := Local
  initialState := none
  m := program

theorem finiteAlphabet (t : machine.K) : Finite (machine.Γ t) :=
  Fintype.finite (alphabetFintype t)

private def tapes (input scratch : List Tagged) (source : List Bool)
    (replies : List ReplySymbol) (more word : List Bool) : (t : Track) → List (Alphabet t)
  | .input => input
  | .reversed => scratch
  | .source => source
  | .replies => replies
  | .reversedWord => more
  | .word => word

def configuration (p : Phase) (input scratch : List Tagged) (source : List Bool)
    (replies : List ReplySymbol) (more word : List Bool) : machine.Cfg :=
  ⟨some p, none, tapes input scratch source replies more word⟩

attribute [simp] tapes.eq_1 tapes.eq_2 tapes.eq_3 tapes.eq_4 tapes.eq_5 tapes.eq_6

private def timedStep {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 := ⟨⟨1, h⟩, le_rfl⟩

private def timedThen {a b c : machine.Cfg} {m n : ℕ}
    (left : EvalsToInTime machine.step a (some b) m) (right : EvalsToInTime machine.step b (some c) n) :
    EvalsToInTime machine.step a (some c) (m + n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans machine.step m n a b (some c) left right

private theorem reverseInput_cons (t : Tagged) (i s : List Tagged) (x : List Bool)
    (r : List ReplySymbol) (y w : List Bool) :
    machine.step (configuration .reverseInput (t :: i) s x r y w) =
      some (configuration .reverseInput i (t :: s) x r y w) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, program, symbol, jump]
  congr 2
  funext track
  cases track <;> rfl

private theorem reverseInput_nil (s : List Tagged) (x : List Bool)
    (r : List ReplySymbol) (y w : List Bool) :
    machine.step (configuration .reverseInput [] s x r y w) =
      some (configuration .routeInput [] s x r y w) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, program, jump]
  congr 2
  funext track
  cases track <;> rfl

private def reverseInputInTime (i s : List Tagged) (x : List Bool)
    (r : List ReplySymbol) (y w : List Bool) :
    EvalsToInTime machine.step (configuration .reverseInput i s x r y w)
      (some (configuration .routeInput [] (i.reverse ++ s) x r y w)) (i.length + 1) := by
  induction i generalizing s with
  | nil => simpa using timedStep (reverseInput_nil s x r y w)
  | cons t i ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      timedThen (timedStep (reverseInput_cons t i s x r y w)) (ih (t :: s))

private theorem routeInput_source (b : Bool) (s : List Tagged) (x : List Bool)
    (r : List ReplySymbol) (y w : List Bool) :
    machine.step (configuration .routeInput [] (.inl b :: s) x r y w) =
      some (configuration .routeInput [] s (b :: x) r y w) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, program, symbol, isSource, sourceBit, jump]
  congr 2
  funext track
  cases track <;> rfl

private theorem routeInput_reply (b : ReplySymbol) (s : List Tagged) (x : List Bool)
    (r : List ReplySymbol) (y w : List Bool) :
    machine.step (configuration .routeInput [] (.inr b :: s) x r y w) =
      some (configuration .routeInput [] s x (b :: r) y w) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, program, symbol, isSource, replySymbol, jump]
  congr 2
  funext track
  cases track <;> rfl

private theorem routeInput_nil (x : List Bool) (r : List ReplySymbol) (y w : List Bool) :
    machine.step (configuration .routeInput [] [] x r y w) =
      some (configuration .readFrame [] [] x r y w) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, program, jump]
  congr 2
  funext track
  cases track <;> rfl

private def sourceLetters (xs : List Tagged) : List Bool :=
  xs.filterMap fun
    | .inl b => some b
    | .inr _ => none

private def replyLetters (xs : List Tagged) : List ReplySymbol :=
  xs.filterMap fun
    | .inl _ => none
    | .inr b => some b

private def routeInputInTime (s : List Tagged) (x : List Bool) (r : List ReplySymbol)
    (y w : List Bool) : EvalsToInTime machine.step (configuration .routeInput [] s x r y w)
      (some (configuration .readFrame [] [] ((sourceLetters s).reverse ++ x)
        ((replyLetters s).reverse ++ r) y w)) (s.length + 1) := by
  induction s generalizing x r with
  | nil => simpa [sourceLetters, replyLetters] using timedStep (routeInput_nil x r y w)
  | cons a s ih =>
    cases a with
    | inl b =>
      simpa [sourceLetters, replyLetters, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        timedThen (timedStep (routeInput_source b s x r y w)) (ih (b :: x) r)
    | inr b =>
      simpa [sourceLetters, replyLetters, List.reverse_cons, List.append_assoc,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        timedThen (timedStep (routeInput_reply b s x r y w)) (ih x (b :: r))

private theorem initialConfiguration (input : List Tagged) :
    initList machine input = configuration .reverseInput input [] [] [] [] [] := by
  simp only [initList, configuration, machine]
  congr 1
  funext t
  cases t <;> rfl

/-- Route all preserved source bits and framed replies to their respective typed
stacks in order. The state is ready to read the first rational reply frame. -/
def splitTaggedInputInTime (source : List Bool) (replies : List ReplySymbol) :
    let input := source.map Sum.inl ++ replies.map Sum.inr
    EvalsToInTime machine.step (initList machine input)
      (some (configuration .readFrame [] [] source replies [] [])) (2 * input.length + 2) := by
  let input : List Tagged := source.map Sum.inl ++ replies.map Sum.inr
  have h₁ := reverseInputInTime input [] [] [] [] []
  simp only [List.append_nil] at h₁
  have h₂ := routeInputInTime input.reverse [] [] [] []
  have hs : (sourceLetters input.reverse).reverse = source := by
    simp [sourceLetters, input, List.filterMap_reverse, List.filterMap_append, List.filterMap_map]
  have hr : (replyLetters input.reverse).reverse = replies := by
    simp [replyLetters, input, List.filterMap_reverse, List.filterMap_append, List.filterMap_map]
  simp only [hs, hr, List.append_nil, List.length_reverse] at h₂
  change EvalsToInTime machine.step (initList machine input)
    (some (configuration .readFrame [] [] source replies [] [])) (2 * input.length + 2)
  rw [initialConfiguration]
  simpa [input, two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using timedThen h₁ h₂

private theorem readFrame_bit (b : Bool) (r : List ReplySymbol) (x y w : List Bool) :
    machine.step (configuration .readFrame [] [] x (some b :: r) y w) =
      some (configuration .readFrame [] [] x r (b :: y) w) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, program, symbol, replySymbol, jump]
  congr 2
  funext track
  cases track <;> rfl

private theorem readFrame_delimiter (r : List ReplySymbol) (x y w : List Bool) :
    machine.step (configuration .readFrame [] [] x (none :: r) y w) =
      some (configuration .reverseWord [] [] x r y w) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, program, symbol, replySymbol, jump]
  congr 2
  funext track
  cases track <;> rfl

private def readFrameInTime (bits : List Bool) (r : List ReplySymbol) (x y w : List Bool) :
    EvalsToInTime machine.step (configuration .readFrame [] [] x (bits.map some ++ none :: r) y w)
      (some (configuration .reverseWord [] [] x r (bits.reverse ++ y) w)) (bits.length + 1) := by
  induction bits generalizing y with
  | nil => simpa using timedStep (readFrame_delimiter r x y w)
  | cons b bits ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using timedThen (timedStep (readFrame_bit b (bits.map some ++ none :: r) x y w))
        (ih (b :: y))

private theorem reverseWord_cons (b : Bool) (r : List ReplySymbol) (x y w : List Bool) :
    machine.step (configuration .reverseWord [] [] x r (b :: y) w) =
      some (configuration .reverseWord [] [] x r y (b :: w)) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, program, symbol, sourceBit, jump]
  congr 2
  funext track
  cases track <;> rfl

private theorem reverseWord_nil (r : List ReplySymbol) (x w : List Bool) :
    machine.step (configuration .reverseWord [] [] x r [] w) =
      some (configuration .wordReady [] [] x r [] w) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, program, jump]
  congr 2
  funext track
  cases track <;> rfl

private def reverseWordInTime (y : List Bool) (r : List ReplySymbol) (x w : List Bool) :
    EvalsToInTime machine.step (configuration .reverseWord [] [] x r y w)
      (some (configuration .wordReady [] [] x r [] (y.reverse ++ w))) (y.length + 1) := by
  induction y generalizing w with
  | nil => simpa using timedStep (reverseWord_nil r x w)
  | cons b y ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using timedThen (timedStep (reverseWord_cons b r x y w)) (ih (b :: w))

/-- Read and remove the first reply frame. The raw word is in its original order
on the word tape, and the source and remaining reply symbols are retained. -/
def readReplyWordInTime (source bits : List Bool) (tail : List ReplySymbol) :
    EvalsToInTime machine.step
      (configuration .readFrame [] [] source (bits.map some ++ none :: tail) [] [])
      (some (configuration .wordReady [] [] source tail [] bits)) (2 * bits.length + 2) := by
  have read := readFrameInTime bits tail source [] []
  simp only [List.append_nil] at read
  have reverse := reverseWordInTime bits.reverse tail source []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at reverse
  simpa [two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using timedThen read reverse

/-- The reducer prefix routes the contextual input and exposes its first raw
binary reply. This is the continuation point for the rational decoder. -/
def routeFirstReplyInTime (source bits : List Bool) (tail : List ReplySymbol) :
    let replies := bits.map some ++ none :: tail
    let input : List Tagged := source.map Sum.inl ++ replies.map Sum.inr
    EvalsToInTime machine.step (initList machine input)
      (some (configuration .wordReady [] [] source tail [] bits))
      ((2 * input.length + 2) + (2 * bits.length + 2)) :=
  timedThen (splitTaggedInputInTime source (bits.map some ++ none :: tail))
    (readReplyWordInTime source bits tail)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerMachine
