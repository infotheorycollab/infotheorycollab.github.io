import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPCallComposition
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerRouting

/-! # Ordered reply delivery to a finite-stack reducer -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerMachine

open StateTransition Turing

/-- The reducer's commands and its tape-level representation of the current accumulator.
The source and remaining framed replies live on the routing machine's own tapes. -/
structure Driver (J L τ A : Type) (Δ : J → Type) where
  returnTo : L
  instructions : L → LPCallMachine.Statement machine Δ L τ
  state : A → τ
  storage : (accumulator : A) → (j : J) → List (Δ j)

namespace Driver

variable {J L τ A : Type} {Δ : J → Type} (driver : Driver J L τ A Δ)

abbrev Cfg (J L τ : Type) (Δ : J → Type) :=
  TM2.Cfg (LPCallMachine.Alphabet machine.Γ Δ) (machine.Λ ⊕ L) (machine.σ × τ)

def step [DecidableEq J] : Cfg J L τ Δ → Option (Cfg J L τ Δ) :=
  TM2.step (LPCallMachine.program machine driver.returnTo driver.instructions)

/-- The next step will read the first frame. Its format is the dispatcher format,
one optional bit per symbol and one end delimiter per reply. -/
def readConfig (source : List Bool) (messages : List (List Bool)) (accumulator : A) :
    Cfg J L τ Δ :=
  LPCallMachine.configuration driver.returnTo
    (configuration .readFrame [] [] source (messages.flatMap fun bits => bits.map some ++ [none]) [] [])
    (driver.state accumulator) (driver.storage accumulator)

/-- The next step returns control to the reducer with the raw reply word. -/
def wordConfig (source bits : List Bool) (messages : List (List Bool)) (accumulator : A) :
    Cfg J L τ Δ :=
  LPCallMachine.configuration driver.returnTo
    (configuration .wordReady [] [] source (messages.flatMap fun word => word.map some ++ [none]) [] bits)
    (driver.state accumulator) (driver.storage accumulator)

def initialConfig (input : List Tagged) (accumulator : A) : Cfg J L τ Δ :=
  LPCallMachine.configuration driver.returnTo (initList machine input)
    (driver.state accumulator) (driver.storage accumulator)

/-- A raw reply is made available without changing the reducer's accumulator. -/
def deliverReplyInTime [DecidableEq J] (source bits : List Bool) (messages : List (List Bool))
    (accumulator : A) :
    EvalsToInTime driver.step (driver.readConfig source (bits :: messages) accumulator)
      (some (driver.wordConfig source bits messages accumulator)) (2 * bits.length + 2) := by
  let tail := messages.flatMap fun word => word.map some ++ [none]
  have run := LPCallMachine.reachInTime machine driver.returnTo driver.instructions
    (driver.state accumulator) (driver.storage accumulator) _ _
    (readReplyWordInTime source bits tail)
  simpa [step, readConfig, wordConfig, tail, List.flatMap_cons, List.append_assoc] using run

private def thenInTime {C : Type} {step : C → Option C} {a b c : C} {m n : ℕ}
    (first : EvalsToInTime step a (some b) m) (next : EvalsToInTime step b (some c) n) :
    EvalsToInTime step a (some c) (m + n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans step m n a b (some c) first next

/-- Accumulate the delivery cost and the certified machine time of the per-reply visits. -/
def replyFoldTime (update : A → List Bool → A) (visitTime : A → List Bool → ℕ) :
    A → List (List Bool) → ℕ
  | _, [] => 0
  | a, bits :: more =>
    (2 * bits.length + 2 + visitTime a bits) + replyFoldTime update visitTime (update a bits) more

/-- Each frame is delivered to its exact continuation in input order. The same
concrete reducer program runs each visit on the raw word and returns to the reader. -/
def foldRepliesInTime [DecidableEq J] (source : List Bool)
    (update : A → List Bool → A) (visitTime : A → List Bool → ℕ)
    (visit : ∀ (a : A) (bits : List Bool) (more : List (List Bool)),
      EvalsToInTime driver.step (driver.wordConfig source bits more a)
        (some (driver.readConfig source more (update a bits))) (visitTime a bits))
    (a : A) (messages : List (List Bool)) :
    EvalsToInTime driver.step (driver.readConfig source messages a)
      (some (driver.readConfig source [] (messages.foldl update a)))
      (replyFoldTime update visitTime a messages) := by
  induction messages generalizing a with
  | nil => exact EvalsToInTime.refl _ _
  | cons bits more ih =>
    exact thenInTime (thenInTime (driver.deliverReplyInTime source bits more a) (visit a bits more))
      (ih (update a bits))

/-- Starting from the actual tagged input, preserve the source and run the visits
on the framed replies. The driver is positioned to extract its final accumulator. -/
def foldContextInTime [DecidableEq J] (source : List Bool)
    (update : A → List Bool → A) (visitTime : A → List Bool → ℕ)
    (visit : ∀ (a : A) (bits : List Bool) (more : List (List Bool)),
      EvalsToInTime driver.step (driver.wordConfig source bits more a)
        (some (driver.readConfig source more (update a bits))) (visitTime a bits))
    (a : A) (messages : List (List Bool)) :
    let input := source.map Sum.inl ++
      (messages.flatMap fun bits => bits.map some ++ [none]).map Sum.inr
    EvalsToInTime driver.step (driver.initialConfig input a)
      (some (driver.readConfig source [] (messages.foldl update a)))
      ((2 * input.length + 2) + replyFoldTime update visitTime a messages) :=
  thenInTime (LPCallMachine.reachInTime machine driver.returnTo driver.instructions
    (driver.state a) (driver.storage a) _ _
    (splitTaggedInputInTime source (messages.flatMap fun bits => bits.map some ++ [none])))
    (driver.foldRepliesInTime source update visitTime visit a messages)

/-- The routing part of the loop is twice the reply frame length. A uniform
machine-time bound for each visit then scales by the number of reply frames. -/
theorem replyFoldTime_le (update : A → List Bool → A) (visitTime : A → List Bool → ℕ)
    (a : A) (messages : List (List Bool)) (bound : ℕ)
    (h : ∀ a bits, bits ∈ messages → visitTime a bits ≤ bound) :
    replyFoldTime update visitTime a messages ≤
      2 * (messages.flatMap fun bits => bits.map some ++ [none]).length + bound * messages.length := by
  induction messages generalizing a with
  | nil => simp [replyFoldTime]
  | cons bits more ih =>
    have hFirst := h a bits List.mem_cons_self
    have hRest := ih (update a bits) fun b w hw => h b w (List.mem_cons_of_mem _ hw)
    simp only [replyFoldTime, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, List.length_nil, Nat.mul_add] at *
    omega

/-- Package the routing and reducer commands as the tagged-input binary-output
transducer expected by the exact LP dispatcher composition. -/
abbrev asTransducer [DecidableEq J] [Fintype J] [Fintype L] [Fintype τ]
    (initial : A) (out : J) (alphabet : Δ out ≃ Bool) : TM2ComputableAux Tagged Bool where
  tm :=
    { K := Track ⊕ J
      k₀ := .inl .input
      k₁ := .inr out
      Γ := LPCallMachine.Alphabet Alphabet Δ
      Λ := Phase ⊕ L
      main := .inl .reverseInput
      σ := Local × τ
      initialState := (none, driver.state initial)
      m := LPCallMachine.program machine driver.returnTo driver.instructions }
  inputAlphabet := Equiv.refl Tagged
  outputAlphabet := alphabet

theorem asTransducer_finiteAlphabet [DecidableEq J] [Fintype J] [Fintype L] [Fintype τ]
    (initial : A) (out : J) (alphabet : Δ out ≃ Bool) (finite : ∀ j, Finite (Δ j))
    (k : (driver.asTransducer initial out alphabet).tm.K) :
    Finite ((driver.asTransducer initial out alphabet).tm.Γ k) := by
  change Track ⊕ J at k
  cases k with
  | inl track => exact finiteAlphabet track
  | inr j => exact finite j

private theorem initial_eq [DecidableEq J] [Fintype J] [Fintype L] [Fintype τ]
    (initial : A) (out : J) (alphabet : Δ out ≃ Bool) (input : List Tagged)
    (empty : ∀ j, driver.storage initial j = []) :
    initList (driver.asTransducer initial out alphabet).tm input = driver.initialConfig input initial := by
  simp only [initList, asTransducer, initialConfig, LPCallMachine.configuration]
  congr 1
  funext index
  rcases index with (_ | _ | _ | _ | _ | _) | j
  all_goals simp [LPCallMachine.joinTapes, machine, empty]
  rfl

/-- Certified visits and an exact finishing run give a timed reducer with the
binary output representation consumed by the outer transducer composition. -/
def foldContextOutputsInTime [DecidableEq J] [Fintype J] [Fintype L] [Fintype τ]
    (initial : A) (out : J) (alphabet : Δ out ≃ Bool) (source output : List Bool)
    (update : A → List Bool → A) (visitTime : A → List Bool → ℕ)
    (visit : ∀ (a : A) (bits : List Bool) (more : List (List Bool)),
      EvalsToInTime driver.step (driver.wordConfig source bits more a)
        (some (driver.readConfig source more (update a bits))) (visitTime a bits))
    (messages : List (List Bool)) (finishTime : ℕ) (empty : ∀ j, driver.storage initial j = [])
    (finish : EvalsToInTime driver.step
      (driver.readConfig source [] (messages.foldl update initial))
      (some (haltList (driver.asTransducer initial out alphabet).tm (output.map alphabet.symm)))
      finishTime) :
    let input : List Tagged := source.map Sum.inl ++
      (messages.flatMap fun bits => bits.map some ++ [none]).map Sum.inr
    let reducer := driver.asTransducer initial out alphabet
    TM2OutputsInTime reducer.tm (input.map reducer.inputAlphabet.symm)
      (some (output.map reducer.outputAlphabet.symm))
      ((2 * input.length + 2) + replyFoldTime update visitTime initial messages + finishTime) := by
  let input : List Tagged := source.map Sum.inl ++
    (messages.flatMap fun bits => bits.map some ++ [none]).map Sum.inr
  change EvalsToInTime driver.step
    (initList (driver.asTransducer initial out alphabet).tm (input.map id))
    (some (haltList (driver.asTransducer initial out alphabet).tm (output.map alphabet.symm))) _
  rw [List.map_id, driver.initial_eq initial out alphabet input empty]
  exact thenInTime (driver.foldContextInTime source update visitTime visit initial messages) finish

end Driver

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerMachine
